#!/usr/bin/env python3
"""Complete Pure-Graph Empirical Benchmark & Adversarial Counterexample Fuzzer.

Tests ALL pure-graph lower bounds against exact 2^|F| ground truth (N_w^*, T_w^*, N_inf^*, T_inf^*):
  - Paper Baselines (main_revised.tex):
      N_LB^top, N_LB^ex, N_LB^{2p,top}, N_LB^{2p,ex}, N_LB^{2p,poly}, T_LB^{cum,ex}, T_LB^{cum,poly}
  - Combinatorial-Theorist (combinatorial_bounds.md):
      Thm 1a: N_LB^{match,2pt} (both ex & poly)
      Thm 1b: T_LB^{2p,LP} (+ parallel-class & gating cuts, both ex & poly)
      Thm 2a/2b: Delta_merge^{prod}, Delta_merge^{pair,reach}, Delta_merge^{degLP,reach}
      Thm 3a/3b/3c: N_LB^{forest}, N_LB^{comb} (unified 1a+2+3+4, both ex & sharp-poly)
      Thm 4a/4b: Gamma_bip^{rec}, Gamma_sharp^{sh} (sharper polynomial ceilings)
      Thm 4c: N_{LB,inf}^{comb}, N_{LB,inf}^{radius}
  - Path-LP-Theorist (path_lp_bounds.md):
      Pillar A: N_LB^{bud}, T_LB^{cost}, N_{inf,LB}^{bud}, T_{inf,LB}^{cost}
      Pillar B: T_LB^{ess}/N_LB^{ess}, T_LB^{rel}/N_LB^{rel}
      Pillar C1: N_LB^{cut}, T_LB^{cut} (compact millisecond LP_cut)
      Pillar C2: N_LB^{LP}, T_LB^{LP}, N_{inf,LB}^{LP}, T_{inf,LB}^{LP} (layered single-flow LP_pair)
      Pillar D: N_LB^{2p,poly-bud} (jointly-budgeted sandwich tightening)
  - Cross-Theorist Hybrid:
      Combined poly ceiling min(Gamma_bip^{rec}, Gamma_poly^{rec,bud}) & LP_cut + sharp/comb cuts.
"""

from __future__ import annotations

import json
import math
import time
from collections import deque
from dataclasses import dataclass, field
from typing import Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


# =============================================================================
# 1. Core Pure-Graph Data Structures, Profiles & Fast BFS Utilities
# =============================================================================

def canon_edge(u: int, v: int) -> Tuple[int, int]:
    return (int(u), int(v)) if u < v else (int(v), int(u))


def make_w_table(n: int, profile: str = "logistic", a: float = 1.0, theta: float = 4.0, r0: int = 2) -> np.ndarray:
    """Return w_tab of length n+3 where w_tab[h] = w(h) for h=0..n+1 and w_tab[n+2] = 0.0 (for inf)."""
    tab = np.zeros(n + 3, dtype=np.float64)
    for h in range(n + 2):
        if profile == "logistic":
            z = a * (h - theta)
            tab[h] = 0.0 if z > 500 else (1.0 if z < -500 else 1.0 / (1.0 + math.exp(z)))
        elif profile == "exp2":
            tab[h] = 2.0 ** (-h)
        elif profile == "step":
            tab[h] = 1.0 if h <= r0 else 0.0
        elif profile == "const1":
            tab[h] = 1.0
        else:
            raise ValueError(f"Unknown profile: {profile}")
    tab[n + 2] = 0.0
    return tab


def compute_Lw_from_table(w_tab: np.ndarray, n: int) -> float:
    return float(np.max(w_tab[: n + 1] - w_tab[1 : n + 2]))


@dataclass
class PureGraphInstance:
    name: str
    n: int
    edges: List[Tuple[int, int]]
    failed_edges: List[Tuple[int, int]]
    costs: np.ndarray
    pi: Dict[Tuple[int, int], float] = field(default_factory=dict)
    profile: str = "logistic"
    a: float = 1.0
    theta: float = 4.0
    r0: int = 2
    frac_target: float = 0.90
    abs_D_req: Optional[float] = None  # Override need = frac_target * D_0 if set

    def __post_init__(self):
        self.edges = sorted({canon_edge(u, v) for u, v in self.edges})
        self.failed_edges = [canon_edge(u, v) for u, v in self.failed_edges]
        self.costs = np.asarray(self.costs, dtype=np.float64)
        assert len(self.costs) == len(self.failed_edges)
        assert np.all(self.costs > 0)
        eset = set(self.edges)
        for e in self.failed_edges:
            assert e in eset, f"Failed edge {e} not in E^H"
        if not self.pi:
            pairs = [(i, j) for i in range(self.n) for j in range(i + 1, self.n)]
            self.pi = {k: 1.0 / len(pairs) for k in pairs}
        else:
            tot = sum(self.pi.values())
            self.pi = {canon_edge(u, v): float(p) / tot for (u, v), p in self.pi.items() if p > 0}
        fset = set(self.failed_edges)
        self.base_edges = [e for e in self.edges if e not in fset]
        self.w_tab = make_w_table(self.n, self.profile, self.a, self.theta, self.r0)
        self.L_w = compute_Lw_from_table(self.w_tab, self.n)


def build_adj(n: int, edges: Sequence[Tuple[int, int]]) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def bfs_single_source(n: int, adj: Sequence[Sequence[int]], s: int) -> np.ndarray:
    d = np.full(n, np.inf, dtype=np.float64)
    d[s] = 0.0
    q = deque([s])
    while q:
        u = q.popleft()
        du = d[u] + 1.0
        for v in adj[u]:
            if d[v] == np.inf:
                d[v] = du
                q.append(v)
    return d


def all_pairs_dist(n: int, edges: Sequence[Tuple[int, int]]) -> np.ndarray:
    adj = build_adj(n, edges)
    dist = np.full((n, n), np.inf, dtype=np.float64)
    for s in range(n):
        dist[s] = bfs_single_source(n, adj, s)
    return dist


def connected_components(n: int, edges: Sequence[Tuple[int, int]]) -> List[List[int]]:
    adj = build_adj(n, edges)
    vis = [False] * n
    comps = []
    for s in range(n):
        if not vis[s]:
            comp = []
            q = deque([s])
            vis[s] = True
            while q:
                u = q.popleft()
                comp.append(u)
                for v in adj[u]:
                    if not vis[v]:
                        vis[v] = True
                        q.append(v)
            comps.append(comp)
    return comps


def eval_w_vec(h_vec: np.ndarray, w_tab: np.ndarray, n: int) -> np.ndarray:
    idx = np.where(np.isfinite(h_vec), np.minimum(h_vec, n + 1).astype(np.int64), n + 2)
    return w_tab[idx]


def eval_Dinf(h_vec: np.ndarray, hH_vec: np.ndarray, pi_arr: np.ndarray, n: int) -> float:
    best = 0.0
    for r in range(n):
        mask = (h_vec > r) & (hH_vec <= r)
        if np.any(mask):
            val = float(np.sum(pi_arr[mask]))
            if val > best:
                best = val
    return best


def top_k_sum(vals: Sequence[float], k: int) -> float:
    if k <= 0:
        return 0.0
    if len(vals) == 0:
        return 0.0
    arr = np.sort(np.asarray(vals, dtype=np.float64))[::-1]
    return float(np.sum(arr[: min(k, len(arr))]))


# =============================================================================
# 2. Canonical Topologies, Ensembles, Separation Examples & Random Fuzzer
# =============================================================================

NSFNET_EDGES = [
    (0, 1), (0, 2), (0, 7), (1, 2), (1, 3), (2, 5), (3, 4), (3, 10),
    (4, 5), (4, 6), (5, 9), (5, 12), (6, 7), (7, 8), (8, 9), (8, 11),
    (8, 13), (9, 10), (10, 11), (10, 13), (12, 13),
]
NSFNET_FAIL_PAPER = [
    (7, 8), (3, 10), (2, 5), (0, 7), (5, 9),
    (1, 3), (4, 6), (8, 13), (10, 11), (0, 2),
]
NSFNET_COSTS_PAPER = [3, 3, 5, 5, 2, 2, 1, 5, 3, 2]

USNET24_EDGES = [
    (0, 1), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (2, 6), (3, 4), (3, 6),
    (4, 7), (5, 6), (5, 8), (5, 10), (6, 7), (6, 8), (7, 9), (8, 9), (8, 10),
    (8, 11), (9, 12), (9, 13), (10, 11), (10, 14), (10, 18), (11, 12), (11, 15),
    (12, 13), (12, 16), (13, 17), (14, 15), (14, 19), (15, 16), (15, 20), (15, 21),
    (16, 17), (16, 21), (16, 22), (17, 23), (18, 19), (19, 20), (20, 21), (21, 22),
    (22, 23),
]
USNET24_FAIL_PAPER = [
    (11, 15), (6, 8), (8, 9), (5, 10), (8, 11),
    (7, 9), (5, 8), (2, 6), (16, 22), (17, 23),
]
USNET24_COSTS_PAPER = [2, 1, 3, 1, 4, 4, 1, 3, 4, 5]


def build_grid_edges(rows: int, cols: int) -> List[Tuple[int, int]]:
    edges = []
    for r in range(rows):
        for c in range(cols):
            u = r * cols + c
            if c + 1 < cols:
                edges.append((u, u + 1))
            if r + 1 < rows:
                edges.append((u, u + cols))
    return edges


GRID36_EDGES = build_grid_edges(6, 6)
GRID36_FAIL_PAPER = [
    (14, 15), (14, 20), (15, 21), (20, 21), (8, 14),
    (9, 15), (21, 22), (10, 16), (19, 25), (12, 18),
]
GRID36_COSTS_PAPER = [3, 3, 3, 1, 4, 1, 4, 5, 1, 1]

BA40_EDGES = [
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 8), (0, 12), (0, 17), (0, 36),
    (1, 3), (1, 9), (1, 11), (1, 20), (1, 21), (1, 29), (1, 37), (1, 38),
    (2, 4), (2, 5), (2, 6), (2, 14), (2, 15), (2, 18), (2, 22), (2, 28),
    (3, 8), (3, 10), (3, 11), (3, 14), (3, 19), (3, 34), (4, 19), (4, 24),
    (5, 6), (5, 7), (5, 13), (5, 27), (6, 7), (6, 9), (6, 10), (6, 21), (6, 31),
    (6, 35), (7, 15), (7, 16), (7, 32), (7, 35), (7, 36), (8, 37), (9, 12),
    (11, 22), (12, 13), (12, 18), (13, 17), (13, 23), (14, 16), (14, 25), (14, 30),
    (15, 24), (15, 27), (16, 20), (16, 23), (16, 33), (16, 39), (17, 26), (17, 29),
    (17, 30), (17, 32), (17, 38), (18, 31), (19, 26), (20, 25), (27, 28), (31, 33),
    (32, 34), (32, 39),
]
BA40_FAIL_PAPER = [
    (2, 14), (0, 17), (1, 20), (0, 1), (14, 16),
    (0, 2), (6, 7), (17, 38), (32, 34), (11, 22),
]
BA40_COSTS_PAPER = [2, 3, 3, 2, 5, 4, 2, 2, 2, 1]


def regional_cut_edges(n: int, edges: Sequence[Tuple[int, int]], center: int, k_fail: int) -> List[Tuple[int, int]]:
    adj = build_adj(n, edges)
    dist = bfs_single_source(n, adj, center)
    ordered = sorted(
        [canon_edge(u, v) for u, v in edges],
        key=lambda e: (min(dist[e[0]], dist[e[1]]), max(dist[e[0]], dist[e[1]]), e),
    )
    return ordered[:k_fail]


def make_prior(n: int, edges: Sequence[Tuple[int, int]], profile: str = "uniform", seed: int = 2026) -> Dict[Tuple[int, int], float]:
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    if profile == "uniform":
        return {k: 1.0 / len(pairs) for k in pairs}
    elif profile == "gravity":
        deg = np.zeros(n, dtype=np.float64)
        for u, v in edges:
            deg[u] += 1.0
            deg[v] += 1.0
        raw = {k: float(deg[k[0]] * deg[k[1]]) for k in pairs}
    elif profile == "zipf":
        rng = np.random.default_rng(seed)
        ranks = rng.permutation(np.arange(1, n + 1))
        mu = ranks.astype(np.float64) ** (-0.8)
        raw = {k: float(mu[k[0]] * mu[k[1]]) for k in pairs}
    else:
        raise ValueError(profile)
    tot = sum(raw.values())
    return {k: v / tot for k, v in raw.items()}


# --- Exact Separation & Stress-Test Instances ---

def make_barbell_example(frac_target: float = 0.80) -> PureGraphInstance:
    edges = [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (5, 7)]
    fail = [(2, 3), (3, 4), (4, 5)]
    return PureGraphInstance(f"Barbell-K3P4K3({int(frac_target*100)}%)", 8, edges, fail, [1, 1, 1], a=1.0, theta=4.0, frac_target=frac_target)


def make_serial_shortcut_c8() -> PureGraphInstance:
    edges = [(i, (i + 1) % 8) for i in range(8)]
    fail = [(0, 1), (1, 2), (2, 3)]
    return PureGraphInstance("SerialShortcut-C8(ExA2)", 8, edges, fail, [1, 1, 1], pi={(0, 3): 1.0}, a=1.0, theta=4.0, frac_target=1.0)


def make_two_corridor_example() -> PureGraphInstance:
    edges = [(0, 3), (0, 1), (1, 2), (3, 4), (4, 5)]
    fail = [(0, 1), (1, 2), (3, 4), (4, 5)]
    return PureGraphInstance("TwoCorridor-6(ExB1)", 6, edges, fail, [1, 1, 1, 1], pi={(0, 2): 0.5, (3, 5): 0.5}, a=1.0, theta=2.0, frac_target=0.90)


def make_redundant_parallel_serial_example() -> PureGraphInstance:
    edges = [
        (0, 6), (0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 3),
        (6, 7), (7, 8), (8, 9), (6, 10), (10, 11), (11, 9),
    ]
    fail = [e for e in edges if e != (0, 6)]
    return PureGraphInstance("RedundantParSer(ExB2)", 12, edges, fail, [1] * len(fail), pi={(0, 3): 0.5, (6, 9): 0.5}, a=1.0, theta=3.0, frac_target=1.0)


def make_twin_star_6() -> PureGraphInstance:
    """Combinatorial Thm 1a/1b separation example: 6-node twin-star, w(d)=2^-d, c=(1,2,2)."""
    edges = [(0, 1), (0, 2), (3, 4), (3, 5), (0, 3), (1, 4), (1, 5)]
    fail = [(0, 3), (1, 4), (1, 5)]
    return PureGraphInstance("TwinStar-6(Comb1a/1b)", 6, edges, fail, [1, 2, 2], profile="exp2", frac_target=1.0)


def make_parallel_bridge_7() -> PureGraphInstance:
    """Combinatorial Thm 3a separation example: 7-node parallel-bridge, w(d)=2^-d, D_req=0.195."""
    edges = [
        (0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5),
        (0, 3), (1, 4), (2, 5), (3, 6),
    ]
    fail = [(0, 3), (1, 4), (2, 5), (3, 6)]
    return PureGraphInstance("ParallelBridge-7(Comb3a)", 7, edges, fail, [1, 1, 1, 1], profile="exp2", abs_D_req=0.195)


def make_chain_3xK3() -> PureGraphInstance:
    """Combinatorial Thm 4a example: 3 K3 cliques with 2 parallel bridges per gap (0 bridges in G^H)."""
    edges = [
        (0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (6, 7), (7, 8), (6, 8),
        (0, 3), (1, 4), (3, 6), (4, 7),
    ]
    fail = [(0, 3), (1, 4), (3, 6), (4, 7)]
    return PureGraphInstance("Chain-3xK3(Comb4a)", 9, edges, fail, [2, 3, 2, 3], profile="exp2", frac_target=0.90)


def make_c6_antipodal() -> PureGraphInstance:
    """Combinatorial Thm 4c universal example: C6 with antipodal cut, eps=0."""
    edges = [(i, (i + 1) % 6) for i in range(6)]
    fail = [(0, 5), (2, 3)]
    return PureGraphInstance("C6-Antipodal(Comb4c)", 6, edges, fail, [1, 1], a=1.0, theta=3.0, frac_target=1.0)


def make_serial_corridor_instance(k_serial: int = 4, clique_sz: int = 4) -> PureGraphInstance:
    edges = []
    for i in range(clique_sz):
        for j in range(i + 1, clique_sz):
            edges.append((i, j))
            edges.append((clique_sz + i, clique_sz + j))
    nxt = 2 * clique_sz
    fail = []
    prev = 0
    for _ in range(k_serial - 1):
        edges.append((prev, nxt))
        fail.append((prev, nxt))
        prev = nxt
        nxt += 1
    edges.append((prev, clique_sz))
    fail.append((prev, clique_sz))
    return PureGraphInstance(f"SerialCorridor(k={k_serial},K{clique_sz})", nxt, edges, fail, np.arange(1, len(fail) + 1), a=1.0, theta=4.0)


def make_parallel_bridge_clusters_instance() -> PureGraphInstance:
    sizes = [4, 3, 3, 2]
    offsets, cur, edges = [], 0, []
    for sz in sizes:
        offsets.append(cur)
        for i in range(sz):
            for j in range(i + 1, sz):
                edges.append((cur + i, cur + j))
        cur += sz
    fail = [
        (offsets[0] + 0, offsets[1] + 0), (offsets[0] + 1, offsets[1] + 1), (offsets[0] + 2, offsets[1] + 2),
        (offsets[1] + 0, offsets[2] + 0), (offsets[1] + 1, offsets[2] + 1), (offsets[1] + 2, offsets[2] + 2),
        (offsets[2] + 0, offsets[3] + 0), (offsets[2] + 1, offsets[3] + 1),
        (offsets[0] + 3, offsets[2] + 2), (offsets[0] + 2, offsets[3] + 0),
    ]
    edges.extend(fail)
    return PureGraphInstance("ParallelBridges(4comp)", cur, edges, fail, [2, 3, 4, 2, 3, 5, 1, 2, 4, 5], a=1.0, theta=3.0)


def make_random_fuzz_instance(seed: int) -> PureGraphInstance:
    """Diverse random connected graph generator for adversarial soundness & dominance fuzzing."""
    rng = np.random.default_rng(seed)
    n = int(rng.integers(5, 11))
    edges = set()
    for v in range(1, n):
        u = int(rng.integers(0, v))
        edges.add(canon_edge(u, v))
    extra_p = float(rng.uniform(0.05, 0.45))
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < extra_p:
                edges.add((i, j))
    edge_list = sorted(edges)
    max_f = min(8, len(edge_list))
    min_f = min(3, max_f)
    m = int(rng.integers(min_f, max_f + 1))
    f_idx = rng.choice(len(edge_list), size=m, replace=False)
    fail = [edge_list[int(i)] for i in sorted(f_idx)]
    # Mix integer and continuous positive costs
    if rng.random() < 0.5:
        costs = rng.integers(1, 8, size=m).astype(np.float64)
    else:
        costs = np.round(rng.uniform(0.5, 9.5, size=m), 2)

    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    if rng.random() < 0.45:
        pi = {k: 1.0 / len(pairs) for k in pairs}
    elif rng.random() < 0.7:
        w = rng.exponential(1.0, size=len(pairs)) + 0.05
        w /= np.sum(w)
        pi = {k: float(w[idx]) for idx, k in enumerate(pairs)}
    else:
        # Sparse subset of pairs (tests non-full Omega!)
        k_sub = int(rng.integers(max(2, len(pairs) // 4), len(pairs) + 1))
        chosen = rng.choice(len(pairs), size=k_sub, replace=False)
        w = rng.exponential(1.0, size=k_sub) + 0.05
        w /= np.sum(w)
        pi = {pairs[int(ci)]: float(w[idx]) for idx, ci in enumerate(chosen)}

    if rng.random() < 0.75:
        profile = "logistic"
        a = float(rng.choice([0.5, 1.0, 2.0, 4.0]))
        theta = float(rng.choice([1.5, 2.0, 3.0, 4.0]))
    else:
        profile = "exp2"
        a, theta = 1.0, 4.0
    frac_target = float(rng.choice([0.50, 0.75, 0.90, 1.00]))
    return PureGraphInstance(f"Fuzz_{seed}", n, edge_list, fail, costs, pi=pi, profile=profile, a=a, theta=theta, frac_target=frac_target)


# =============================================================================
# 3. Paper Baselines & Exact 2^|F| Ground Truth
# =============================================================================

def _frac_knapsack_edge_lb(gamma_c: np.ndarray, costs_arr: np.ndarray, need: float) -> float:
    if need <= 1e-12:
        return 0.0
    m = len(gamma_c)
    order = sorted(range(m), key=lambda i: (-gamma_c[i] / costs_arr[i], costs_arr[i]))
    rem = need
    tot = 0.0
    for i in order:
        g = float(gamma_c[i])
        if g <= 0:
            continue
        if rem <= g + 1e-15:
            tot += float(costs_arr[i]) * (rem / g)
            rem = 0.0
            break
        tot += float(costs_arr[i])
        rem -= g
    return tot if rem <= 1e-12 else math.inf


def _two_phase_sorted(rec_c: np.ndarray, sh_c: np.ndarray, delta_cap: float, c0: int, need: float) -> int:
    if need <= 1e-12:
        return 0
    m = len(rec_c)
    sr = np.sort(rec_c)[::-1]
    ss = np.sort(sh_c)[::-1]
    for q in range(1, m + 1):
        best = 0.0
        for r in range(0, min(q, c0 - 1) + 1):
            val = min(float(np.sum(sr[:r])), delta_cap) + float(np.sum(ss[: q - r]))
            if val > best:
                best = val
        if best >= need - 1e-12:
            return q
    return m


def eval_paper_and_exact(inst: PureGraphInstance, run_exact: bool = True) -> Dict[str, object]:
    n = inst.n
    F = inst.failed_edges
    m = len(F)
    w_tab, L_w = inst.w_tab, inst.L_w

    pairs = list(inst.pi.keys())
    pi_arr = np.array([inst.pi[k] for k in pairs], dtype=np.float64)
    px = np.array([k[0] for k in pairs], dtype=np.int64)
    py = np.array([k[1] for k in pairs], dtype=np.int64)

    d0 = all_pairs_dist(n, inst.base_edges)
    dH = all_pairs_dist(n, inst.edges)
    h0 = d0[px, py]
    hH = dH[px, py]
    A0 = float(np.sum(pi_arr * eval_w_vec(h0, w_tab, n)))
    AH = float(np.sum(pi_arr * eval_w_vec(hH, w_tab, n)))
    D0 = AH - A0
    need = inst.abs_D_req if inst.abs_D_req is not None else inst.frac_target * D0
    Atar = A0 + need

    Dinf0 = eval_Dinf(h0, hH, pi_arr, n)
    eps_inf = (1.0 - inst.frac_target) * Dinf0

    disc0 = ~np.isfinite(h0)
    Delta_rec_ex = float(np.sum(pi_arr[disc0] * eval_w_vec(hH[disc0], w_tab, n))) if np.any(disc0) else 0.0
    Delta_rec_top = float(np.sum(pi_arr[disc0])) if np.any(disc0) else 0.0
    comps = connected_components(n, inst.base_edges)
    c0 = len(comps)

    # Paper prop:poly_sandwich
    h0_bar = np.where(np.isfinite(h0), np.minimum(h0, n - 1), n - 1).astype(np.int64)
    w_h0_bar = w_tab[h0_bar]
    adj_H = [set() for _ in range(n)]
    for u, v in inst.edges:
        adj_H[u].add(v); adj_H[v].add(u)

    rec_poly = np.zeros(m, dtype=np.float64)
    sh_poly = np.zeros(m, dtype=np.float64)
    for idx, (u, v) in enumerate(F):
        adj_H[u].remove(v); adj_H[v].remove(u)
        du = bfs_single_source(n, adj_H, u)
        dv = bfs_single_source(n, adj_H, v)
        adj_H[u].add(v); adj_H[v].add(u)

        if not np.isfinite(d0[u, v]):
            if not np.isfinite(du[v]):
                side_u = np.isfinite(du)
                cross = side_u[px] != side_u[py]
                rec_poly[idx] = float(np.sum(pi_arr[cross] * eval_w_vec(hH[cross], w_tab, n)))
            else:
                rec_poly[idx] = Delta_rec_ex
        if np.isfinite(du[v]):
            h_min = np.minimum(du[px] + 1.0 + dv[py], dv[px] + 1.0 + du[py])
            s_bar = int(min(d0[u, v] - 1.0, n - 2)) if np.isfinite(d0[u, v]) else (n - 2)
            act = np.isfinite(h_min) & (h_min < h0_bar)
            if np.any(act):
                hm = h_min[act].astype(np.int64)
                hb = h0_bar[act]
                t1 = w_tab[hm] - w_h0_bar[act]
                t2 = L_w * np.minimum(s_bar, hb - hm)
                sh_poly[idx] = float(np.sum(pi_arr[act] * np.minimum(t1, t2)))

    out: Dict[str, object] = {
        "c0": c0, "A0": A0, "AH": AH, "D0": D0, "need": need, "Atar": Atar,
        "Dinf0": Dinf0, "eps_inf": eps_inf, "Delta_rec_ex": Delta_rec_ex, "Delta_rec_top": Delta_rec_top,
        "N_LB_2p_poly": _two_phase_sorted(rec_poly, sh_poly, Delta_rec_ex, c0, need),
        "T_LB_cum_poly": _frac_knapsack_edge_lb(np.maximum(rec_poly, sh_poly), inst.costs, need),
        "_rec_poly": rec_poly, "_sh_poly": sh_poly, "_d0": d0, "_dH": dH, "_comps": comps,
    }

    if not run_exact or m > 12:
        return out

    num_states = 1 << m
    A_state = np.zeros(num_states, dtype=np.float64)
    Dinf_state = np.zeros(num_states, dtype=np.float64)
    h_state = np.empty((num_states, len(pairs)), dtype=np.float64)
    edge_dist_state = np.empty((num_states, m), dtype=np.float64)

    for mask in range(num_states):
        cur = inst.base_edges + [F[i] for i in range(m) if (mask >> i) & 1]
        d = all_pairs_dist(n, cur)
        hv = d[px, py]
        h_state[mask] = hv
        A_state[mask] = float(np.sum(pi_arr * eval_w_vec(hv, w_tab, n)))
        Dinf_state[mask] = eval_Dinf(hv, hH, pi_arr, n)
        for i, (u, v) in enumerate(F):
            edge_dist_state[mask, i] = d[u, v]

    N_w_star, T_w_star = m, math.inf
    N_inf_star, T_inf_star = m, math.inf
    for mask in range(num_states):
        cnt = mask.bit_count()
        cst = float(sum(inst.costs[i] for i in range(m) if (mask >> i) & 1))
        if A_state[mask] >= Atar - 1e-12:
            if cnt < N_w_star:
                N_w_star = cnt
            if cst < T_w_star:
                T_w_star = cst
        if Dinf_state[mask] <= eps_inf + 1e-12:
            if cnt < N_inf_star:
                N_inf_star = cnt
            if cst < T_inf_star:
                T_inf_star = cst

    rec_ex = np.zeros(m, dtype=np.float64)
    sh_ex = np.zeros(m, dtype=np.float64)
    rec_top = np.zeros(m, dtype=np.float64)
    sh_top = np.zeros(m, dtype=np.float64)
    V_top_unit, V_ex_unit, V_inf_unit = 0.0, 0.0, 0.0

    for mask in range(num_states):
        pre_w = A_state[mask] < Atar - 1e-12
        pre_inf = Dinf_state[mask] > eps_inf + 1e-12
        if not (pre_w or pre_inf):
            continue
        hm = h_state[mask]
        inf_m = ~np.isfinite(hm)
        for i in range(m):
            if (mask >> i) & 1:
                continue
            nmask = mask | (1 << i)
            if pre_inf:
                d_drop = Dinf_state[mask] - Dinf_state[nmask]
                if d_drop > V_inf_unit:
                    V_inf_unit = d_drop
            if not pre_w:
                continue
            gain = A_state[nmask] - A_state[mask]
            hn = h_state[nmask]
            if not np.isfinite(edge_dist_state[mask, i]):
                if gain > rec_ex[i]:
                    rec_ex[i] = gain
                newly = inf_m & np.isfinite(hn)
                m_inf = float(np.sum(pi_arr[newly]))
                if m_inf > rec_top[i]:
                    rec_top[i] = m_inf
                top_g = m_inf
            else:
                if gain > sh_ex[i]:
                    sh_ex[i] = gain
                imp = (~inf_m) & (hn < hm)
                if np.any(imp):
                    m_f = float(np.sum(pi_arr[imp]))
                    r_e = float(np.sum(pi_arr[imp] * (hm[imp] - hn[imp])))
                    top_g = min(m_f, L_w * r_e)
                else:
                    top_g = 0.0
                if top_g > sh_top[i]:
                    sh_top[i] = top_g
            if top_g > V_top_unit:
                V_top_unit = top_g
            if gain > V_ex_unit:
                V_ex_unit = gain

    out.update({
        "N_LB_top": math.ceil((need - 1e-12) / V_top_unit) if (need > 1e-12 and V_top_unit > 1e-15) else (0 if need <= 1e-12 else m),
        "N_LB_ex": math.ceil((need - 1e-12) / V_ex_unit) if (need > 1e-12 and V_ex_unit > 1e-15) else (0 if need <= 1e-12 else m),
        "N_LB_2p_top": _two_phase_sorted(rec_top, sh_top, Delta_rec_top, c0, need),
        "N_LB_2p_ex": _two_phase_sorted(rec_ex, sh_ex, Delta_rec_ex, c0, need),
        "T_LB_cum_ex": _frac_knapsack_edge_lb(np.maximum(rec_ex, sh_ex), inst.costs, need),
        "N_inf_LB_ex": math.ceil((Dinf0 - eps_inf - 1e-12) / V_inf_unit) if (Dinf0 - eps_inf > 1e-12 and V_inf_unit > 1e-15) else 0,
        "N_w_star": N_w_star,
        "T_w_star": T_w_star,
        "N_inf_star": N_inf_star,
        "T_inf_star": T_inf_star,
        "_rec_ex": rec_ex,
        "_sh_ex": sh_ex,
    })
    return out


# =============================================================================
# 4. Combinatorial-Theorist Bounds (Thms 1a, 1b, 2a, 2b, 3a, 3b, 3c, 4a, 4b, 4c)
# =============================================================================

def _psi_w(w_tab: np.ndarray, a: int, b: int, s: int) -> float:
    """Exact local-interval response increment psi_w(a, b, s) = max_{a<=d<=b-1} [w(d) - w(min(b, d+s))]."""
    if a >= b or s <= 0:
        return 0.0
    if b - a <= s:
        return float(w_tab[a] - w_tab[b])
    # Max over d in a .. b-s of w(d) - w(d+s)
    ds = np.arange(a, b - s + 1)
    return float(np.max(w_tab[ds] - w_tab[ds + s]))


def _compute_sharp_poly_ceilings(inst: PureGraphInstance, d0: np.ndarray, dH: np.ndarray, comps: List[List[int]], w_tab: np.ndarray):
    """Theorems 4a & 4b: Gamma_bip^{rec}(e) and Gamma_sharp^{sh}(e) for arbitrary w_tab."""
    n = inst.n
    F = inst.failed_edges
    m = len(F)
    c0 = len(comps)
    comp_of = np.zeros(n, dtype=np.int64)
    for cid, cnodes in enumerate(comps):
        for v in cnodes:
            comp_of[v] = cid

    pairs = list(inst.pi.keys())
    pi_arr = np.array([inst.pi[k] for k in pairs], dtype=np.float64)
    px = np.array([k[0] for k in pairs], dtype=np.int64)
    py = np.array([k[1] for k in pairs], dtype=np.int64)
    c_px = comp_of[px]
    c_py = comp_of[py]

    # Component eccentricities & diameters for Thm 4b
    ecc = np.zeros(n, dtype=np.int64)
    diam = np.zeros(c0, dtype=np.int64)
    for cid, cnodes in enumerate(comps):
        if len(cnodes) <= 1:
            continue
        sub = d0[np.ix_(cnodes, cnodes)]
        for idx_l, v in enumerate(cnodes):
            ecc[v] = int(np.max(sub[idx_l]))
        diam[cid] = int(np.max(sub))
    sum_diam = int(np.sum(diam))

    # h_bar_comp(x, y) for every pair (x, y)
    h0 = d0[px, py]
    h0_bar_comp = np.empty(len(pairs), dtype=np.int64)
    for idx in range(len(pairs)):
        if math.isfinite(h0[idx]):
            h0_bar_comp[idx] = int(h0[idx])
        else:
            cx, cy = int(c_px[idx]), int(c_py[idx])
            h0_bar_comp[idx] = int(ecc[px[idx]] + ecc[py[idx]] + (sum_diam - diam[cx] - diam[cy]) + (c0 - 1))

    # Precompute parallel classes F_{ab}
    par_classes: Dict[Tuple[int, int], List[int]] = {}
    for ei, (u, v) in enumerate(F):
        ca, cb = int(comp_of[u]), int(comp_of[v])
        if ca != cb:
            key = (ca, cb) if ca < cb else (cb, ca)
            par_classes.setdefault(key, []).append(ei)

    adj_H = [set() for _ in range(n)]
    for u, v in inst.edges:
        adj_H[u].add(v); adj_H[v].add(u)

    rec_bip = np.zeros(m, dtype=np.float64)
    sh_sharp = np.zeros(m, dtype=np.float64)
    sh_poly_inf = np.zeros(m, dtype=np.float64)

    for ei, (u, v) in enumerate(F):
        ca, cb = int(comp_of[u]), int(comp_of[v])
        # --- Thm 4a: Reconnection ceiling (delete entire parallel class F_{ab}) ---
        if ca != cb:
            key = (ca, cb) if ca < cb else (cb, ca)
            f_ab = [F[j] for j in par_classes[key]]
            for a_u, a_v in f_ab:
                adj_H[a_u].remove(a_v); adj_H[a_v].remove(a_u)
            du_ab = bfs_single_source(n, adj_H, u)
            dv_ab = bfs_single_source(n, adj_H, v)
            for a_u, a_v in f_ab:
                adj_H[a_u].add(a_v); adj_H[a_v].add(a_u)

            h_min_ab = np.minimum(du_ab[px] + 1.0 + dv_ab[py], dv_ab[px] + 1.0 + du_ab[py])
            # Cross-component matrix W^{(e)}_{ij}
            W_e = np.zeros((c0, c0), dtype=np.float64)
            cross_mask = (c_px != c_py) & np.isfinite(h_min_ab)
            if np.any(cross_mask):
                w_vals = pi_arr[cross_mask] * eval_w_vec(h_min_ab[cross_mask], w_tab, n)
                c1s = c_px[cross_mask]
                c2s = c_py[cross_mask]
                for idx_c in range(len(w_vals)):
                    i1, i2 = int(c1s[idx_c]), int(c2s[idx_c])
                    W_e[i1, i2] += w_vals[idx_c]
                    W_e[i2, i1] += w_vals[idx_c]

            others = [c for c in range(c0) if c != ca and c != cb]
            term1 = W_e[ca, cb]
            term2 = sum(max(W_e[ca, c], W_e[cb, c]) for c in others)
            other_pairs = [W_e[others[i], others[j]] for i in range(len(others)) for j in range(i + 1, len(others))]
            k_bip = ((c0 - 2) * (c0 - 2)) // 4
            term3 = top_k_sum(other_pairs, k_bip)
            rec_bip[ei] = term1 + term2 + term3

        # --- Thm 4b: Shortcut ceiling (delete only e) ---
        adj_H[u].remove(v); adj_H[v].remove(u)
        du = bfs_single_source(n, adj_H, u)
        dv = bfs_single_source(n, adj_H, v)
        adj_H[u].add(v); adj_H[v].add(u)

        if math.isfinite(du[v]):
            h_min = np.minimum(du[px] + 1.0 + dv[py], dv[px] + 1.0 + du[py])
            if math.isfinite(d0[u, v]):
                s_comp = int(d0[u, v]) - 1
            else:
                s_comp = int(ecc[u] + ecc[v] + (sum_diam - diam[ca] - diam[cb]) + (c0 - 1)) - 1

            act = np.isfinite(h_min) & (h_min < h0_bar_comp)
            if np.any(act):
                hm = h_min[act].astype(np.int64)
                hb = h0_bar_comp[act]
                pis = pi_arr[act]
                tot_sh = 0.0
                for idx_a in range(len(hm)):
                    tot_sh += pis[idx_a] * _psi_w(w_tab, int(hm[idx_a]), int(hb[idx_a]), s_comp)
                sh_sharp[ei] = tot_sh

                # Also Thm 4c interval overlap Phi_e^{poly}(r) = sum pi_k 1{h_min <= r < h_bar_comp}
                diff = np.zeros(n + 2, dtype=np.float64)
                for idx_a in range(len(hm)):
                    a_i = int(hm[idx_a])
                    b_i = min(int(hb[idx_a]), n)
                    if a_i < b_i:
                        diff[a_i] += pis[idx_a]
                        diff[b_i] -= pis[idx_a]
                sh_poly_inf[ei] = float(np.max(np.cumsum(diff[: n])))

    return rec_bip, sh_sharp, sh_poly_inf, comp_of, par_classes


def _kruskal_forest_max(c0: int, F: Sequence[Tuple[int, int]], comp_of: np.ndarray, g_rec: np.ndarray) -> np.ndarray:
    """Return prefix sums forest_max[r] for r = 0..c0-1 using Kruskal on M_0 = G^H / G_0."""
    parent = list(range(c0))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    cand = []
    for ei, (u, v) in enumerate(F):
        ca, cb = int(comp_of[u]), int(comp_of[v])
        if ca != cb:
            cand.append((float(g_rec[ei]), ca, cb))
    cand.sort(key=lambda x: -x[0])

    selected = []
    for w, ca, cb in cand:
        ra, rb = find(ca), find(cb)
        if ra != rb:
            parent[ra] = rb
            selected.append(w)
            if len(selected) == c0 - 1:
                break
    res = np.full(c0, -math.inf, dtype=np.float64)
    res[0] = 0.0
    acc = 0.0
    for i, w in enumerate(selected):
        acc += w
        res[i + 1] = acc
    return res


def _phi_disj(g_rec: np.ndarray, g_sh: np.ndarray, F_R: List[int], F_S: List[int], lam: float, q: int, r: int) -> float:
    """Exact Prefix-Suffix formula (Thm 1a) for Phi_disj^{(lam)}(q, r)."""
    set_R, set_S = set(F_R), set(F_S)
    if len(set_R) < r or len(set_S) < q - r or len(set_R | set_S) < q:
        return -math.inf
    F10 = [e for e in F_R if e not in set_S]
    F01 = [e for e in F_S if e not in set_R]
    F11 = [e for e in F_R if e in set_S]
    F11.sort(key=lambda e: -(lam * float(g_rec[e]) - float(g_sh[e])))
    k = len(F11)
    best = -math.inf
    for t in range(0, k + 1):
        if len(F10) + t < r or (k - t) + len(F01) < q - r:
            continue
        left_vals = [lam * float(g_rec[e]) for e in F10] + [lam * float(g_rec[e]) for e in F11[:t]]
        right_vals = [float(g_sh[e]) for e in F11[t:]] + [float(g_sh[e]) for e in F01]
        val = top_k_sum(left_vals, r) + top_k_sum(right_vals, q - r)
        if val > best:
            best = val
    return best


def _compute_delta_merge_caps(
    inst: PureGraphInstance,
    dH: np.ndarray,
    comps: List[List[int]],
    comp_of: np.ndarray,
    w_tab: np.ndarray,
) -> Tuple[np.ndarray, np.ndarray]:
    """Compute Delta_merge^{pair,reach}(r) and Delta_merge^{degLP,reach}(r) for r = 0..c0-1 (Thm 2b)."""
    c0 = len(comps)
    F = inst.failed_edges
    pairs = list(inst.pi.keys())
    pi_arr = np.array([inst.pi[k] for k in pairs], dtype=np.float64)
    px = np.array([k[0] for k in pairs], dtype=np.int64)
    py = np.array([k[1] for k in pairs], dtype=np.int64)
    hH = dH[px, py]
    c_px, c_py = comp_of[px], comp_of[py]

    W = np.zeros((c0, c0), dtype=np.float64)
    cross = c_px != c_py
    if np.any(cross):
        w_vals = pi_arr[cross] * eval_w_vec(hH[cross], w_tab, inst.n)
        c1s, c2s = c_px[cross], c_py[cross]
        for idx in range(len(w_vals)):
            i1, i2 = int(c1s[idx]), int(c2s[idx])
            W[i1, i2] += w_vals[idx]
            W[i2, i1] += w_vals[idx]

    # Contracted graph M_0 distances
    cadj = [[] for _ in range(c0)]
    for u, v in F:
        ca, cb = int(comp_of[u]), int(comp_of[v])
        if ca != cb:
            cadj[ca].append(cb); cadj[cb].append(ca)
    cdist = np.full((c0, c0), np.inf, dtype=np.float64)
    for s in range(c0):
        cdist[s] = bfs_single_source(c0, cadj, s)

    delta_pair = np.zeros(c0, dtype=np.float64)
    delta_deg = np.zeros(c0, dtype=np.float64)
    for r in range(1, c0):
        reach_pairs = [(a, b, W[a, b]) for a in range(c0) for b in range(a + 1, c0) if cdist[a, b] <= r + 1e-9]
        cap_k = (r * (r + 1)) // 2
        delta_pair[r] = top_k_sum([w for _, _, w in reach_pairs], cap_k)
        if not reach_pairs:
            delta_deg[r] = 0.0
            continue
        # Tiny LP: max sum W_ab y_ab s.t. sum y <= cap_k, sum_b y_ab <= r, y in [0,1]
        np_r = len(reach_pairs)
        c_obj = np.array([-w for _, _, w in reach_pairs], dtype=np.float64)
        rows, cols, vals, b_ub = [], [], [], []
        # Row 0: sum y <= cap_k
        for idx in range(np_r):
            rows.append(0); cols.append(idx); vals.append(1.0)
        b_ub.append(float(cap_k))
        # Rows 1..c0: degree <= r
        for idx, (a, b, _) in enumerate(reach_pairs):
            rows.extend([1 + a, 1 + b])
            cols.extend([idx, idx])
            vals.extend([1.0, 1.0])
        b_ub.extend([float(r)] * c0)
        A_ub = csc_matrix((vals, (rows, cols)), shape=(1 + c0, np_r))
        res = linprog(c_obj, A_ub=A_ub, b_ub=np.array(b_ub), bounds=[(0.0, 1.0)] * np_r, method="highs")
        delta_deg[r] = min(delta_pair[r], float(-res.fun)) if res.success else delta_pair[r]

    return delta_pair, delta_deg


def _compute_r_min_sh(c0: int, F: Sequence[Tuple[int, int]], comp_of: np.ndarray) -> np.ndarray:
    """Thm 3b: r_min^{sh}(e) = 0 if kappa(u)==kappa(v), else dist_{M_0 - e}(kappa(u), kappa(v))."""
    m = len(F)
    r_min = np.full(m, np.inf, dtype=np.float64)
    for ei, (u, v) in enumerate(F):
        ca, cb = int(comp_of[u]), int(comp_of[v])
        if ca == cb:
            r_min[ei] = 0.0
        else:
            cadj = [[] for _ in range(c0)]
            for ej, (a, b) in enumerate(F):
                if ej == ei:
                    continue
                c1, c2 = int(comp_of[a]), int(comp_of[b])
                if c1 != c2:
                    cadj[c1].append(c2); cadj[c2].append(c1)
            d = bfs_single_source(c0, cadj, ca)
            r_min[ei] = float(d[cb])
    return r_min


def _eval_comb_given_ceilings(
    c0: int,
    F: Sequence[Tuple[int, int]],
    costs: np.ndarray,
    comp_of: np.ndarray,
    par_classes: Dict[Tuple[int, int], List[int]],
    g_rec: np.ndarray,
    g_sh: np.ndarray,
    Delta_rec_global: float,
    delta_deg: np.ndarray,
    r_min_sh: np.ndarray,
    need: float,
    is_bridge_H: List[bool],
) -> Dict[str, float]:
    """Evaluate Thm 1a (match,2pt), Thm 3a+3b (forest+gated), Thm 3c (comb), and Thm 1b (2p,LP)
    for any given valid ceilings (g_rec, g_sh)."""
    m = len(F)
    F_rec = [ei for ei, (u, v) in enumerate(F) if comp_of[u] != comp_of[v]]
    F_sh_all = [ei for ei in range(m) if not is_bridge_H[ei]]
    fmax = _kruskal_forest_max(c0, F, comp_of, g_rec)

    if need <= 1e-12:
        return {"N_match2pt": 0, "N_forest": 0, "N_comb": 0, "T_2pLP": 0.0}

    N_match2pt = m
    N_forest = m
    N_comb = m
    got_m, got_f, got_c = False, False, False

    for q in range(1, m + 1):
        best_m, best_f, best_c = -math.inf, -math.inf, -math.inf
        for r in range(0, min(q, c0 - 1) + 1):
            # Pure Thm 1a (no gating, global Delta_rec)
            p1 = _phi_disj(g_rec, g_sh, F_rec, F_sh_all, 1.0, q, r)
            p0 = _phi_disj(g_rec, g_sh, F_rec, F_sh_all, 0.0, q, r)
            bm_plain = min(p1, Delta_rec_global + p0)
            if bm_plain > best_m:
                best_m = bm_plain

            # Gated + Merge-cap + Forest (Thm 3a+3b+2b)
            F_sh_r = [ei for ei in F_sh_all if r_min_sh[ei] <= r + 1e-9]
            delta_r = min(Delta_rec_global, float(delta_deg[r]))
            if len(F_sh_r) >= q - r and len(set(F_rec) | set(F_sh_r)) >= q and math.isfinite(fmax[r]):
                bf = min(float(fmax[r]), delta_r) + top_k_sum([float(g_sh[e]) for e in F_sh_r], q - r)
            else:
                bf = -math.inf
            if bf > best_f:
                best_f = bf

            # Unified comb (Thm 3c): min(B_FM, B_match_2pt(gated, delta_r))
            p1_g = _phi_disj(g_rec, g_sh, F_rec, F_sh_r, 1.0, q, r)
            p0_g = _phi_disj(g_rec, g_sh, F_rec, F_sh_r, 0.0, q, r)
            bm_g = min(p1_g, delta_r + p0_g)
            bc = min(bf, bm_g)
            if bc > best_c:
                best_c = bc

        if (not got_m) and best_m >= need - 1e-12:
            N_match2pt = q; got_m = True
        if (not got_f) and best_f >= need - 1e-12:
            N_forest = q; got_f = True
        if (not got_c) and best_c >= need - 1e-12:
            N_comb = q; got_c = True
        if got_m and got_f and got_c:
            break

    # Thm 1b: T_LB^{2p,LP} (+ parallel-class cuts + gating cuts)
    # Vars: x_rec[0..m-1], x_sh[m..2m-1], z[2m]
    n_vars = 2 * m + 1
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[:m] = costs
    c_obj[m:2 * m] = costs
    bounds = []
    rec_set, sh_set = set(F_rec), set(F_sh_all)
    for ei in range(m):
        bounds.append((0.0, 1.0 if ei in rec_set else 0.0))
    for ei in range(m):
        bounds.append((0.0, 1.0 if ei in sh_set else 0.0))
    bounds.append((0.0, Delta_rec_global))

    rows, cols, vals, b_ub = [], [], [], []
    rc = 0
    # x_rec + x_sh <= 1
    for ei in range(m):
        rows.extend([rc, rc]); cols.extend([ei, m + ei]); vals.extend([1.0, 1.0])
        b_ub.append(1.0); rc += 1
    # sum x_rec <= c0 - 1
    for ei in F_rec:
        rows.append(rc); cols.append(ei); vals.append(1.0)
    b_ub.append(float(c0 - 1)); rc += 1
    # z - sum g_rec x_rec <= 0
    rows.append(rc); cols.append(2 * m); vals.append(1.0)
    for ei in F_rec:
        rows.append(rc); cols.append(ei); vals.append(-float(g_rec[ei]))
    b_ub.append(0.0); rc += 1
    # -z - sum g_sh x_sh <= -need
    rows.append(rc); cols.append(2 * m); vals.append(-1.0)
    for ei in F_sh_all:
        rows.append(rc); cols.append(m + ei); vals.append(-float(g_sh[ei]))
    b_ub.append(-need); rc += 1
    # Parallel-class cuts: sum_{e in F_ab} x_rec <= 1
    for eis in par_classes.values():
        if len(eis) >= 2:
            for ei in eis:
                rows.append(rc); cols.append(ei); vals.append(1.0)
            b_ub.append(1.0); rc += 1
    # Gating cuts: r_min_sh(e) * x_sh[e] - sum_{e' in F_rec \ {e}} x_rec[e'] <= 0
    for ei in F_rec:
        if ei in sh_set and math.isfinite(r_min_sh[ei]) and r_min_sh[ei] >= 1.0:
            rows.append(rc); cols.append(m + ei); vals.append(float(r_min_sh[ei]))
            for ej in F_rec:
                if ej != ei:
                    rows.append(rc); cols.append(ej); vals.append(-1.0)
            b_ub.append(0.0); rc += 1

    A_ub = csc_matrix((vals, (rows, cols)), shape=(rc, n_vars))
    res = linprog(c_obj, A_ub=A_ub, b_ub=np.array(b_ub), bounds=bounds, method="highs")
    T_2pLP = float(res.fun) if res.success else math.inf

    return {
        "N_match2pt": N_match2pt,
        "N_forest": N_forest,
        "N_comb": N_comb,
        "T_2pLP": T_2pLP,
    }


def eval_combinatorial_theorist(inst: PureGraphInstance, base: Dict[str, object]) -> Dict[str, object]:
    """Compute ALL Combinatorial-Theorist bounds (Thms 1a–4c) on inst."""
    n = inst.n
    F = inst.failed_edges
    m = len(F)
    d0: np.ndarray = base["_d0"]
    dH: np.ndarray = base["_dH"]
    comps: List[List[int]] = base["_comps"]
    c0 = len(comps)
    need = float(base["need"])
    Delta_rec_ex = float(base["Delta_rec_ex"])

    # Bridge check in G^H
    adj_H = [set() for _ in range(n)]
    for u, v in inst.edges:
        adj_H[u].add(v); adj_H[v].add(u)
    is_bridge_H = []
    for u, v in F:
        adj_H[u].remove(v); adj_H[v].remove(u)
        du = bfs_single_source(n, adj_H, u)
        adj_H[u].add(v); adj_H[v].add(u)
        is_bridge_H.append(not math.isfinite(du[v]))

    rec_bip, sh_sharp, sh_poly_inf, comp_of, par_classes = _compute_sharp_poly_ceilings(inst, d0, dH, comps, inst.w_tab)
    delta_pair, delta_deg = _compute_delta_merge_caps(inst, dH, comps, comp_of, inst.w_tab)
    r_min_sh = _compute_r_min_sh(c0, F, comp_of)

    # Sharp-poly combinatorial bounds
    res_poly = _eval_comb_given_ceilings(
        c0, F, inst.costs, comp_of, par_classes, rec_bip, sh_sharp, Delta_rec_ex, delta_deg, r_min_sh, need, is_bridge_H
    )
    out: Dict[str, object] = {
        "N_LB_match_poly": res_poly["N_match2pt"],
        "N_LB_forest_poly": res_poly["N_forest"],
        "N_LB_comb_poly": res_poly["N_comb"],
        "T_LB_2pLP_poly": res_poly["T_2pLP"],
        "_rec_bip": rec_bip,
        "_sh_sharp": sh_sharp,
        "_delta_deg": delta_deg,
        "_comp_of": comp_of,
        "_par_classes": par_classes,
        "_r_min_sh": r_min_sh,
        "_is_bridge_H": is_bridge_H,
    }

    # Exact-ceiling combinatorial bounds (if 2^|F| ceilings available)
    if "_rec_ex" in base:
        res_ex = _eval_comb_given_ceilings(
            c0, F, inst.costs, comp_of, par_classes, base["_rec_ex"], base["_sh_ex"],
            Delta_rec_ex, delta_deg, r_min_sh, need, is_bridge_H
        )
        out.update({
            "N_LB_match_ex": res_ex["N_match2pt"],
            "N_LB_forest_ex": res_ex["N_forest"],
            "N_LB_comb_ex": res_ex["N_comb"],
            "T_LB_2pLP_ex": res_ex["T_2pLP"],
        })

    # Thm 4c: Profile-Universal N_{LB,inf}^{comb} and N_{LB,inf}^{radius}
    Dinf0 = float(base["Dinf0"])
    eps_inf = float(base["eps_inf"])
    if Dinf0 - eps_inf <= 1e-12:
        out["N_inf_LB_comb"] = 0
        out["N_inf_LB_radius"] = 0
    else:
        w_one = make_w_table(n, profile="const1")
        rec_bip_inf, _, _, _, _ = _compute_sharp_poly_ceilings(inst, d0, dH, comps, w_one)
        _, delta_deg_inf = _compute_delta_merge_caps(inst, dH, comps, comp_of, w_one)
        res_inf_direct = _eval_comb_given_ceilings(
            c0, F, inst.costs, comp_of, par_classes, rec_bip_inf, sh_poly_inf,
            float(base["Delta_rec_top"]), delta_deg_inf, r_min_sh, Dinf0 - eps_inf, is_bridge_H
        )
        out["N_inf_LB_comb"] = res_inf_direct["N_comb"]

        # Fixed-radius step-profile maximization
        pairs = list(inst.pi.keys())
        pi_arr = np.array([inst.pi[k] for k in pairs], dtype=np.float64)
        px = np.array([k[0] for k in pairs], dtype=np.int64)
        py = np.array([k[1] for k in pairs], dtype=np.int64)
        h0 = d0[px, py]
        hH = dH[px, py]
        diam_H = int(np.max(dH))
        best_rad = 0
        for r0 in range(1, diam_H + 1):
            delta_r0 = float(np.sum(pi_arr[(h0 > r0) & (hH <= r0)]))
            req_r0 = delta_r0 - eps_inf
            if req_r0 <= 1e-12:
                continue
            w_step = make_w_table(n, profile="step", r0=r0)
            disc0 = ~np.isfinite(h0)
            Delta_rec_r0 = float(np.sum(pi_arr[disc0] * eval_w_vec(hH[disc0], w_step, n))) if np.any(disc0) else 0.0
            rec_r0, sh_r0, _, _, _ = _compute_sharp_poly_ceilings(inst, d0, dH, comps, w_step)
            _, ddeg_r0 = _compute_delta_merge_caps(inst, dH, comps, comp_of, w_step)
            res_r0 = _eval_comb_given_ceilings(
                c0, F, inst.costs, comp_of, par_classes, rec_r0, sh_r0,
                Delta_rec_r0, ddeg_r0, r_min_sh, req_r0, is_bridge_H
            )
            if res_r0["N_comb"] > best_rad:
                best_rad = int(res_r0["N_comb"])
        out["N_inf_LB_radius"] = best_rad

    return out


# =============================================================================
# 5. Path-LP-Theorist Bounds (Pillars A, B, C1, C2, D)
# =============================================================================

def compute_layered_bfs_all_sources(n: int, base_edges: Sequence[Tuple[int, int]], failed_edges: Sequence[Tuple[int, int]], q_max: Optional[int] = None) -> np.ndarray:
    m = len(failed_edges)
    Q = min(m, n - 1) if q_max is None else min(q_max, m, n - 1)
    adj0 = build_adj(n, base_edges)
    adjF = build_adj(n, failed_edges)
    res = np.full((n, n, Q + 1), np.inf, dtype=np.float64)
    for s in range(n):
        dist = np.full((n, Q + 1), np.inf, dtype=np.float64)
        dist[s, 0] = 0.0
        dq = deque([(s, 0)])
        while dq:
            u, b = dq.popleft()
            du = dist[u, b] + 1.0
            for v in adj0[u]:
                if dist[v, b] == np.inf:
                    dist[v, b] = du
                    dq.append((v, b))
            if b < Q:
                nb = b + 1
                for v in adjF[u]:
                    if dist[v, nb] == np.inf:
                        dist[v, nb] = du
                        dq.append((v, nb))
        res[s] = np.minimum.accumulate(dist, axis=1)
    return res


def compute_layered_bfs_single_source(n: int, adj0: Sequence[Sequence[int]], adjF: Sequence[Sequence[int]], s: int, Q: int) -> np.ndarray:
    dist = np.full((n, Q + 1), np.inf, dtype=np.float64)
    dist[s, 0] = 0.0
    dq = deque([(s, 0)])
    while dq:
        u, b = dq.popleft()
        du = dist[u, b] + 1.0
        for v in adj0[u]:
            if dist[v, b] == np.inf:
                dist[v, b] = du
                dq.append((v, b))
        if b < Q:
            nb = b + 1
            for v in adjF[u]:
                if dist[v, nb] == np.inf:
                    dist[v, nb] = du
                    dq.append((v, nb))
    return np.minimum.accumulate(dist, axis=1)


def compute_hop_inverted_min_cost(n: int, base_edges: Sequence[Tuple[int, int]], failed_edges: Sequence[Tuple[int, int]], costs: np.ndarray) -> np.ndarray:
    wadj: List[List[Tuple[int, float]]] = [[] for _ in range(n)]
    for u, v in base_edges:
        wadj[u].append((v, 0.0)); wadj[v].append((u, 0.0))
    for i, (u, v) in enumerate(failed_edges):
        c = float(costs[i])
        wadj[u].append((v, c)); wadj[v].append((u, c))
    C_min = np.full((n, n, n), np.inf, dtype=np.float64)
    for s in range(n):
        f = np.full((n, n), np.inf, dtype=np.float64)
        f[s, 0] = 0.0
        for l in range(1, n):
            prev = f[:, l - 1]
            cur = prev.copy()
            for u in range(n):
                pu = prev[u]
                if not math.isfinite(pu):
                    continue
                for v, w in wadj[u]:
                    cand = pu + w
                    if cand < cur[v]:
                        cur[v] = cand
            f[:, l] = cur
        C_min[s] = f
    return C_min


def eval_pillar_A(inst: PureGraphInstance, base: Dict[str, object]) -> Dict[str, object]:
    n = inst.n
    F = inst.failed_edges
    m = len(F)
    w_tab = inst.w_tab
    pairs = list(inst.pi.keys())
    pi_arr = np.array([inst.pi[k] for k in pairs], dtype=np.float64)
    px = np.array([k[0] for k in pairs], dtype=np.int64)
    py = np.array([k[1] for k in pairs], dtype=np.int64)
    dH: np.ndarray = base["_dH"]
    hH = dH[px, py]
    Atar = float(base["Atar"])
    eps_inf = float(base["eps_inf"])

    Q = min(m, n - 1)
    h_bud_all = compute_layered_bfs_all_sources(n, inst.base_edges, F, q_max=Q)

    N_LB_bud, N_inf_LB_bud = m, m
    fw, fi = False, False
    for q in range(0, m + 1):
        hq = h_bud_all[px, py, min(q, Q)]
        if (not fw) and float(np.sum(pi_arr * eval_w_vec(hq, w_tab, n))) >= Atar - 1e-12:
            N_LB_bud = q; fw = True
        if (not fi) and eval_Dinf(hq, hH, pi_arr, n) <= eps_inf + 1e-12:
            N_inf_LB_bud = q; fi = True
        if fw and fi:
            break

    C_min = compute_hop_inverted_min_cost(n, inst.base_edges, F, inst.costs)
    pair_C = C_min[px, py, :]
    fin_vals = pair_C[np.isfinite(pair_C)]
    breakpoints = np.unique(np.concatenate(([0.0], fin_vals)))

    T_LB_cost, T_inf_LB_cost = float(np.sum(inst.costs)), float(np.sum(inst.costs))
    ftw, fti = False, False
    for T in breakpoints:
        feas = pair_C <= T + 1e-12
        any_f = np.any(feas, axis=1)
        first_l = np.argmax(feas, axis=1)
        hT = np.where(any_f, first_l.astype(np.float64), np.inf)
        if (not ftw) and float(np.sum(pi_arr * np.where(any_f, w_tab[first_l], 0.0))) >= Atar - 1e-12:
            T_LB_cost = float(T); ftw = True
        if (not fti) and eval_Dinf(hT, hH, pi_arr, n) <= eps_inf + 1e-12:
            T_inf_LB_cost = float(T); fti = True
        if ftw and fti:
            break

    return {
        "N_LB_bud": N_LB_bud, "N_inf_LB_bud": N_inf_LB_bud,
        "T_LB_cost": T_LB_cost, "T_inf_LB_cost": T_inf_LB_cost,
        "_h_bud_all": h_bud_all, "_C_min": C_min,
    }


def _build_cells(inst: PureGraphInstance, d0: np.ndarray, dH: np.ndarray):
    n = inst.n
    w_tab = inst.w_tab
    pairs = list(inst.pi.keys())
    pi_arr = np.array([inst.pi[k] for k in pairs], dtype=np.float64)
    cells, aff_pairs = [], []
    for ki, (x, y) in enumerate(pairs):
        dHk = int(dH[x, y])
        h0k = d0[x, y]
        if dHk < h0k:
            Rk = min(int(h0k) - 1, n - 1) if math.isfinite(h0k) else (n - 1)
            aff_pairs.append((ki, (x, y), dHk, Rk, h0k, float(pi_arr[ki])))
            for r in range(dHk, Rk + 1):
                beta = float(w_tab[n - 1]) if (r == n - 1 and not math.isfinite(h0k)) else float(w_tab[r] - w_tab[r + 1])
                cells.append((ki, (x, y), r, float(pi_arr[ki]), beta))
    return pairs, pi_arr, aff_pairs, cells


def _frac_cell_knapsack(prices: np.ndarray, gains: np.ndarray, need: float) -> float:
    if need <= 1e-12:
        return 0.0
    pos = gains > 1e-15
    p, g = prices[pos], gains[pos]
    if float(np.sum(g)) < need - 1e-11:
        return math.inf
    order = np.argsort(p / g)
    rem, tot = need, 0.0
    for idx in order:
        gi, pi = float(g[idx]), float(p[idx])
        if rem <= gi + 1e-15:
            tot += pi * min(1.0, max(0.0, rem / gi))
            rem = 0.0
            break
        tot += pi
        rem -= gi
    return tot if rem <= 1e-11 else math.inf


def eval_pillar_B(inst: PureGraphInstance, base: Dict[str, object], compute_rel: bool = True) -> Dict[str, object]:
    n = inst.n
    F = inst.failed_edges
    m = len(F)
    d0: np.ndarray = base["_d0"]
    dH: np.ndarray = base["_dH"]
    need = float(base["need"])
    pairs, pi_arr, aff_pairs, cells = _build_cells(inst, d0, dH)

    d_minus = [all_pairs_dist(n, [ed for ed in inst.edges if ed != e]) for e in F]
    W_ess = np.zeros(m, dtype=np.float64)
    cell_B = []
    gains = np.array([pik * beta for (_, _, _, pik, beta) in cells], dtype=np.float64)
    for ci, (ki, (x, y), r, pik, beta) in enumerate(cells):
        B_kr = [ei for ei in range(m) if d_minus[ei][x, y] > r]
        cell_B.append(B_kr)
        g = gains[ci]
        for ei in B_kr:
            W_ess[ei] += g

    prices_ess_cost = np.zeros(len(cells), dtype=np.float64)
    prices_ess_unit = np.zeros(len(cells), dtype=np.float64)
    for ci, B_kr in enumerate(cell_B):
        if B_kr:
            g = gains[ci]
            prices_ess_cost[ci] = g * sum(inst.costs[ei] / W_ess[ei] for ei in B_kr if W_ess[ei] > 0)
            prices_ess_unit[ci] = g * sum(1.0 / W_ess[ei] for ei in B_kr if W_ess[ei] > 0)

    T_LB_ess = _frac_cell_knapsack(prices_ess_cost, gains, need)
    N_LB_ess_raw = _frac_cell_knapsack(prices_ess_unit, gains, need)
    N_LB_ess = math.ceil(N_LB_ess_raw - 1e-9) if math.isfinite(N_LB_ess_raw) else m

    out: Dict[str, object] = {"T_LB_ess": T_LB_ess, "N_LB_ess": N_LB_ess, "_d_minus": d_minus}
    if not compute_rel:
        return out

    W_rel = np.zeros(m, dtype=np.float64)
    cell_R = []
    for ci, (ki, (x, y), r, pik, beta) in enumerate(cells):
        R_kr = [ei for ei, (u, v) in enumerate(F)
                if min(dH[x, u] + 1.0 + dH[v, y], dH[x, v] + 1.0 + dH[u, y]) <= r + 1e-9]
        cell_R.append(R_kr)
        g = gains[ci]
        for ei in R_kr:
            W_rel[ei] += g

    base_adj = build_adj(n, inst.base_edges)
    prices_rel_cost = np.zeros(len(cells), dtype=np.float64)
    prices_rel_unit = np.zeros(len(cells), dtype=np.float64)

    def min_weight_le_r(x: int, y: int, r: int, edge_w: Dict[int, float]) -> float:
        f = np.full(n, np.inf, dtype=np.float64)
        f[x] = 0.0
        for _ in range(r):
            nxt = f.copy()
            for u in range(n):
                fu = f[u]
                if math.isfinite(fu):
                    for v in base_adj[u]:
                        if fu < nxt[v]:
                            nxt[v] = fu
            for ei, (u, v) in enumerate(F):
                w = edge_w.get(ei, 0.0)
                if math.isfinite(f[u]) and f[u] + w < nxt[v]:
                    nxt[v] = f[u] + w
                if math.isfinite(f[v]) and f[v] + w < nxt[u]:
                    nxt[u] = f[v] + w
            f = nxt
        return float(f[y])

    for ci, (ki, (x, y), r, pik, beta) in enumerate(cells):
        R_kr = cell_R[ci]
        if not R_kr:
            continue
        g = gains[ci]
        ew_cost = {ei: inst.costs[ei] * g / W_rel[ei] for ei in R_kr if W_rel[ei] > 0}
        ew_unit = {ei: 1.0 * g / W_rel[ei] for ei in R_kr if W_rel[ei] > 0}
        prices_rel_cost[ci] = min_weight_le_r(x, y, r, ew_cost)
        prices_rel_unit[ci] = min_weight_le_r(x, y, r, ew_unit)

    T_LB_rel = _frac_cell_knapsack(prices_rel_cost, gains, need)
    N_LB_rel_raw = _frac_cell_knapsack(prices_rel_unit, gains, need)
    out["T_LB_rel"] = T_LB_rel
    out["N_LB_rel"] = math.ceil(N_LB_rel_raw - 1e-9) if math.isfinite(N_LB_rel_raw) else m
    return out


def eval_pillar_D(inst: PureGraphInstance, base: Dict[str, object], h_bud_all: np.ndarray) -> Dict[str, object]:
    n = inst.n
    F = inst.failed_edges
    m = len(F)
    Q = min(m, n - 1)
    w_tab, L_w = inst.w_tab, inst.L_w
    d0: np.ndarray = base["_d0"]
    comps: List[List[int]] = base["_comps"]
    c0 = len(comps)
    need = float(base["need"])

    pairs = list(inst.pi.keys())
    pi_arr = np.array([inst.pi[k] for k in pairs], dtype=np.float64)
    px = np.array([k[0] for k in pairs], dtype=np.int64)
    py = np.array([k[1] for k in pairs], dtype=np.int64)
    h0 = d0[px, py]
    disc0 = ~np.isfinite(h0)
    h0_bar = np.where(np.isfinite(h0), np.minimum(h0, n - 1), n - 1).astype(np.int64)
    w_h0_bar = w_tab[h0_bar]

    comp_of = np.zeros(n, dtype=np.int64)
    for cid, cnodes in enumerate(comps):
        for v in cnodes:
            comp_of[v] = cid
    c_px, c_py = comp_of[px], comp_of[py]

    adj0 = build_adj(n, inst.base_edges)
    rec_bud = np.zeros((m, m + 1), dtype=np.float64)
    sh_bud = np.zeros((m, m + 1), dtype=np.float64)
    Delta_rec_bud = np.zeros(m + 1, dtype=np.float64)
    for q in range(1, m + 1):
        hq = h_bud_all[px, py, min(q, Q)]
        fin_d = disc0 & np.isfinite(hq)
        if np.any(fin_d):
            Delta_rec_bud[q] = float(np.sum(pi_arr[fin_d] * eval_w_vec(hq[fin_d], w_tab, n)))

    for ei, (u, v) in enumerate(F):
        F_me = [F[j] for j in range(m) if j != ei]
        adjF_me = build_adj(n, F_me)
        Q_me = min(len(F_me), n - 1)
        du_bud = compute_layered_bfs_single_source(n, adj0, adjF_me, u, Q_me)
        dv_bud = compute_layered_bfs_single_source(n, adj0, adjF_me, v, Q_me)

        cadj = [[] for _ in range(c0)]
        for a_e, b_e in F_me:
            ca, cb = int(comp_of[a_e]), int(comp_of[b_e])
            if ca != cb:
                cadj[ca].append(cb); cadj[cb].append(ca)
        cdist = np.full((c0, c0), np.inf, dtype=np.float64)
        for s in range(c0):
            cdist[s] = bfs_single_source(c0, cadj, s)
        pair_cdist = cdist[c_px, c_py]

        is_bridge_H = not math.isfinite(du_bud[v, Q_me])
        if is_bridge_H:
            side_u = np.isfinite(du_bud[:, Q_me])
            omega_rec_mask = disc0 & (side_u[px] != side_u[py])
        else:
            omega_rec_mask = disc0

        s_bar = int(min(d0[u, v] - 1.0, n - 2)) if math.isfinite(d0[u, v]) else (n - 2)
        for q in range(1, m + 1):
            b_tot = q - 1
            h_through = np.full(len(pairs), np.inf, dtype=np.float64)
            for b1 in range(0, min(b_tot, Q_me) + 1):
                b2 = min(b_tot - b1, Q_me)
                c1 = du_bud[px, b1] + 1.0 + dv_bud[py, b2]
                c2 = dv_bud[px, b1] + 1.0 + du_bud[py, b2]
                h_through = np.minimum(h_through, np.minimum(c1, c2))
            if not math.isfinite(d0[u, v]):
                act_rec = omega_rec_mask & np.isfinite(h_through)
                if np.any(act_rec):
                    rec_bud[ei, q] = float(np.sum(pi_arr[act_rec] * eval_w_vec(h_through[act_rec], w_tab, n)))
            if math.isfinite(du_bud[v, min(q - 1, Q_me)]):
                act_sh = (pair_cdist <= q - 1 + 1e-9) & np.isfinite(h_through) & (h_through < h0_bar)
                if np.any(act_sh):
                    hm = h_through[act_sh].astype(np.int64)
                    hb = h0_bar[act_sh]
                    t1 = w_tab[hm] - w_h0_bar[act_sh]
                    t2 = L_w * np.minimum(s_bar, hb - hm)
                    sh_bud[ei, q] = float(np.sum(pi_arr[act_sh] * np.minimum(t1, t2)))

    N_LB_2p_poly_bud = 0 if need <= 1e-12 else m
    if need > 1e-12:
        for q in range(1, m + 1):
            sr = np.sort(rec_bud[:, q])[::-1]
            ss = np.sort(sh_bud[:, q])[::-1]
            best = 0.0
            for r in range(0, min(q, c0 - 1) + 1):
                val = min(float(np.sum(sr[:r])), float(Delta_rec_bud[q])) + float(np.sum(ss[: q - r]))
                if val > best:
                    best = val
            if best >= need - 1e-12:
                N_LB_2p_poly_bud = q
                break

    return {
        "N_LB_2p_poly_bud": N_LB_2p_poly_bud,
        "_rec_bud": rec_bud, "_sh_bud": sh_bud, "_Delta_rec_bud": Delta_rec_bud,
    }


def eval_pillar_C_cut_lp(
    inst: PureGraphInstance,
    base: Dict[str, object],
    h_bud_all: np.ndarray,
    C_min: np.ndarray,
    d_minus: List[np.ndarray],
    rec_bud: np.ndarray,
    sh_bud: np.ndarray,
    Delta_rec_bud: np.ndarray,
    gamma_poly: Optional[np.ndarray] = None,
) -> Dict[str, float]:
    n = inst.n
    F = inst.failed_edges
    m = len(F)
    Q = min(m, n - 1)
    c0 = int(base["c0"])
    d0: np.ndarray = base["_d0"]
    dH: np.ndarray = base["_dH"]
    need = float(base["need"])
    if need <= 1e-12:
        return {"N_LB_cut": 0, "T_LB_cut": 0.0, "N_inf_LB_cut": 0, "T_inf_LB_cut": 0.0}

    pairs, pi_arr, aff_pairs, cells = _build_cells(inst, d0, dH)
    num_c = len(cells)
    cell_gains = np.array([pik * beta for (_, _, _, pik, beta) in cells], dtype=np.float64)
    cell_idx = {(ki, r): ci for ci, (ki, _, r, _, _) in enumerate(cells)}

    base_rows, base_cols, base_vals, base_b = [], [], [], []
    rc = 0
    for ci, (ki, (x, y), r, pik, beta) in enumerate(cells):
        if (ki, r + 1) in cell_idx:
            base_rows.extend([rc, rc]); base_cols.extend([m + ci, m + cell_idx[(ki, r + 1)]]); base_vals.extend([1.0, -1.0])
            base_b.append(0.0); rc += 1
        for ei in range(m):
            if d_minus[ei][x, y] > r:
                base_rows.extend([rc, rc]); base_cols.extend([m + ci, ei]); base_vals.extend([1.0, -1.0])
                base_b.append(0.0); rc += 1
        R_kr = [ei for ei, (u, v) in enumerate(F)
                if min(dH[x, u] + 1.0 + dH[v, y], dH[x, v] + 1.0 + dH[u, y]) <= r + 1e-9]
        c_req = float(C_min[x, y, r])
        if R_kr and math.isfinite(c_req) and c_req > 0:
            base_rows.append(rc); base_cols.append(m + ci); base_vals.append(c_req)
            for ei in R_kr:
                base_rows.append(rc); base_cols.append(ei); base_vals.append(-inst.costs[ei])
            base_b.append(0.0); rc += 1
        u_req = None
        for b in range(Q + 1):
            if h_bud_all[x, y, b] <= r + 1e-9:
                u_req = float(b); break
        if R_kr and u_req is not None and u_req > 0:
            base_rows.append(rc); base_cols.append(m + ci); base_vals.append(u_req)
            for ei in R_kr:
                base_rows.append(rc); base_cols.append(ei); base_vals.append(-1.0)
            base_b.append(0.0); rc += 1

    # Binary search over q in 1..m for budget-gated N_LB^{cut}
    def feasible_q(q: int) -> bool:
        qb = min(q, Q)
        rows = list(base_rows); cols = list(base_cols); vals = list(base_vals); b_ub = list(base_b)
        rc_q = rc
        n_vars = m + num_c + 2 * m + 1
        xr_off, xs_off, zr_idx = m + num_c, m + num_c + m, m + num_c + 2 * m
        for ei in range(m):
            rows.append(rc_q); cols.append(ei); vals.append(1.0)
        b_ub.append(float(q)); rc_q += 1
        for ei in range(m):
            rows.append(rc_q); cols.append(xr_off + ei); vals.append(1.0)
        b_ub.append(float(c0 - 1)); rc_q += 1
        rows.append(rc_q); cols.append(zr_idx); vals.append(1.0)
        for ei in range(m):
            rows.append(rc_q); cols.append(xr_off + ei); vals.append(-rec_bud[ei, q])
        b_ub.append(0.0); rc_q += 1
        for ci in range(num_c):
            rows.append(rc_q); cols.append(m + ci); vals.append(cell_gains[ci])
        rows.append(rc_q); cols.append(zr_idx); vals.append(-1.0)
        for ei in range(m):
            rows.append(rc_q); cols.append(xs_off + ei); vals.append(-sh_bud[ei, q])
        b_ub.append(0.0); rc_q += 1

        eq_r, eq_c, eq_v = [], [], []
        for ei in range(m):
            eq_r.extend([ei, ei, ei]); eq_c.extend([ei, xr_off + ei, xs_off + ei]); eq_v.extend([1.0, -1.0, -1.0])
        A_eq = csc_matrix((eq_v, (eq_r, eq_c)), shape=(m, n_vars))
        bounds = [(0.0, 1.0)] * m
        for ci, (_, (x, y), r, _, _) in enumerate(cells):
            bounds.append((0.0, 0.0 if h_bud_all[x, y, qb] > r + 1e-9 else 1.0))
        bounds += [(0.0, 1.0)] * (2 * m) + [(0.0, float(Delta_rec_bud[q]))]
        c_obj = np.zeros(n_vars, dtype=np.float64)
        c_obj[m:m + num_c] = -cell_gains
        A_ub = csc_matrix((vals, (rows, cols)), shape=(rc_q, n_vars))
        res = linprog(c_obj, A_ub=A_ub, b_ub=np.array(b_ub), A_eq=A_eq, b_eq=np.zeros(m), bounds=bounds, method="highs")
        return bool(res.success and (-res.fun) >= need - 1e-10)

    lo, hi = 1, m
    while lo < hi:
        mid = (lo + hi) // 2
        if feasible_q(mid):
            hi = mid
        else:
            lo = mid + 1
    N_LB_cut = lo if feasible_q(lo) else m

    # Cost minimization T_LB^{cut} (+ optional single-edge poly cap)
    # Soundness-preserving tiny-coefficient filter (HiGHS drops matrix entries < 1e-9)
    n_vars = m + num_c
    rows = list(base_rows); cols = list(base_cols); vals = list(base_vals); b_ub = list(base_b)
    rc_t = rc
    dropped_g = float(np.sum(cell_gains[cell_gains < 1e-8]))
    for ci in range(num_c):
        if cell_gains[ci] >= 1e-8:
            rows.append(rc_t); cols.append(m + ci); vals.append(-cell_gains[ci])
    b_ub.append(-max(0.0, need - dropped_g - 1e-11)); rc_t += 1
    if gamma_poly is not None:
        # Equivalent in cost-min LP (since y can be uniformly scaled down to sum g y == need)
        # and eliminates HiGHS opposite-sign scaling ill-conditioning.
        for ei in range(m):
            if gamma_poly[ei] >= 1e-12:
                rows.append(rc_t); cols.append(ei); vals.append(-float(gamma_poly[ei]))
        b_ub.append(-max(0.0, need - 1e-11)); rc_t += 1
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[:m] = inst.costs
    A_ub = csc_matrix((vals, (rows, cols)), shape=(rc_t, n_vars))
    res_t = linprog(c_obj, A_ub=A_ub, b_ub=np.array(b_ub), bounds=[(0.0, 1.0)] * n_vars, method="highs")
    T_LB_cut = float(res_t.fun) if res_t.success else math.inf

    # Universal D_inf via LP_cut
    Dinf0, eps_inf = float(base["Dinf0"]), float(base["eps_inf"])
    if Dinf0 - eps_inf <= 1e-12:
        N_inf_LB_cut, T_inf_LB_cut = 0, 0.0
    else:
        px = np.array([k[0] for k in pairs], dtype=np.int64)
        py = np.array([k[1] for k in pairs], dtype=np.int64)
        h0, hH = d0[px, py], dH[px, py]
        rows_i = list(base_rows); cols_i = list(base_cols); vals_i = list(base_vals); b_i = list(base_b)
        rc_i = rc
        for r in range(1, n):
            req_r = float(np.sum(pi_arr[(h0 > r) & (hH <= r)])) - eps_inf
            if req_r > 1e-12:
                for ci, (ki, _, rc_cell, pik, _) in enumerate(cells):
                    if rc_cell == r:
                        rows_i.append(rc_i); cols_i.append(m + ci); vals_i.append(-pik)
                b_i.append(-req_r); rc_i += 1
        A_ub_i = csc_matrix((vals_i, (rows_i, cols_i)), shape=(rc_i, n_vars))
        res_ti = linprog(c_obj, A_ub=A_ub_i, b_ub=np.array(b_i), bounds=[(0.0, 1.0)] * n_vars, method="highs")
        T_inf_LB_cut = float(res_ti.fun) if res_ti.success else math.inf
        c_u = np.zeros(n_vars, dtype=np.float64); c_u[:m] = 1.0
        res_ni = linprog(c_u, A_ub=A_ub_i, b_ub=np.array(b_i), bounds=[(0.0, 1.0)] * n_vars, method="highs")
        N_inf_LB_cut = math.ceil(float(res_ni.fun) - 1e-10) if res_ni.success else m

    return {
        "N_LB_cut": N_LB_cut, "T_LB_cut": T_LB_cut,
        "N_inf_LB_cut": N_inf_LB_cut, "T_inf_LB_cut": T_inf_LB_cut,
    }


def eval_pillar_C_pair_lp(
    inst: PureGraphInstance,
    base: Dict[str, object],
    h_bud_all: np.ndarray,
    rec_bud: np.ndarray,
    sh_bud: np.ndarray,
    Delta_rec_bud: np.ndarray,
    gamma_poly: Optional[np.ndarray] = None,
    compute_universal: bool = True,
) -> Dict[str, float]:
    n = inst.n
    F = inst.failed_edges
    m = len(F)
    Q = min(m, n - 1)
    c0 = int(base["c0"])
    d0: np.ndarray = base["_d0"]
    dH: np.ndarray = base["_dH"]
    need = float(base["need"])
    w_tab = inst.w_tab

    if need <= 1e-12:
        out = {"N_LB_LP": 0, "T_LB_LP": 0.0}
        if compute_universal:
            out.update({"N_inf_LB_LP": 0, "T_inf_LB_LP": 0.0})
        return out

    pairs, pi_arr, aff_pairs, _ = _build_cells(inst, d0, dH)
    F_map = {e: ei for ei, e in enumerate(F)}

    z_info = []
    z_by_pair: List[List[Tuple[int, int]]] = [[] for _ in range(len(aff_pairs))]
    for ai, (ki, (x, y), dHk, Rk, h0k, pik) in enumerate(aff_pairs):
        w_h0 = float(w_tab[int(h0k)]) if math.isfinite(h0k) else 0.0
        for l in range(dHk, Rk + 1):
            z_col = m + len(z_info)
            z_info.append((ai, x, y, l, pik * (float(w_tab[l]) - w_h0), pik))
            z_by_pair[ai].append((z_col, l))

    num_z = len(z_info)
    f_col_cur = m + num_z
    eq_rows, eq_cols, eq_vals = [], [], []
    eq_rc = 0
    ub_rows, ub_cols, ub_vals, ub_b = [], [], [], []
    ub_rc = 0

    for ai, (ki, (x, y), dHk, Rk, h0k, pik) in enumerate(aff_pairs):
        for z_col, _ in z_by_pair[ai]:
            ub_rows.append(ub_rc); ub_cols.append(z_col); ub_vals.append(1.0)
        ub_b.append(1.0); ub_rc += 1

        node_to_eq: Dict[Tuple[int, int], int] = {}
        active_by_l: List[set] = [set() for _ in range(Rk + 1)]
        for l in range(Rk + 1):
            for v in range(n):
                if dH[x, v] <= l + 1e-9 and l + dH[v, y] <= Rk + 1e-9:
                    active_by_l[l].add(v)
                    node_to_eq[(v, l)] = eq_rc
                    eq_rc += 1

        src_eq = node_to_eq[(x, 0)]
        for z_col, _ in z_by_pair[ai]:
            eq_rows.append(src_eq); eq_cols.append(z_col); eq_vals.append(-1.0)
        for z_col, l in z_by_pair[ai]:
            if (y, l) in node_to_eq:
                eq_rows.append(node_to_eq[(y, l)]); eq_cols.append(z_col); eq_vals.append(-1.0)

        failed_arc_cols: Dict[int, List[int]] = {}
        for l in range(Rk):
            vc, vn = active_by_l[l], active_by_l[l + 1]
            for (u, v) in inst.edges:
                ei = F_map.get((u, v), -1)
                for au, av in ((u, v), (v, u)):
                    if au in vc and av in vn:
                        col = f_col_cur; f_col_cur += 1
                        eq_rows.append(node_to_eq[(au, l)]); eq_cols.append(col); eq_vals.append(1.0 if (l == 0 and au == x) else -1.0)
                        eq_rows.append(node_to_eq[(av, l + 1)]); eq_cols.append(col); eq_vals.append(1.0)
                        if ei >= 0:
                            failed_arc_cols.setdefault(ei, []).append(col)
        for ei, acols in failed_arc_cols.items():
            for col in acols:
                ub_rows.append(ub_rc); ub_cols.append(col); ub_vals.append(1.0)
            ub_rows.append(ub_rc); ub_cols.append(ei); ub_vals.append(-1.0)
            ub_b.append(0.0); ub_rc += 1

    base_n_vars = f_col_cur
    z_gains = np.array([item[4] for item in z_info], dtype=np.float64)

    # Binary search over q in 1..m for budget-gated N_LB^{LP}
    def feasible_q_lp(q: int) -> bool:
        qb = min(q, Q)
        rows_u = list(ub_rows); cols_u = list(ub_cols); vals_u = list(ub_vals); b_u = list(ub_b)
        rc_u = ub_rc
        rows_e = list(eq_rows); cols_e = list(eq_cols); vals_e = list(eq_vals)
        rc_e = eq_rc

        n_vars = base_n_vars + 2 * m + 1
        xr_off, xs_off, zr_idx = base_n_vars, base_n_vars + m, base_n_vars + 2 * m
        for ei in range(m):
            rows_u.append(rc_u); cols_u.append(ei); vals_u.append(1.0)
        b_u.append(float(q)); rc_u += 1
        for ei in range(m):
            rows_u.append(rc_u); cols_u.append(xr_off + ei); vals_u.append(1.0)
        b_u.append(float(c0 - 1)); rc_u += 1
        rows_u.append(rc_u); cols_u.append(zr_idx); vals_u.append(1.0)
        for ei in range(m):
            rows_u.append(rc_u); cols_u.append(xr_off + ei); vals_u.append(-rec_bud[ei, q])
        b_u.append(0.0); rc_u += 1
        for zi in range(num_z):
            rows_u.append(rc_u); cols_u.append(m + zi); vals_u.append(z_gains[zi])
        rows_u.append(rc_u); cols_u.append(zr_idx); vals_u.append(-1.0)
        for ei in range(m):
            rows_u.append(rc_u); cols_u.append(xs_off + ei); vals_u.append(-sh_bud[ei, q])
        b_u.append(0.0); rc_u += 1
        for ei in range(m):
            rows_e.extend([rc_e, rc_e, rc_e]); cols_e.extend([ei, xr_off + ei, xs_off + ei]); vals_e.extend([1.0, -1.0, -1.0])
            rc_e += 1
        bounds = [(0.0, 1.0)] * m
        for ai, x, y, l, _, _ in z_info:
            bounds.append((0.0, 0.0 if l < h_bud_all[x, y, qb] - 1e-9 else 1.0))
        bounds += [(0.0, None)] * (base_n_vars - m - num_z) + [(0.0, 1.0)] * (2 * m) + [(0.0, float(Delta_rec_bud[q]))]
        c_obj = np.zeros(n_vars, dtype=np.float64)
        c_obj[m:m + num_z] = -z_gains
        A_ub = csc_matrix((vals_u, (rows_u, cols_u)), shape=(rc_u, n_vars))
        A_eq = csc_matrix((vals_e, (rows_e, cols_e)), shape=(rc_e, n_vars))
        res = linprog(c_obj, A_ub=A_ub, b_ub=np.array(b_u), A_eq=A_eq, b_eq=np.zeros(rc_e), bounds=bounds, method="highs")
        return bool(res.success and (-res.fun) >= need - 1e-10)

    lo, hi = 1, m
    while lo < hi:
        mid = (lo + hi) // 2
        if feasible_q_lp(mid):
            hi = mid
        else:
            lo = mid + 1
    N_LB_LP = lo if feasible_q_lp(lo) else m

    # Cost minimization T_LB^{LP}
    rows_u = list(ub_rows); cols_u = list(ub_cols); vals_u = list(ub_vals); b_u = list(ub_b)
    rc_u = ub_rc
    dropped_z = float(np.sum(z_gains[z_gains < 1e-8]))
    for zi in range(num_z):
        if z_gains[zi] >= 1e-8:
            rows_u.append(rc_u); cols_u.append(m + zi); vals_u.append(-z_gains[zi])
    b_u.append(-max(0.0, need - dropped_z - 1e-11)); rc_u += 1
    if gamma_poly is not None:
        for ei in range(m):
            if gamma_poly[ei] >= 1e-12:
                rows_u.append(rc_u); cols_u.append(ei); vals_u.append(-float(gamma_poly[ei]))
        b_u.append(-max(0.0, need - 1e-11)); rc_u += 1

    c_obj = np.zeros(base_n_vars, dtype=np.float64); c_obj[:m] = inst.costs
    bounds = [(0.0, 1.0)] * m + [(0.0, 1.0)] * num_z + [(0.0, None)] * (base_n_vars - m - num_z)
    A_ub = csc_matrix((vals_u, (rows_u, cols_u)), shape=(rc_u, base_n_vars))
    A_eq = csc_matrix((eq_vals, (eq_rows, eq_cols)), shape=(eq_rc, base_n_vars))
    res_t = linprog(c_obj, A_ub=A_ub, b_ub=np.array(b_u), A_eq=A_eq, b_eq=np.zeros(eq_rc), bounds=bounds, method="highs")
    T_LB_LP = float(res_t.fun) if res_t.success else math.inf

    out = {"N_LB_LP": N_LB_LP, "T_LB_LP": T_LB_LP}
    if compute_universal:
        Dinf0, eps_inf = float(base["Dinf0"]), float(base["eps_inf"])
        if Dinf0 - eps_inf <= 1e-12:
            out["N_inf_LB_LP"], out["T_inf_LB_LP"] = 0, 0.0
        else:
            px = np.array([k[0] for k in pairs], dtype=np.int64)
            py = np.array([k[1] for k in pairs], dtype=np.int64)
            h0, hH = d0[px, py], dH[px, py]
            rows_u = list(ub_rows); cols_u = list(ub_cols); vals_u = list(ub_vals); b_u = list(ub_b)
            rc_u = ub_rc
            for r in range(1, n):
                req_r = float(np.sum(pi_arr[(h0 > r) & (hH <= r)])) - eps_inf
                if req_r > 1e-12:
                    for zi, (ai, x, y, l, _, pik) in enumerate(z_info):
                        if l <= r and h0[aff_pairs[ai][0]] > r:
                            rows_u.append(rc_u); cols_u.append(m + zi); vals_u.append(-pik)
                    b_u.append(-req_r); rc_u += 1
            A_ub_i = csc_matrix((vals_u, (rows_u, cols_u)), shape=(rc_u, base_n_vars))
            res_ti = linprog(c_obj, A_ub=A_ub_i, b_ub=np.array(b_u), A_eq=A_eq, b_eq=np.zeros(eq_rc), bounds=bounds, method="highs")
            out["T_inf_LB_LP"] = float(res_ti.fun) if res_ti.success else math.inf
            c_u = np.zeros(base_n_vars, dtype=np.float64); c_u[:m] = 1.0
            res_ni = linprog(c_u, A_ub=A_ub_i, b_ub=np.array(b_u), A_eq=A_eq, b_eq=np.zeros(eq_rc), bounds=bounds, method="highs")
            out["N_inf_LB_LP"] = math.ceil(float(res_ni.fun) - 1e-10) if res_ni.success else m
    return out


# =============================================================================
# 6. Unified Instance Runner + Verification Assertions
# =============================================================================

def run_full_instance(
    inst: PureGraphInstance,
    run_exact: bool = True,
    run_rel: bool = True,
    run_pair_lp: bool = True,
    assert_soundness: bool = True,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    base = eval_paper_and_exact(inst, run_exact=run_exact)
    t_comb0 = time.perf_counter()
    comb = eval_combinatorial_theorist(inst, base)
    t_comb = time.perf_counter() - t_comb0

    t_A0 = time.perf_counter()
    pA = eval_pillar_A(inst, base)
    t_A = time.perf_counter() - t_A0

    t_B0 = time.perf_counter()
    pB = eval_pillar_B(inst, base, compute_rel=run_rel)
    t_B = time.perf_counter() - t_B0

    t_D0 = time.perf_counter()
    pD = eval_pillar_D(inst, base, pA["_h_bud_all"])
    t_D = time.perf_counter() - t_D0

    gamma_poly = np.maximum(base["_rec_poly"], base["_sh_poly"])
    t_C10 = time.perf_counter()
    pC1 = eval_pillar_C_cut_lp(
        inst, base, pA["_h_bud_all"], pA["_C_min"], pB["_d_minus"],
        pD["_rec_bud"], pD["_sh_bud"], pD["_Delta_rec_bud"], gamma_poly=gamma_poly,
    )
    t_C1 = time.perf_counter() - t_C10

    t_C2 = 0.0
    if run_pair_lp:
        t_C20 = time.perf_counter()
        pC2 = eval_pillar_C_pair_lp(
            inst, base, pA["_h_bud_all"], pD["_rec_bud"], pD["_sh_bud"], pD["_Delta_rec_bud"],
            gamma_poly=gamma_poly, compute_universal=True,
        )
        t_C2 = time.perf_counter() - t_C20
    else:
        pC2 = {"N_LB_LP": None, "T_LB_LP": None, "N_inf_LB_LP": None, "T_inf_LB_LP": None}

    res = {
        "name": inst.name, "n": inst.n, "E": len(inst.edges), "F": len(inst.failed_edges),
        "c0": base["c0"], "D0": base["D0"],
        # Exact ground truth
        "N_w_star": base.get("N_w_star"), "T_w_star": base.get("T_w_star"),
        "N_inf_star": base.get("N_inf_star"), "T_inf_star": base.get("T_inf_star"),
        # Paper baselines
        "N_LB_top": base.get("N_LB_top"), "N_LB_ex": base.get("N_LB_ex"),
        "N_LB_2p_top": base.get("N_LB_2p_top"), "N_LB_2p_ex": base.get("N_LB_2p_ex"),
        "N_LB_2p_poly": base["N_LB_2p_poly"],
        "T_LB_cum_ex": base.get("T_LB_cum_ex"), "T_LB_cum_poly": base["T_LB_cum_poly"],
        "N_inf_LB_ex": base.get("N_inf_LB_ex"),
        # Combinatorial-theorist
        "N_LB_match_poly": comb["N_LB_match_poly"], "N_LB_forest_poly": comb["N_LB_forest_poly"],
        "N_LB_comb_poly": comb["N_LB_comb_poly"], "T_LB_2pLP_poly": comb["T_LB_2pLP_poly"],
        "N_LB_match_ex": comb.get("N_LB_match_ex"), "N_LB_forest_ex": comb.get("N_LB_forest_ex"),
        "N_LB_comb_ex": comb.get("N_LB_comb_ex"), "T_LB_2pLP_ex": comb.get("T_LB_2pLP_ex"),
        "N_inf_LB_comb": comb["N_inf_LB_comb"], "N_inf_LB_radius": comb["N_inf_LB_radius"],
        # Path-LP-theorist
        "N_LB_bud": pA["N_LB_bud"], "T_LB_cost": pA["T_LB_cost"],
        "N_inf_LB_bud": pA["N_inf_LB_bud"], "T_inf_LB_cost": pA["T_inf_LB_cost"],
        "N_LB_ess": pB["N_LB_ess"], "T_LB_ess": pB["T_LB_ess"],
        "N_LB_rel": pB.get("N_LB_rel"), "T_LB_rel": pB.get("T_LB_rel"),
        "N_LB_2p_poly_bud": pD["N_LB_2p_poly_bud"],
        "N_LB_cut": pC1["N_LB_cut"], "T_LB_cut": pC1["T_LB_cut"],
        "N_inf_LB_cut": pC1["N_inf_LB_cut"], "T_inf_LB_cut": pC1["T_inf_LB_cut"],
        "N_LB_LP": pC2["N_LB_LP"], "T_LB_LP": pC2["T_LB_LP"],
        "N_inf_LB_LP": pC2["N_inf_LB_LP"], "T_inf_LB_LP": pC2["T_inf_LB_LP"],
        # Timings (ms)
        "t_comb_ms": t_comb * 1000.0, "t_A_ms": t_A * 1000.0, "t_B_ms": t_B * 1000.0,
        "t_D_ms": t_D * 1000.0, "t_C1_ms": t_C1 * 1000.0, "t_C2_ms": t_C2 * 1000.0,
        "t_tot_ms": (time.perf_counter() - t0) * 1000.0,
    }

    if assert_soundness and res["N_w_star"] is not None:
        Ns, Ts = res["N_w_star"], res["T_w_star"]
        Nis, Tis = res["N_inf_star"], res["T_inf_star"]
        violations = []

        # Soundness checks for N_w^*
        for k in ["N_LB_top", "N_LB_ex", "N_LB_2p_top", "N_LB_2p_ex", "N_LB_2p_poly",
                  "N_LB_match_poly", "N_LB_forest_poly", "N_LB_comb_poly",
                  "N_LB_match_ex", "N_LB_forest_ex", "N_LB_comb_ex",
                  "N_LB_bud", "N_LB_ess", "N_LB_rel", "N_LB_2p_poly_bud", "N_LB_cut", "N_LB_LP"]:
            v = res.get(k)
            if v is not None and v > Ns:
                violations.append(f"SOUNDNESS {k}={v} > N_w*={Ns}")
        # Soundness checks for T_w^*
        for k in ["T_LB_cum_ex", "T_LB_cum_poly", "T_LB_2pLP_poly", "T_LB_2pLP_ex",
                  "T_LB_cost", "T_LB_ess", "T_LB_rel", "T_LB_cut", "T_LB_LP"]:
            v = res.get(k)
            if v is not None and v > Ts + 1e-6:
                violations.append(f"SOUNDNESS {k}={v:.6f} > T_w*={Ts:.6f}")
        # Soundness checks for universal N_inf^*, T_inf^*
        for k in ["N_inf_LB_ex", "N_inf_LB_comb", "N_inf_LB_radius", "N_inf_LB_bud", "N_inf_LB_cut", "N_inf_LB_LP"]:
            v = res.get(k)
            if v is not None and v > Nis:
                violations.append(f"SOUNDNESS {k}={v} > N_inf*={Nis}")
        for k in ["T_inf_LB_cost", "T_inf_LB_cut", "T_inf_LB_LP"]:
            v = res.get(k)
            if v is not None and v > Tis + 1e-6:
                violations.append(f"SOUNDNESS {k}={v:.6f} > T_inf*={Tis:.6f}")

        # Dominance checks claimed by theorists
        if np.any(comb["_rec_bip"] > base["_rec_poly"] + 1e-9):
            violations.append("DOMINANCE rec_bip > rec_poly")
        if np.any(comb["_sh_sharp"] > base["_sh_poly"] + 1e-9):
            violations.append("DOMINANCE sh_sharp > sh_poly")
        if res["N_LB_comb_poly"] < res["N_LB_2p_poly"]:
            violations.append(f"DOMINANCE N_comb_poly={res['N_LB_comb_poly']} < N_2p_poly={res['N_LB_2p_poly']}")
        if res["N_LB_comb_ex"] < res["N_LB_2p_ex"]:
            violations.append(f"DOMINANCE N_comb_ex={res['N_LB_comb_ex']} < N_2p_ex={res['N_LB_2p_ex']}")
        if res["N_LB_2p_poly_bud"] < res["N_LB_2p_poly"]:
            violations.append(f"DOMINANCE N_poly_bud={res['N_LB_2p_poly_bud']} < N_2p_poly={res['N_LB_2p_poly']}")
        if res["T_LB_2pLP_poly"] < res["T_LB_cum_poly"] - 1e-6:
            violations.append(f"DOMINANCE T_2pLP_poly={res['T_LB_2pLP_poly']} < T_cum_poly={res['T_LB_cum_poly']}")
        if res["T_LB_2pLP_ex"] < res["T_LB_cum_ex"] - 1e-6:
            violations.append(f"DOMINANCE T_2pLP_ex={res['T_LB_2pLP_ex']} < T_cum_ex={res['T_LB_cum_ex']}")
        if res["T_LB_LP"] is not None and res["T_LB_LP"] < res["T_LB_cum_poly"] - 1e-6:
            violations.append(f"DOMINANCE T_LP={res['T_LB_LP']} < T_cum_poly={res['T_LB_cum_poly']}")

        res["violations"] = violations
    else:
        res["violations"] = []
    return res


def run_all_benchmarks():
    summary: Dict[str, object] = {}

    # -------------------------------------------------------------------------
    # SUITE 1: Canonical Paper Topologies (Table 1 & Fig. 4b)
    # -------------------------------------------------------------------------
    print("\n================ SUITE 1: CANONICAL PAPER TOPOLOGIES ================")
    canon_suite = [
        (PureGraphInstance("NSFNET-14", 14, NSFNET_EDGES, NSFNET_FAIL_PAPER, NSFNET_COSTS_PAPER), True, True),
        (PureGraphInstance("USNET-24", 24, USNET24_EDGES, USNET24_FAIL_PAPER, USNET24_COSTS_PAPER), False, False),
        (PureGraphInstance("Grid-36", 36, GRID36_EDGES, GRID36_FAIL_PAPER, GRID36_COSTS_PAPER), False, False),
        (PureGraphInstance("BA-40", 40, BA40_EDGES, BA40_FAIL_PAPER, BA40_COSTS_PAPER), False, False),
    ]
    canon_rows = []
    for inst, do_rel, do_pair in canon_suite:
        r = run_full_instance(inst, run_exact=True, run_rel=do_rel, run_pair_lp=do_pair)
        canon_rows.append(r)
        assert not r["violations"], f"VIOLATIONS on {inst.name}: {r['violations']}"
        print(
            f"{r['name']:10s} | N*={r['N_w_star']} | Paper(poly={r['N_LB_2p_poly']}, ex={r['N_LB_2p_ex']}) | "
            f"Comb(poly={r['N_LB_comb_poly']}, ex={r['N_LB_comb_ex']}) | "
            f"PathLP(bud={r['N_LB_bud']}, ess={r['N_LB_ess']}, pbud={r['N_LB_2p_poly_bud']}, cutLP={r['N_LB_cut']}, pairLP={r['N_LB_LP']}) | "
            f"T*={r['T_w_star']:.1f} (poly={r['T_LB_cum_poly']:.2f}, ex={r['T_LB_cum_ex']:.2f}, 2pLP_p={r['T_LB_2pLP_poly']:.2f}, "
            f"2pLP_e={r['T_LB_2pLP_ex']:.2f}, cost={r['T_LB_cost']:.2f}, ess={r['T_LB_ess']:.2f}, cutLP={r['T_LB_cut']:.2f}, pairLP={r['T_LB_LP']}) | "
            f"Ninf*={r['N_inf_star']} (ex={r['N_inf_LB_ex']}, comb={r['N_inf_LB_comb']}, rad={r['N_inf_LB_radius']}, bud={r['N_inf_LB_bud']}, cut={r['N_inf_LB_cut']}, pair={r['N_inf_LB_LP']}) | "
            f"ms(comb={r['t_comb_ms']:.0f}, cut={r['t_C1_ms']:.0f}, pair={r['t_C2_ms']:.0f})"
        )
    summary["canonical"] = canon_rows

    # -------------------------------------------------------------------------
    # SUITE 2: Separation & Structural Stress-Test Instances
    # -------------------------------------------------------------------------
    print("\n================ SUITE 2: SEPARATION & STRUCTURAL STRESS TESTS ================")
    sep_suite = [
        make_barbell_example(0.80),
        make_barbell_example(0.50),
        make_serial_shortcut_c8(),
        make_two_corridor_example(),
        make_redundant_parallel_serial_example(),
        make_twin_star_6(),
        make_parallel_bridge_7(),
        make_chain_3xK3(),
        make_c6_antipodal(),
        make_serial_corridor_instance(k_serial=4, clique_sz=4),
        make_parallel_bridge_clusters_instance(),
    ]
    sep_rows = []
    for inst in sep_suite:
        r = run_full_instance(inst, run_exact=True, run_rel=True, run_pair_lp=True)
        sep_rows.append(r)
        assert not r["violations"], f"VIOLATIONS on {inst.name}: {r['violations']}"
        print(
            f"{r['name']:26s} | N*={r['N_w_star']} | Paper(p={r['N_LB_2p_poly']}, e={r['N_LB_2p_ex']}) | "
            f"Comb(m={r['N_LB_match_ex']}, f={r['N_LB_forest_ex']}, cp={r['N_LB_comb_poly']}, ce={r['N_LB_comb_ex']}) | "
            f"PathLP(bud={r['N_LB_bud']}, ess={r['N_LB_ess']}, rel={r['N_LB_rel']}, pbud={r['N_LB_2p_poly_bud']}, cut={r['N_LB_cut']}, pair={r['N_LB_LP']}) | "
            f"T*={r['T_w_star']:.1f} (ex={r['T_LB_cum_ex']:.2f}, 2pLP_e={r['T_LB_2pLP_ex']:.2f}, cost={r['T_LB_cost']:.2f}, ess={r['T_LB_ess']:.2f}, cut={r['T_LB_cut']:.2f}, pair={r['T_LB_LP']:.2f}) | "
            f"Ninf*={r['N_inf_star']}(rad={r['N_inf_LB_radius']}, cut={r['N_inf_LB_cut']}, pair={r['N_inf_LB_LP']})"
        )
    summary["separation"] = sep_rows

    # -------------------------------------------------------------------------
    # SUITE 3: NSFNET-14 Ensembles (14 Regional Cuts + 20 Random Cuts + 7 Profile/Prior Sweeps)
    # -------------------------------------------------------------------------
    print("\n================ SUITE 3: NSFNET-14 ENSEMBLES & PROFILE SWEEP ================")
    rng_ens = np.random.default_rng(202601)
    # 3a) All 14 vertex-centered regional cuts on NSFNET-14
    reg_rows = []
    for v in range(14):
        f_reg = regional_cut_edges(14, NSFNET_EDGES, v, 10)
        inst = PureGraphInstance(f"NSFNET-Reg-{v}", 14, NSFNET_EDGES, f_reg, NSFNET_COSTS_PAPER)
        r = run_full_instance(inst, run_exact=True, run_rel=False, run_pair_lp=False)
        assert not r["violations"], f"VIOLATIONS on {inst.name}: {r['violations']}"
        reg_rows.append(r)

    # 3b) 20 random |F|=10 cuts on NSFNET-14
    rand_rows = []
    for t in range(20):
        idx = rng_ens.choice(len(NSFNET_EDGES), size=10, replace=False)
        f_rnd = [NSFNET_EDGES[int(i)] for i in sorted(idx)]
        inst = PureGraphInstance(f"NSFNET-Rand-{t}", 14, NSFNET_EDGES, f_rnd, NSFNET_COSTS_PAPER)
        r = run_full_instance(inst, run_exact=True, run_rel=False, run_pair_lp=False)
        assert not r["violations"], f"VIOLATIONS on {inst.name}: {r['violations']}"
        rand_rows.append(r)

    # 3c) Profile & non-uniform prior sweep on NSFNET-14 paper cut
    prof_rows = []
    for label, a_v, th_v, pr_name in [
        ("Log(0.5,4)", 0.5, 4.0, "uniform"),
        ("Log(1.0,2)", 1.0, 2.0, "uniform"),
        ("Log(1.0,4)", 1.0, 4.0, "uniform"),
        ("Log(1.0,6)", 1.0, 6.0, "uniform"),
        ("Log(2.0,4)", 2.0, 4.0, "uniform"),
        ("Zipf-0.8", 1.0, 4.0, "zipf"),
        ("Gravity", 1.0, 4.0, "gravity"),
    ]:
        pi_p = make_prior(14, NSFNET_EDGES, pr_name, seed=2026)
        inst = PureGraphInstance(f"NSFNET-{label}", 14, NSFNET_EDGES, NSFNET_FAIL_PAPER, NSFNET_COSTS_PAPER, pi=pi_p, a=a_v, theta=th_v)
        r = run_full_instance(inst, run_exact=True, run_rel=False, run_pair_lp=True)
        assert not r["violations"], f"VIOLATIONS on {inst.name}: {r['violations']}"
        prof_rows.append(r)

    def summarize_group(label: str, rows: List[Dict[str, object]]):
        keys_N = ["N_LB_2p_poly", "N_LB_2p_ex", "N_LB_comb_poly", "N_LB_comb_ex",
                  "N_LB_bud", "N_LB_ess", "N_LB_2p_poly_bud", "N_LB_cut", "N_LB_LP", "N_w_star"]
        keys_T = ["T_LB_cum_poly", "T_LB_cum_ex", "T_LB_2pLP_poly", "T_LB_2pLP_ex",
                  "T_LB_cost", "T_LB_ess", "T_LB_cut", "T_LB_LP", "T_w_star"]
        n_r = len(rows)
        ns = np.array([r["N_w_star"] for r in rows], dtype=np.float64)
        ts = np.array([r["T_w_star"] for r in rows], dtype=np.float64)
        print(f"--- {label} (M={n_r}) ---")
        parts_N = []
        for k in keys_N:
            vals = [r[k] for r in rows if r.get(k) is not None]
            if len(vals) == n_r:
                arr = np.array(vals, dtype=np.float64)
                ratio = float(np.mean(arr / np.maximum(ns, 1.0)))
                exact_pct = 100.0 * float(np.mean(arr == ns))
                parts_N.append(f"{k}={np.mean(arr):.2f} ({ratio*100:.1f}%, ex={exact_pct:.0f}%)")
        print("  N: " + " | ".join(parts_N))
        parts_T = []
        for k in keys_T:
            vals = [r[k] for r in rows if r.get(k) is not None]
            if len(vals) == n_r:
                arr = np.array(vals, dtype=np.float64)
                ratio = float(np.mean(arr / np.maximum(ts, 1e-9)))
                parts_T.append(f"{k}={np.mean(arr):.2f} ({ratio*100:.1f}%)")
        print("  T: " + " | ".join(parts_T))

    summarize_group("NSFNET-14 Regional Cuts", reg_rows)
    summarize_group("NSFNET-14 Random Cuts", rand_rows)
    summarize_group("NSFNET-14 Profile/Prior Sweep", prof_rows)
    summary["nsfnet_reg"] = reg_rows
    summary["nsfnet_rand"] = rand_rows
    summary["nsfnet_prof"] = prof_rows

    # -------------------------------------------------------------------------
    # SUITE 4: Adversarial Soundness & Dominance Fuzzer (300 Random Graphs)
    # -------------------------------------------------------------------------
    print("\n================ SUITE 4: 300-GRAPH ADVERSARIAL SOUNDNESS & DOMINANCE FUZZER ================")
    fuzz_rows = []
    all_violations = []
    t_f0 = time.perf_counter()
    for seed in range(1000, 1300):
        inst = make_random_fuzz_instance(seed)
        r = run_full_instance(inst, run_exact=True, run_rel=True, run_pair_lp=True, assert_soundness=True)
        if r["violations"]:
            all_violations.append((seed, inst.name, r["violations"]))
            print(f"  [!!! VIOLATION seed={seed}]: {r['violations']}")
        fuzz_rows.append(r)
    dt_f = time.perf_counter() - t_f0
    print(f"Fuzzed 300 random graphs in {dt_f:.1f}s -> TOTAL VIOLATIONS: {len(all_violations)}")
    summarize_group("300-Graph Random Fuzz Suite", fuzz_rows)

    # Pairwise strict-win counters on the 300 fuzz graphs
    n_f = len(fuzz_rows)
    win_stats = {}
    for label, k_new, k_base in [
        ("Comb_poly > Paper_poly (N)", "N_LB_comb_poly", "N_LB_2p_poly"),
        ("Comb_ex > Paper_ex (N)", "N_LB_comb_ex", "N_LB_2p_ex"),
        ("PolyBud > Paper_poly (N)", "N_LB_2p_poly_bud", "N_LB_2p_poly"),
        ("Bud > Paper_ex (N)", "N_LB_bud", "N_LB_2p_ex"),
        ("Ess > Paper_ex (N)", "N_LB_ess", "N_LB_2p_ex"),
        ("CutLP > Paper_ex (N)", "N_LB_cut", "N_LB_2p_ex"),
        ("PairLP > Paper_ex (N)", "N_LB_LP", "N_LB_2p_ex"),
        ("PairLP > CutLP (N)", "N_LB_LP", "N_LB_cut"),
        ("PairLP == N_w* (exact)", "N_LB_LP", "N_w_star"),
        ("CutLP == N_w* (exact)", "N_LB_cut", "N_w_star"),
        ("2pLP_poly > Paper_cum_poly (T)", "T_LB_2pLP_poly", "T_LB_cum_poly"),
        ("2pLP_ex > Paper_cum_ex (T)", "T_LB_2pLP_ex", "T_LB_cum_ex"),
        ("CutLP > Paper_cum_ex (T)", "T_LB_cut", "T_LB_cum_ex"),
        ("PairLP > Paper_cum_ex (T)", "T_LB_LP", "T_LB_cum_ex"),
        ("PairLP > CutLP (T)", "T_LB_LP", "T_LB_cut"),
        ("Radius > Inf_ex (N_inf)", "N_inf_LB_radius", "N_inf_LB_ex"),
        ("CutLP_inf > Inf_ex (N_inf)", "N_inf_LB_cut", "N_inf_LB_ex"),
        ("PairLP_inf > Inf_ex (N_inf)", "N_inf_LB_LP", "N_inf_LB_ex"),
    ]:
        if "== N_w*" in label:
            cnt = sum(1 for r in fuzz_rows if r[k_new] == r[k_base])
        else:
            cnt = sum(1 for r in fuzz_rows if r[k_new] > r[k_base] + 1e-6)
        win_stats[label] = f"{cnt}/{n_f} ({100.0*cnt/n_f:.1f}%)"
        print(f"  {label:32s}: {win_stats[label]}")

    summary["fuzz_violations"] = all_violations
    summary["fuzz_win_stats"] = win_stats
    summary["fuzz_rows_count"] = n_f
    return summary


if __name__ == "__main__":
    run_all_benchmarks()
