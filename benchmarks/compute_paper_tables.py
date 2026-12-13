#!/usr/bin/env python3
"""Compute exact paper-parity numbers for Tables 3 and 4 with the new Lean-verified bounds."""
import sys
import time
import numpy as np
import networkx as nx

from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import benchmark as bm

NSFNET_F = [(7,8),(3,10),(2,5),(0,7),(5,9),(1,3),(4,6),(8,13),(10,11),(0,2)]
USNET24_F = [(11,15),(6,8),(8,9),(5,10),(8,11),(7,9),(5,8),(2,6),(16,22),(17,23)]


def run_table3_sensitivity():
    print("=== TABLE 3: Profile & Prior Sensitivity (14 instances) ===", flush=True)
    topos = [
        ("NSFNET",   14, bm.NSFNET_EDGES,  NSFNET_F),
        ("USNET-24", 24, bm.USNET24_EDGES, USNET24_F),
    ]
    queries = [
        ("(0.5,4)",  0.5, 4.0, "uniform"),
        ("(1.0,2)",  1.0, 2.0, "uniform"),
        ("(1.0,4)",  1.0, 4.0, "uniform"),
        ("(1.0,6)",  1.0, 6.0, "uniform"),
        ("(2.0,4)",  2.0, 4.0, "uniform"),
        ("Zipf 0.8", 1.0, 4.0, "zipf"),
        ("Gravity",  1.0, 4.0, "gravity"),
    ]
    for tname, n, edges, F in topos:
        edges_c = [bm.canon_edge(u, v) for u, v in edges]
        F_c = [bm.canon_edge(u, v) for u, v in F]
        for qname, a, theta, prior_kind in queries:
            prior = bm.make_prior(n, edges_c, profile=prior_kind, seed=2026) if prior_kind != "uniform" else None
            inst = bm.PureGraphInstance(
                name=f"{tname}_{qname}",
                n=n,
                edges=edges_c,
                failed_edges=F_c,
                costs=[1.0] * len(F_c),
                pi=prior or {},
                profile="logistic",
                a=a,
                theta=theta,
                frac_target=0.90,
            )
            res = bm.run_full_instance(inst, run_exact=True, run_rel=False, run_pair_lp=(n == 14), assert_soundness=True)
            pair_s = str(res["N_LB_LP"]) if res["N_LB_LP"] is not None else "-"
            print(
                f"  {tname:8s} | {qname:8s} | D0={res['D0']:.3f} | 2p_ex={res['N_LB_2p_ex']} | "
                f"comb_poly={res['N_LB_comb_poly']} | ess={res['N_LB_ess']} | cutLP={res['N_LB_cut']} | "
                f"pairLP={pair_s} | N*={res['N_w_star']}",
                flush=True,
            )


def select_large_fail_set(G, k_fail, seed):
    eb = nx.edge_betweenness_centrality(G)
    sorted_e = sorted(eb.keys(), key=lambda e: (-eb[e], bm.canon_edge(e[0], e[1])))
    top6 = [bm.canon_edge(u, v) for u, v in sorted_e[:6]]
    rem = [bm.canon_edge(u, v) for u, v in sorted_e[6:]]
    rng = np.random.default_rng(seed)
    idx = rng.choice(len(rem), size=k_fail - 6, replace=False)
    return top6 + [rem[i] for i in idx]


def run_table4_scalability():
    print("\n=== TABLE 4: Large-Scale Scalability (n in [100, 200]) ===", flush=True)
    G100 = nx.convert_node_labels_to_integers(nx.grid_2d_graph(10, 10))
    G120 = nx.barabasi_albert_graph(120, 2, seed=2026)
    G150 = nx.watts_strogatz_graph(150, 4, 0.15, seed=2026)
    G200 = nx.barabasi_albert_graph(200, 2, seed=2026)
    specs = [
        ("Grid-100", G100, 25, 201),
        ("BA-120",   G120, 30, 202),
        ("WS-150",   G150, 35, 203),
        ("BA-200",   G200, 40, 204),
    ]
    for name, G, k_fail, seed in specs:
        n = G.number_of_nodes()
        edges = [bm.canon_edge(u, v) for u, v in G.edges()]
        F = select_large_fail_set(G, k_fail, seed)
        inst = bm.PureGraphInstance(
            name=name,
            n=n,
            edges=edges,
            failed_edges=F,
            costs=[1.0] * len(F),
            profile="logistic",
            a=1.0,
            theta=4.0,
            frac_target=0.90,
        )
        t0 = time.perf_counter()
        base = bm.eval_paper_and_exact(inst, run_exact=False)
        t_poly = time.perf_counter() - t0

        t1 = time.perf_counter()
        comb = bm.eval_combinatorial_theorist(inst, base)
        t_comb = time.perf_counter() - t1

        t2 = time.perf_counter()
        pB = bm.eval_pillar_B(inst, base, compute_rel=False)
        t_ess = time.perf_counter() - t2

        print(
            f"  {name:8s} | c0={base['c0']} | D0={base['D0']:.4f} | "
            f"2p_poly={base['N_LB_2p_poly']} ({t_poly*1e3:.0f}ms) | "
            f"comb_poly={comb['N_LB_comb_poly']} ({t_comb*1e3:.0f}ms) | "
            f"ess={pB['N_LB_ess']} ({t_ess:.2f}s)",
            flush=True,
        )


if __name__ == "__main__":
    run_table3_sensitivity()
    run_table4_scalability()
