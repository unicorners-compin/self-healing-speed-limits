#!/usr/bin/env python3
"""Run the complete ns-3 packet experiment and independently verify its gates.

Build first with ./ns3 build self_healing_ns3_val. This runner never configures
ns-3. Each worker executes the already built binary in a fresh process.
"""
import concurrent.futures
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import statistics
import subprocess
import time
from collections import deque

HERE = Path(__file__).resolve().parent
NS3 = Path(os.environ.get('NS3_DIR', str(Path.home() / 'ns-3.47')))
BINARY = NS3 / 'build/scratch/ns3.47-self_healing_ns3_val-default'
INPUT = HERE / 'ground_truth_schedules.json'
SEEDS = [1, 2, 3, 4, 5]
TARGETS = {'probe': None, 'light': .25, 'medium': .60, 'heavy': .90}


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def distances(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    result = {}
    for u in range(n):
        dist = {u: 0}
        queue = deque([u])
        while queue:
            a = queue.popleft()
            for b in adj[a]:
                if b not in dist:
                    dist[b] = dist[a] + 1
                    queue.append(b)
        for v in range(u + 1, n):
            result[u, v] = dist.get(v)
    return result


def weight(h):
    return 0.0 if h is None else 1.0 / (1.0 + math.exp(h - 4.0))


def execute(task):
    name, n, edges, regime, seed, step, rate = task
    args = [str(BINARY), f'--n={n}', f'--seed={seed}', f'--mode={regime}',
            f'--rate={rate:.17g}', '--edges=' + ';'.join(f'{u},{v}' for u, v in edges)]
    env = os.environ.copy()
    env['LD_LIBRARY_PATH'] = str(NS3 / 'build/lib') + ':' + env.get('LD_LIBRARY_PATH', '')
    proc = subprocess.run(args, capture_output=True, text=True, env=env, timeout=180)
    if proc.returncode:
        raise RuntimeError(f'{name}/{regime}/{seed}/{step}: exit {proc.returncode}\n{proc.stderr}')
    r = json.loads(proc.stdout)
    r.update(topology=name, regime=regime, seed=seed, step=step,
             packets_per_second_per_direction=rate, edges=edges)
    return r


def git_revision(path):
    return subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'], text=True).strip()


def verify(data, truth):
    runs = data['runs']
    assert len(runs) == 440, len(runs)
    assert len({(r['topology'], r['regime'], r['seed'], r['step']) for r in runs}) == 440
    violations = 0
    max_excess = -math.inf
    gaps = []
    pair_checks = 0
    thresholds = []
    for r in runs:
        g = truth[r['topology']]
        ds = distances(g['n'], r['edges'])
        assert len(r['pairs']) == g['num_pairs']
        assert len({p['pairId'] for p in r['pairs']}) == g['num_pairs']
        assert len(r['directed_links']) == 2 * len(r['edges'])
        assert {(l['u'], l['v']) for l in r['directed_links']} == {e for u, v in r['edges'] for e in [(u, v), (v, u)]}
        a = sum(weight(h) for h in ds.values()) / g['num_pairs']
        assert abs(a - g['pure_graph_A_by_step'][r['step']]) < 1e-12
        assert abs(sum(p['score'] for p in r['pairs']) / g['num_pairs'] - r['S_ns3']) < 1e-12
        r['A_w'] = a
        r['probe_alignment_gap'] = a - r['S_ns3'] if r['regime'] == 'probe' else None
        for pair_id, p in enumerate(r['pairs']):
            assert p['pairId'] == pair_id
            h = ds[p['u'], p['v']]
            p['shortest_hops'] = h
            p['envelope'] = weight(h)
            assert 0 <= p['rxCount'] <= p['txCount']
            pdr = p['rxCount'] / p['txCount'] if p['txCount'] else 0
            delay = p['delaySumNs'] / p['rxCount'] / 1e6 if p['rxCount'] else 0
            score = pdr / (1 + math.exp(delay / 50 - 4)) if p['rxCount'] else 0
            assert abs(pdr - p['pdr']) < 1e-12
            assert abs(delay - p['avgDelayMs']) < 1e-10
            assert abs(p['h_eff'] - delay / 50) < 1e-12
            assert abs(score - p['score']) < 1e-12
            if p['rxCount']:
                assert h is not None
                assert delay >= 50 * h
            if h is None:
                assert p['rxCount'] == 0
            excess = p['score'] - weight(h)
            max_excess = max(max_excess, excess)
            violations += excess > 1e-12
            pair_checks += 1
            assert p['score'] <= weight(h) + 1e-12, (r['topology'], r['step'], p)
            if r['regime'] == 'probe':
                assert p['txCount'] >= 6, (r['topology'], r['step'], p)
                if h is not None:
                    assert p['rxCount'] == p['txCount'], (r['topology'], r['step'], p)
        for link in r['directed_links']:
            assert link['wire_bytes'] == 1030 * link['packets']
            assert link['routed_pair_count'] == len(set(link['routed_pair_ids']))
            assert abs(link['utilization'] - link['wire_bytes'] * 8 / (2 * 1e7)) < 1e-12
        r['peak_directed_utilization'] = max(l['utilization'] for l in r['directed_links'])
        r['queue_drops'] = sum(l['queue_drops'] for l in r['directed_links'])
        if r['regime'] == 'probe':
            gap = a - r['S_ns3']
            gaps.append(gap)
            assert 0 <= gap <= .03, (r['topology'], r['seed'], r['step'], gap)
            assert r['queue_drops'] == 0
    assert violations == 0
    assert max_excess <= 0, max_excess
    for name, g in truth.items():
        graph_first = next(i for i, a in enumerate(g['pure_graph_A_by_step']) if a >= g['A_tar_90pct'])
        assert graph_first == g['N_w_star']
        for regime in TARGETS:
            for seed in SEEDS:
                curve = [next(r['S_ns3'] for r in runs if (r['topology'], r['regime'], r['seed'], r['step']) == (name, regime, seed, step)) for step in range(11)]
                abs_step = next((i for i, s in enumerate(curve) if s >= g['A_tar_90pct']), None)
                rel_target = curve[0] + .9 * (curve[10] - curve[0])
                rel_step = next((i for i, s in enumerate(curve) if s >= rel_target), None)
                assert (11 if abs_step is None else abs_step) >= g['N_w_star'] >= g['N_LB_cut']
                thresholds.append(dict(topology=name, regime=regime, seed=seed,
                                       N_ns3_abs=abs_step, N_ns3_rel=rel_step,
                                       absolute_target=g['A_tar_90pct'], relative_target=rel_target,
                                       N_w_star=g['N_w_star'], N_LB_cut=g['N_LB_cut']))
    return dict(all_passed=True, runs=440, per_pair_checks=pair_checks,
                envelope_violations=violations, max_envelope_excess=max_excess,
                probe_gap_min=min(gaps), probe_gap_max=max(gaps),
                probe_empty_windows=0, probe_connected_packet_losses=0,
                lower_bound_checks=len(thresholds), thresholds=thresholds)


def summary(data, truth):
    v = data['verification']
    lines = ['# ns-3.47 packet-level self-healing validation', '',
             f"Run `{data['run_id']}`: all **440** independent runs and **{v['per_pair_checks']:,}** per-pair checks passed.", '',
             'Physical model: 10 Mbps, 50 ms propagation per link, 50-packet DropTail device queues; device flow control disabled so all overflow reaches DropTail; no queue discs. '
             'UDP payload 1000 bytes including a serialized 17-byte measurement header; actual PPP packets 1030 bytes. '
             'Deterministic Ipv4GlobalRouting ECMP selection. Each restoration step is a fresh process.', '',
             'Warmup [0, 0.5), measurement [0.5, 2.5), drain through 3.5 seconds. '
             'Pairs aggregate both half-rate directions. All measurement attempts enter the PDR denominator, including no-route sends. '
             'Only window-tagged packets enter receiver statistics, including drain arrivals. '
             'Wire utilization and DropTail drops use events within [0.5, 2.5). '
             'Wire counters count complete frames starting in the window, so boundary frames can make the measured utilization slightly exceed 100%.', '',
             '## Healthy-graph calibration', '',
             'A separate healthy-graph probe per topology counts the unique pair IDs actually observed on every directed '
             'PhyTxBegin trace over the full warmup/measurement/drain. With deterministic routing these give actual directed route counts. '
             'Load rates use `target * 10,000,000 / (max_directed_pairs * 1030 * 8)` packets/s/direction. '
             'Targets are expected stationary offered utilization; finite Poisson samples and queues produce different measured values. '
             'Calibration probes are additional to the 440 main runs.', '',
             '| Topology | Actual max directed pairs/link | Probe peak | Light rate | Medium rate | Heavy rate |',
             '|---|---:|---:|---:|---:|---:|']
    for name, c in data['calibration'].items():
        rates=c['rates']
        lines.append(f"| {name} | {c['max_directed_pairs_on_healthy_link']} | {100*c['observed_peak_utilization']:.3f}% | {rates['light']:.6f} | {rates['medium']:.6f} | {rates['heavy']:.6f} |")
    lines += ['', '## Hard gates', '',
              f"Envelope violations: **{v['envelope_violations']}**; exact maximum `s_k - w_14(h)` = **{v['max_envelope_excess']!r}**. "
              f"Probe `A_w - S_ns3` range: **[{v['probe_gap_min']:.9f}, {v['probe_gap_max']:.9f}]**, within [0, 0.03]. "
              'No probe empty windows, connected-pair packet losses or queue drops.', '',
              'All 40 topology/load/seed absolute hitting-time checks satisfy `N_ns3_abs >= N_w_star >= N_LB_cut`. '
              '`>10` means the absolute target was never reached; JSON stores null. Relative hitting times use each seed’s measured endpoints.', '',
              '| Topology | Load | N_abs seeds 1–5 | N_rel seeds 1–5 | Healthy peak utilization, mean (range) | Total queue drops, steps × seeds |',
              '|---|---|---|---|---|---:|']
    for name in truth:
        for regime in TARGETS:
            ts=[t for t in v['thresholds'] if t['topology']==name and t['regime']==regime]
            selected=[r for r in data['runs'] if r['topology']==name and r['regime']==regime]
            us=[r['peak_directed_utilization']*100 for r in selected if r['step']==10]
            show=lambda key: ', '.join('>10' if t[key] is None else str(t[key]) for t in ts)
            lines.append(f"| {name} | {regime} | {show('N_ns3_abs')} | {show('N_ns3_rel')} | {statistics.mean(us):.2f}% ({min(us):.2f}–{max(us):.2f}%) | {sum(r['queue_drops'] for r in selected)} |")
    lines += ['', '## Mean service trajectories (five seeds)', '', '| Topology | Load | S_ns3 at steps 0 through 10 |', '|---|---|---|']
    for name in truth:
        for regime in TARGETS:
            curve=[statistics.mean(r['S_ns3'] for r in data['runs'] if r['topology']==name and r['regime']==regime and r['step']==step) for step in range(11)]
            lines.append(f"| {name} | {regime} | " + ', '.join(f'{s:.6f}' for s in curve) + ' |')
    lines += ['', 'Ground-truth bounds `(N_w_star, N_LB_2p_poly, N_LB_2p_ex, N_LB_ess, N_LB_cut)`: '
              + '; '.join(name + ': ' + str(tuple(g[k] for k in ['N_w_star', 'N_LB_2p_poly', 'N_LB_2p_ex', 'N_LB_ess', 'N_LB_cut'])) for name, g in truth.items()) + '.',
              '', '## Reproduction and provenance', '',
              '`./ns3 build self_healing_ns3_val` then '
              '`python3 ns3_validation/run_ns3_validation.py`.', '',
              f"Workers: {data['workers']}; seeds: 1–5; elapsed: {data['elapsed_seconds']:.1f} seconds. "
              'The JSON contains authoritative inputs, calibration traces, all per-pair raw counts/delay sums and computed scores, '
              'all per-directed-link bytes/drops/utilization/route IDs, thresholds, software/source/input hashes and verification results.', '',
              'Build environment: the initial ns3 wrapper automatic scratch-target refresh found a stale cached Eigen include path. '
              'Its missing-path cache entry was cleared and ccache was redirected to /tmp, retaining Ninja/default build options; '
              'no ns-3 core source was changed and no `./ns3 configure` was invoked.', '',
              'Retention: review, pending scientific selection. Results are local; COS publication was not requested. '
              'ClickHouse was not used. These runs validate this fixed trajectory and finite traffic window, not all possible schedules or loads.', '']
    return '\n'.join(lines)


def main():
    start=time.monotonic()
    started_at=datetime.datetime.now(datetime.timezone.utc)
    run_id=started_at.strftime('ns3-self-healing-%Y%m%dT%H%M%SZ')
    truth=json.loads(INPUT.read_text())
    assert set(truth) == {'NSFNET', 'USNET-24'}
    assert BINARY.is_file(), f'Build first: {BINARY}'
    for g in truth.values():
        assert len(g['greedy_order']) == 10
        canon=lambda es: {tuple(sorted(e)) for e in es}
        assert canon(g['base_edges']) | canon(g['greedy_order']) == canon(g['edges'])
        assert canon(g['failed_edges']) == canon(g['greedy_order'])
        assert not canon(g['base_edges']) & canon(g['greedy_order'])
        assert g['num_pairs'] == g['n']*(g['n']-1)//2
    workers=min(8, os.cpu_count() or 1)
    calibration={}
    tasks=[]
    for name,g in truth.items():
        edges=g['base_edges']+g['greedy_order']
        r=execute((name,g['n'],edges,'probe',1,10,1.5))
        assert all(p['txCount']==6 and p['rxCount']==6 for p in r['pairs'])
        assert sum(l['queue_drops'] for l in r['directed_links']) == 0
        # Cross-check route observations against independent shortest-hop totals.
        ds=distances(g['n'],edges)
        assert sum(l['routed_pair_count'] for l in r['directed_links']) == 2*sum(ds.values())
        max_pairs=max(l['routed_pair_count'] for l in r['directed_links'])
        rates={mode: 1.5 if target is None else target*1e7/(max_pairs*1030*8) for mode,target in TARGETS.items()}
        calibration[name]=dict(max_directed_pairs_on_healthy_link=max_pairs,
                               observed_peak_utilization=max(l['utilization'] for l in r['directed_links']),
                               expected_probe_peak_utilization=max_pairs*1.5*1030*8/1e7,
                               rates=rates, probe=r)
        print(f'{name}: actual max directed pairs/link={max_pairs}, rates={rates}', flush=True)
        for mode in TARGETS:
            for seed in SEEDS:
                for step in range(11):
                    tasks.append((name,g['n'],g['base_edges']+g['greedy_order'][:step],mode,seed,step,rates[mode]))
    runs=[]
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
        futures=[pool.submit(execute,task) for task in tasks]
        for future in concurrent.futures.as_completed(futures):
            runs.append(future.result())
            if len(runs)%20 == 0:
                print(f'Completed {len(runs)}/440 ({time.monotonic()-start:.1f}s)', flush=True)
    runs.sort(key=lambda r:(r['topology'],list(TARGETS).index(r['regime']),r['seed'],r['step']))
    now=datetime.datetime.now(datetime.timezone.utc)
    data=dict(schema_version=1, run_id=run_id, started_at=started_at.isoformat(),
              owner='rzy', purpose='Packet-level validation of fixed greedy restoration trajectories on NSFNET-14 and USNET-24',
              completed_at=now.isoformat(), classification='review', classification_reason='Pending scientific evidence selection',
              publication_status='local_only_not_requested', clickhouse_status='not_used', workers=workers,
              seeds=SEEDS, config=dict(ns3_version='3.47', rate_bps=10000000, propagation_ms=50,
              device_queue='DropTailQueue<Packet>', queue_packets=50, queue_disc=None, device_flow_control=False,
              udp_payload_bytes=1000, ppp_wire_bytes=1030, header_bytes=17,
              warmup=[0,.5], measurement=[.5,2.5], drain=[2.5,3.5],
              probe_rate_per_direction=1.5, poisson_target_healthy_utilizations=TARGETS,
              rng_run=1, phase_stream=1, arrival_streams='100+directed_flow_index'),
              provenance=dict(host=platform.node(), platform=platform.platform(), python=platform.python_version(),
                              ns3_commit=git_revision(NS3),
                              input_path=str(INPUT), input_sha256=sha256(INPUT),
                              cpp_sha256=sha256(NS3/'scratch/self_healing_ns3_val.cc'),
                              runner_sha256=sha256(__file__), binary_sha256=sha256(BINARY)),
              ground_truth=truth, calibration=calibration, runs=runs)
    # Preserve the complete observations even if a scientific gate fails.
    output=HERE/'ns3_results.json'
    try:
        data['verification']=verify(data,truth)
    except BaseException as exc:
        data['verification']=dict(all_passed=False,error=repr(exc))
        output.write_text(json.dumps(data,separators=(',',':'),allow_nan=False)+'\n')
        raise
    data['elapsed_seconds']=time.monotonic()-start
    output.write_text(json.dumps(data,separators=(',',':'),allow_nan=False)+'\n')
    (HERE/'ns3_results_summary.md').write_text(summary(data,truth) + f'\nResults JSON SHA-256: `{sha256(output)}`.\n')
    print(json.dumps({k:v for k,v in data['verification'].items() if k!='thresholds'},indent=2),flush=True)
    print(f'Results: {output}',flush=True)


if __name__ == '__main__':
    main()
