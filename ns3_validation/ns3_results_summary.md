# ns-3.47 packet-level self-healing validation

Run `ns3-self-healing-20261213T011236Z`: all **440** independent runs and **80,740** per-pair checks passed.

Physical model: 10 Mbps, 50 ms propagation per link, 50-packet DropTail device queues; device flow control disabled so all overflow reaches DropTail; no queue discs. UDP payload 1000 bytes including a serialized 17-byte measurement header; actual PPP packets 1030 bytes. Deterministic Ipv4GlobalRouting ECMP selection. Each restoration step is a fresh process.

Warmup [0, 0.5), measurement [0.5, 2.5), drain through 3.5 seconds. Pairs aggregate both half-rate directions. All measurement attempts enter the PDR denominator, including no-route sends. Only window-tagged packets enter receiver statistics, including drain arrivals. Wire utilization and DropTail drops use events within [0.5, 2.5). Wire counters count complete frames starting in the window, so boundary frames can make the measured utilization slightly exceed 100%.

## Healthy-graph calibration

A separate healthy-graph probe per topology counts the unique pair IDs actually observed on every directed PhyTxBegin trace over the full warmup/measurement/drain. With deterministic routing these give actual directed route counts. Load rates use `target * 10,000,000 / (max_directed_pairs * 1030 * 8)` packets/s/direction. Targets are expected stationary offered utilization; finite Poisson samples and queues produce different measured values. Calibration probes are additional to the 440 main runs.

| Topology | Actual max directed pairs/link | Probe peak | Light rate | Medium rate | Heavy rate |
|---|---:|---:|---:|---:|---:|
| NSFNET | 15 | 1.854% | 20.226537 | 48.543689 | 72.815534 |
| USNET-24 | 53 | 6.551% | 5.724492 | 13.738780 | 20.608170 |

## Hard gates

Envelope violations: **0**; exact maximum `s_k - w_14(h)` = **0.0**. Probe `A_w - S_ns3` range: **[0.003122915, 0.009807992]**, within [0, 0.03]. No probe empty windows, connected-pair packet losses or queue drops.

All 40 topology/load/seed absolute hitting-time checks satisfy `N_ns3_abs >= N_w_star >= N_LB_cut`. `>10` means the absolute target was never reached; JSON stores null. Relative hitting times use each seed’s measured endpoints.

| Topology | Load | N_abs seeds 1–5 | N_rel seeds 1–5 | Healthy peak utilization, mean (range) | Total queue drops, steps × seeds |
|---|---|---|---|---|---:|
| NSFNET | probe | 7, 7, 7, 7, 7 | 7, 7, 7, 7, 7 | 1.85% (1.85–1.85%) | 0 |
| NSFNET | light | 7, 7, 7, 7, 7 | 7, 7, 7, 7, 7 | 25.63% (24.56–27.03%) | 14868 |
| NSFNET | medium | 7, 7, 7, 7, 7 | 7, 7, 7, 7, 7 | 61.04% (59.66–62.75%) | 82012 |
| NSFNET | heavy | 8, 8, 8, 8, 8 | 8, 8, 8, 8, 8 | 92.21% (91.42–93.40%) | 259271 |
| USNET-24 | probe | 6, 6, 6, 6, 6 | 5, 5, 5, 5, 5 | 6.55% (6.55–6.55%) | 0 |
| USNET-24 | light | 6, 6, 6, 6, 6 | 5, 5, 5, 5, 5 | 25.57% (24.27–26.70%) | 0 |
| USNET-24 | medium | 6, 6, 6, 6, 6 | 5, 5, 5, 5, 5 | 60.51% (58.75–62.34%) | 10752 |
| USNET-24 | heavy | 9, 9, 9, 9, 9 | 9, 9, 9, 9, 9 | 90.45% (88.54–92.91%) | 62614 |

## Mean service trajectories (five seeds)

| Topology | Load | S_ns3 at steps 0 through 10 |
|---|---|---|
| NSFNET | probe | 0.282118, 0.404213, 0.517197, 0.652458, 0.690070, 0.747294, 0.773188, 0.793847, 0.816317, 0.828406, 0.835268 |
| NSFNET | light | 0.276582, 0.397722, 0.510949, 0.649648, 0.688205, 0.746134, 0.772260, 0.793130, 0.815762, 0.827930, 0.834830 |
| NSFNET | medium | 0.273635, 0.272404, 0.422968, 0.413141, 0.504272, 0.727474, 0.766142, 0.790137, 0.813951, 0.826532, 0.833540 |
| NSFNET | heavy | 0.209706, 0.207034, 0.310619, 0.311809, 0.380887, 0.528609, 0.589748, 0.702796, 0.793161, 0.821876, 0.829191 |
| USNET-24 | probe | 0.397892, 0.557625, 0.609884, 0.622790, 0.636639, 0.648037, 0.653799, 0.656621, 0.659190, 0.665880, 0.669449 |
| USNET-24 | light | 0.397786, 0.556400, 0.609233, 0.622184, 0.636096, 0.647566, 0.653332, 0.656184, 0.658763, 0.665497, 0.669089 |
| USNET-24 | medium | 0.397521, 0.466417, 0.603654, 0.618214, 0.633236, 0.645503, 0.651478, 0.654449, 0.657120, 0.664272, 0.667976 |
| USNET-24 | heavy | 0.397170, 0.394236, 0.520593, 0.540321, 0.560911, 0.600420, 0.613728, 0.621572, 0.631003, 0.657423, 0.664435 |

Ground-truth bounds `(N_w_star, N_LB_2p_poly, N_LB_2p_ex, N_LB_ess, N_LB_cut)`: NSFNET: (7, 2, 3, 5, 7); USNET-24: (5, 2, 2, 3, 5).

## Reproduction and provenance

`./ns3 build self_healing_ns3_val` then `python3 ns3_validation/run_ns3_validation.py`.

Workers: 8; seeds: 1–5; elapsed: 63.5 seconds. The JSON contains authoritative inputs, calibration traces, all per-pair raw counts/delay sums and computed scores, all per-directed-link bytes/drops/utilization/route IDs, thresholds, software/source/input hashes and verification results.

Build environment: the initial ns3 wrapper automatic scratch-target refresh found a stale cached Eigen include path. Its missing-path cache entry was cleared and ccache was redirected to /tmp, retaining Ninja/default build options; no ns-3 core source was changed and no `./ns3 configure` was invoked.

Retention: review, pending scientific selection. Results are local; COS publication was not requested. ClickHouse was not used. These runs validate this fixed trajectory and finite traffic window, not all possible schedules or loads.

Results JSON SHA-256: `047a0843200cbdfc4341051e319ea609eb6a9973c57becce68f5ff3595d86b11`.
