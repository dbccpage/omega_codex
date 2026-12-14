# Tier 3: Jeremy's got a job

AuthorityEffect: None. Design note; prices are rough orientation, not quotes. Deferred: adopt this when measurements show tier 4 cannot keep up (queue time, timeouts, minutes spent), not because income goes up.

## The idea

A salary pays for a modest, tidy setup: one GCP project, a personal card with a budget alert, and no new services scattered around. Runners are rented by the minute and vanish when idle. This is the next step up from today and the first one that removes the laptop from the critical path.

## Shape

| Piece | What | Job |
|---|---|---|
| Runners | ephemeral self-hosted GitHub runners on GCE spot VMs, one VM per job, destroyed after it, started by a small autoscaler (a Cloud Run job or the runner's ephemeral mode with a managed instance group) | self-hosted runner minutes have not counted against GitHub's allowance (check the current terms); GCE bills per second |
| Image | one Packer-baked Ubuntu image: Rust 1.97.0, Python 3.12, Node, Lean 4.33, Postgres 16 + wal2json, Redis, Docker | jobs start ready; no install step |
| Cache | one GCS bucket: sccache backend, Lean build tarballs, pip and npm caches | warm builds on fresh VMs |
| Nightly box | one larger spot VM (32–48 vCPU) started at night, stopped after | L3 in one place |
| Windows | one Windows spot VM, weekly and before a release | Windows parity without paying for it daily |
| GPU | none standing; rent one L4-class spot GPU by the hour for a declared L5 run | pay only for what runs |
| Budget | billing budget with alerts at 50%, 90% and 100%, plus an enforcement step (below) | fewer surprise bills |

## How the lanes run

| Lane | Where | When |
|---|---|---|
| L0 fast | spot VM (4–8 vCPU) | every PR push |
| L1 PR | spot VM (8–16 vCPU) | every PR push, in parallel with L0 |
| L2 main | spot VM, retried once on preemption | every merge |
| L3 nightly | the nightly box: native integration with a real Docker daemon (this closes the two Docker-only smplcache failures the cloud container cannot run), Redis Cluster, full core Lean | nightly |
| L4 perf | one fixed machine type, on-demand so it is never preempted mid-run; numbers stored as evidence | weekly, or on request |
| L5 research | rented GPU or big CPU VM | only on the author's go, with a stated budget |

## Budgets do not cap spending

A GCP billing budget only sends alerts; it does not stop anything. To enforce a limit:

1. Send the budget's notifications to a Pub/Sub topic.
2. Have a small function stop the runner VMs and scale the instance group to zero (or detach billing, which stops everything) when the threshold is crossed.
3. Test it once with a low threshold before relying on it.

GCP spend-cap budgets exist for some services; where one fits, configure and verify it separately. Either way, billing data lags by hours, so a cap is a backstop, not a guarantee.

## Runner security

Self-hosted runners can be taken over by code in a pull request. So: one job per VM, then destroy it; no long-lived secrets on the VM (workload identity with narrow scopes); trusted branches only, never fork PRs; no access to the production project.

## Consolidation

The author dislikes services spread across vendors. GCP can absorb most of them over time: the web app on Cloud Run instead of Vercel, Identity Platform instead of Clerk, Cloud SQL for the read tables. Each move is a product decision with its own migration, not part of the CI work; none is needed for this tier.

## Rough cost

Spot VMs for a few hours of CI a day, a nightly box for an hour or two, a weekly Windows run, and a small bucket: roughly $50–300 a month depending on how busy the month is. The GPU line is zero unless a run is approved.

## Steps to stand it up

1. Create the GCP project, billing budget, alerts and the enforcement function; test the function.
2. Bake the runner image with Packer from a script in the repository.
3. Register ephemeral self-hosted runners with labels `gce-small`, `gce-large`, `gce-windows`, limited to trusted branches.
4. Point `pr-fast.yml` jobs at `gce-small`; add a nightly workflow on `gce-large`.
5. Move sccache and Lean caches to the bucket.
6. Mark receipts with host class `gce-spot`.

## What this keeps from tier 2

The lanes, ephemeral clean machines, the GCS cache and the receipts. It gives up per-merge Windows parity, two-person review (there is one person) and the deploy pipeline with staging.
