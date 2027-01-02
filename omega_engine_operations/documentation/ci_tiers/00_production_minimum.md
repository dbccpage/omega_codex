# Production Minimum: one trusted path from commit to anomalon.com

AuthorityEffect: None. Design note. Nothing here has passed yet; the release criteria below are what production must prove, not a claim that it does. Dates are proposed milestones, not predictions.

## Why this comes first

CI here serves three different purposes, and the four budget tiers mixed them:

| Kind | Proves | Blocks a release? |
|---|---|---|
| **Production CI** | a source commit builds a working anomalon.com with one customer workflow | yes |
| **Research CI** | Lean, Rust and Python verification, adversarial campaigns, evidence regeneration | no |
| **Infrastructure CI** | how the other two could run on bigger hardware ([tiers 1–4](README.md)) | no |

Until the first release, production CI has priority. Research lanes keep running but must not use the resources or attention production needs. Infrastructure grows only when a measured constraint (queue time, timeouts, minutes spent) requires it, not when income or revenue reaches some level.

## What is true today (main, 2026-11-11)

| Item | State |
|---|---|
| Vercel production | deployment READY, `anomalon.com` verified (per the 2026-11-11 review) |
| GitHub Actions | the 35 most recent runs reported failure, with failed jobs showing no executed steps; cause not established (billing, permissions, runner availability or configuration) |
| `main` ruleset | requires pull requests; requires **no** status checks, so CI does not gate merges |
| Web tests in GitHub | **none**: no workflow runs `npm test`, lint or tsc for `anomalon_web` |
| `pr-fast.yml` | installs Rust 1.97.0 and runs a release-mode language census on every PR, so it is not a lightweight router |
| Toolchains | Python 3.12 in most workflows, 3.14 in `release-verification.yml`; Rust pinned only in the pr-fast evidence step; the Node runtime is not pinned (`package-lock.json` pins packages, not Node) |
| Vercel skip rule | `vercel.json` skips a build when `git diff --quiet HEAD^ HEAD -- .` finds no change in `anomalon_web/`, but the app imports code outside it (`lib/local-runner.ts` and `app/api/key/route.ts` import `omega_engine/moscow/woland/infrastructure/providers/`), so a shared-code change can leave production on a stale build |

## The four production lanes

| Lane | Trigger | Checks | Runs on |
|---|---|---|---|
| P0 routing | every PR | changed files, impact selection, syntax and config checks; no toolchain installs | GitHub hosted, minimal |
| P1 product | changes to `anomalon_web/` or anything it imports | `npm ci`, `npm run lint`, `npm test`, `npx tsc --noEmit`, `python hub/validate.py public hub/content`, and a hub rebuild that must leave no diff | GitHub hosted |
| P2 engine | changes to Rust or Python the product depends on | impacted crates, selected Python contracts, evidence checks | GitHub hosted or local |
| P3 release | an explicit release candidate, by hand | Playwright E2E (`npm run test:e2e`), auth and API checks against the preview, smoke test of the deployed commit, rollback rehearsal | manual approval |

Vercel does the normal web build; GitHub does not duplicate it on every PR.

**Impact selection must fail safe.** P1 and the Vercel skip rule must trigger on the web app's real transitive imports, not only its directory. The selector needs tests showing that a change to an API contract, a web component, a shared adapter or build configuration selects P1. A file whose dependents are unknown selects the conservative check; it is never silently skipped.

**`RED_ON_BASE` is for development only.** The fast gate does not block on a failure that also fails on the base branch. That is fine for a PR; a release candidate must pass outright.

Once P1 passes reliably, make it a required status check on `main`.

## What a release must prove

1. **Anonymous visitor:** home, research, education, navigation and the recorded Workbench examples load on desktop and mobile.
2. **Authentication:** sign-in, sign-out and protected routes work; unauthenticated API requests are rejected.
3. **One complete workflow:** a signed-in user submits a prompt, gets an analysis, can read the findings and downloads the artifact.
4. **Evidence:** the app distinguishes model proposals from verified results, and receipts name their real sources and validation scope. A receipt shows custody of a run; it does not show the application behaves correctly. Both are checked.
5. **Recovery:** a bad deployment can be rolled back without exposing credentials, corrupting user data or rebuilding infrastructure.

The existing Playwright suite (`tests/e2e/`) already covers parts of 1, 2 and 4 (anonymous access, unauthorized API calls, recorded evidence, mobile, ZIP inspection). Extend it; do not add a second E2E framework.

## Proposed sequence to November 30

| Dates | Deliverable |
|---|---|
| Nov 11–14 | find why Actions jobs fail; split P0 routing from the expensive checks; add the P1 web job; fix the Vercel skip rule |
| Nov 15–21 | one signed-in workflow end to end (criterion 3) |
| Nov 22–26 | auth and security checks, Playwright E2E, backend failure handling, production smoke test |
| Nov 27–28 | fix the release commit; rehearse deploy and rollback; check receipts |
| Nov 29–30 | freeze; release blockers only |

## Spending

None. GitHub's included minutes, the existing Vercel project and the cloud container are enough for a first release. Self-hosted runners cost nothing in GitHub minutes but cost machines and, above all, attention: runners, images, caches and autoscalers are another project. The Vercel deployment stays as it is unless it blocks a required workflow.
