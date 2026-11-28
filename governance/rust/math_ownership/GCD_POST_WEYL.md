# GCD integration after the verified physics batch

PR #631 merged at `c715ec519a6a13eff01e028f329143cd172c6326` after both
reviewed and final publication heads passed all four checks. Its final Rust job
`e9137e13-5633-4db6-a930-56ca77f6456c` repeated the one provider, four Weyl-unit
and four CLI test passes. The signed-GCD batch separately passed three provider
unit tests and all 114 consumer tests at `a62853222`.

Join both verified source parents and retain both CI test groups. The rational
source gains only the existing 14-line unsigned boundary test relative to the
signed-GCD parent. A complete syntax-tree comparison confirms that the merged
function bodies are exactly the union of the two parents: no provider or test
body changes. Other Rust sources are unchanged from the corresponding parent.

Preserve the 27 signed-GCD and two physics findings as resolved. Re-review the
combined rational file, refresh its three catalog source bindings, and regenerate
discovery and ownership. Classifications and every other finding remain intact.
The [integration receipt](gcd_post_weyl_integration.json) is the frozen
pre-CI publication snapshot. Earlier batch receipts stay frozen at their
original tested source/artifact snapshots.

Parent executions and unchanged function bodies preserve their recorded scopes;
they do not establish a complete combined-head execution. Hosted CI must pass
all retained groups at the final integration head before merge. No local native
build resumes, no historical engineering score is promoted, and no unit-only
coverage measurement or theorem result is inferred.

The [completed verification](gcd_post_weyl_verification.json) records actual
execution at reviewed head `8f3cfe594`: all four checks passed. The retained
groups passed 1 WDP binding test, 3 signed-provider tests, all 114 consumer
tests, 1 unsigned-provider test, 4 Weyl tests and 4 CLI tests, with no selected
failures or ignored tests. PR #627 merged at `eda9fbe6d`; ancestry and the
scoped merge tree were independently verified. The original pre-CI snapshot
remains unchanged.
