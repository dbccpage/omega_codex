# CircleCI scheduling failure diagnosis

Checked on 29 November 2026 against PR #709 at
`a2309be3edf20710d60f21e46dd704d3de040f12` and its main base
`c216f621531ccee9e616b44c738758c76a24adf9`.

CircleCI rejected all six jobs during scheduling with the error type
`free-plan-no-credits-available`. The jobs ended with a failed outcome while
their synthetic error step was canceled. Both workflows report a duration
of zero seconds. The credit allocation for the CircleCI account must allow
jobs to start before hosted compiler, test and governance results can be
collected. CircleCI documents how exhausted credits affect builds in its
[credits guide](https://circleci.com/docs/guides/plans-pricing/credits/).

| Edition | Job | CircleCI job ID |
| --- | --- | --- |
| PR #709 | governance-audit | `8ef1991b-4926-4b37-8234-2eb5a92a0033` |
| PR #709 | lean | `89dfdf29-02e4-47cc-8b15-084eb1485def` |
| PR #709 | rust | `46ee0d28-3edf-4c0b-9634-a8b7b05e023a` |
| Main base | governance-audit | `250f3449-7012-4a5b-a45e-e9a3b71fbe5e` |
| Main base | lean | `1384e5b7-2684-49f0-8529-7f405ec91ccf` |
| Main base | rust | `b73e1c50-62a0-47fb-a429-47860e764188` |

The authenticated v3 jobs endpoint exposes this cause in
`data.attributes.errors`. The CLI's normalized `job get --json` output omits
that field. Its `run get --failure-report` prints an empty result because
the only step has a canceled outcome and empty output. Query the raw job
response to recover the scheduling error.

```powershell
circleci api jobs/8ef1991b-4926-4b37-8234-2eb5a92a0033 --jq '.data.attributes.errors'
circleci api jobs/250f3449-7012-4a5b-a45e-e9a3b71fbe5e --jq '.data.attributes.errors'
```

The PR run is `c8679ad7-b43e-4986-8666-106510b6d4a2`. The main-base run is
`52847bc6-2f4f-4c81-8ed3-72b723f7533c`. A fresh scheduled run can establish
hosted test results once the account's credit allocation is available.
