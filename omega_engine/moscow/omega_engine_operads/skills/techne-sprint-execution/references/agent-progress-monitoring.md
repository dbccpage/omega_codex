# Agent Progress Monitoring

`AuthorityEffect: None.` Reference for [`techne-sprint-execution`](../SKILL.md).

## Parallel Subagent Coordination

1. Partition independent stories across disjoint file sets before spawning subagents (`invoke_subagent`).
2. Keep shared interfaces and contracts fixed before parallel implementation starts.
3. Require each subagent to return exact modified paths, command exit codes, and its `evidence/` artifact path.
4. Never call `git add -A` when multiple subagents or worktrees are active; inspect `git status --short` and stage explicit paths.
5. Wait for reactive subagent completion notifications rather than polling in a loop.
