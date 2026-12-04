# nonogram-solver-01-run-20261202

![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)
![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/nganunganu275/nonogram-solver-01-run-20261202/rank.svg)
![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/nganunganu275/nonogram-solver-01-run-20261202/reward.svg)

Entry for the [make.fun](https://make.fun) nonogram solver competition.

## Approach

A complete line solver (forward/backward dynamic programming over each
line's block automaton) drives constraint propagation to a fixpoint across
all rows and columns. When propagation stalls, depth-first search branches
on the first unknown cell of the most constrained line, with value ordering
by the line's remaining fill density. Work is bounded by deterministic node
budgets, never by the clock, so repeated runs produce identical output.
