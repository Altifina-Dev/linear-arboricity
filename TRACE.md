# Which construction supplies the final theorem?

A file can import a theorem without using its proof. The supplementary
check below follows the constants used by the kernel for the explicit
path partition statement. It tests 25 selected declarations along
the route through the marked host, the actual intermediate groups,
the two terminal transfers, the stored windows, the payments and
the strict matching. The [full audit](FullAudit.lean) separately
checks results proved in addition to that route.

This is an inspection of the proof dependencies, including types and
values. It establishes reachability. It gives no claim that each step
is logically necessary. The inspection is outside the proof and no
proof module imports it.

After building the full library, save the code block as
`Inspect.lean` outside the source manifest and run
`lake env lean Inspect.lean` from the package directory with
the appropriate path to the saved file.

```lean
import Lean
import LinearArboricity.Full

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let (_, trace) := ((CollectAxioms.collect
    `LinearArboricity.Manuscript.partition_into_linear_forests).run env).run {}
  let goals := [
    `LinearArboricity.Manuscript.main,
    `LinearArboricity.Manuscript.exterior,
    `LinearArboricity.Manuscript.list_host,
    `LinearArboricity.Manuscript.regular_construction,
    `LinearArboricity.Cube.regular,
    `LinearArboricity.Sockets.regular_stored,
    `LinearArboricity.Body.Ratio.bodies,
    `LinearArboricity.Sockets.ambient_groups,
    `LinearArboricity.Channel.refine_stage,
    `LinearArboricity.Channel.division_protected,
    `LinearArboricity.Channel.Activated.final_split_with,
    `LinearArboricity.Payment.Endgame.Supply.descend_with,
    `LinearArboricity.Fragments.Book.guard_side,
    `LinearArboricity.Terminal.Project.Saved.select_signs,
    `LinearArboricity.Fragments.Law.five,
    `LinearArboricity.Payment.run_stored,
    `LinearArboricity.Payment.Route.watch_every,
    `LinearArboricity.Payment.stored_batches,
    `LinearArboricity.Payment.protected_payments,
    `LinearArboricity.Payment.stage_payments_with_seven,
    `LinearArboricity.Payment.Moves.pick_exact,
    `LinearArboricity.Payment.Moves.Assigned.match_exits,
    `LinearArboricity.Cycles.StageRanks.filtered_stage_matching,
    `LinearArboricity.Payment.Prime.Marked.splits,
    `LinearArboricity.Dense.extension]
  for n in goals do
    unless trace.visited.contains n do
      logError m!"Missing from proof dependencies: {n}"
  logInfo m!"Checked {goals.length} named dependencies and found axioms {trace.axioms}"
```

The check on Lean 4.24.0 found all 25 declarations. Its axiom list
was `[propext, Quot.sound, Classical.choice]`.
