# math-spikes

Four small, standalone experiments that test whether the deletion math from "When Is Counterfactual Deletion
Tractable?" is useful outside the D+T repository. Each spike asks a question a real product asks, answers it three
ways (the usual industry method, the method from the math, and brute force as the referee), and reports how often
each method is right and what it costs.

| Spike | Product question | Usual method | Method from the math |
|---|---|---|---|
| `s1-merge` | Two replicas applied the same batch in different orders. Is that safe even if some steps are later undone? | read/write footprints, or "the steps commute everywhere" | BUBBLE with reachability (Theorem Bubble) |
| `s2-backout` | A committed transaction turns out to be bad. Which later transactions actually change if we remove it? | read/write dependency cascade (the Oracle Flashback backout style) | replay, and for several suspects at once, reachable-set search over deletion subsets |
| `s3-sheet` | In a shared spreadsheet, undo one person's edit without wiping everyone else's work | linear undo, or apply the inverse edit | delete the edit from history and replay; name the later edits that depend on it |
| `s4-blame` | Which events in a log caused this outcome, counting causes that only matter together with others? | but-for (remove one event, see if the outcome changes) | actual cause by deletion: cylinder regression for unary steps, span for affine, exact search otherwise |

## Rules these spikes follow

- **Preregistered.** Each `sN-*/PREREG.md` fixes the generator, sizes, seeds, metrics, the win and kill thresholds and
  the plants. It was committed before any spike code existed. The commit that adds it is the preregistration. Any
  later change is an addendum with its own commit and reason.
- **A referee in every spike.** Brute force over all deletion subsets decides the truth on every instance small
  enough. A method that is claimed exact must agree with it on every instance.
- **Plants.** Every spike has a `--self-test` that plants named defects into a method or the referee and requires
  each plant to turn its metric red. A check that cannot go red counts for nothing.
- **Blindness controls.** A result is reported only if the referee says both yes and no on a real share of
  instances, so a method cannot win by answering the same thing every time.
- **Scope.** Everything here is `tested-not-proven`: random, generated workloads that I designed. A win says "there
  exist workloads of this shape where the math helps", not "real products see this".
- Python 3 standard library only. Every run prints the commit it ran on and refuses to run on a dirty tree.
