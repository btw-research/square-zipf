# Check the square dictionary bound

Open [BestSquare.lean](Arithmetica/BestSquare.lean) at `interval`.
The two inequalities refer to the **same infimum** `best m`.
Its feasible set `costs m` lets you choose both the placement and the
two probability vectors.

* In [Pinsker](Arithmetica/Pinsker.lean), `Law` requires strict
  positivity and total mass one. `D p q` uses `p` as the weight and
  takes the natural log of `p/q`.
* `Grid 2 m` represents a pair of indices. A bijection takes a cell
  to a zero-based rank. [ZipfLaw](Arithmetica/ZipfLaw.lean) adds one
  before taking the reciprocal and normalizes over all $m^2$ entries.
  [ProductCode.joint](Arithmetica/ProductCode.lean) multiplies the
  probabilities of the two coordinates.
* For any such model, [SquareRate](Arithmetica/SquareRate.lean)
  gives a lower bound. To check the constants, put $t=1/84$ into
  $t/12-(7/2)t^2$ in `rate`. This gives $1/2016$. The resulting
  bound in `sharp_order` divides this by $H_{m^2}$. For $m\ge2$,
  $H_{m^2}\le 1+2\ln m\le(7/2)\ln m$, giving the denominator
  $7056\ln m$.
* For the upper bound put `n = m - 1` in
  [ZipfGrid](Arithmetica/ZipfGrid.lean). Read `place`, `column` and
  `small_cost`. In `BestSquare.feasible` the pair of axes becomes a
  function on `Fin 2`. This gives one element of the feasible set.
  The proof needs no assumption that an infimum is attained.

The Python program uses **one-based** ranks. It refits both marginals
after choosing the placement. The identity that justifies refitting and
the finite search over four words in the [main README](../README.md)
are separate from the bound proved here.

## Rebuild and replay

Install Git and Elan. From this directory run the following commands. The first build needs network access and several gigabytes for Lean 4.19.0 and the pinned Mathlib dependencies. Omit the cache command to build Mathlib from source.

```sh
lake exe cache get
lake build
lake env lean -j1 --run Replay.lean roots.txt
```

[Replay.lean](Replay.lean) inspects the [113 listed theorems](roots.txt) and their transitive axioms. It allows `propext`, `Classical.choice` and `Quot.sound`. It replays the local declarations they use against the listed Mathlib imports, then compares the types and values with the originals. Look for a final `replayed` line giving 113 theorems and 226 declarations.
