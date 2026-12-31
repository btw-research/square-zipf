# Comparing a caller's dictionaries

The caller wants two small independent predictors and needs to know what that choice costs. A search can look successful simply because it changed the word frequencies or gave one predictor access to the other's answer. Hold the source law and the independence constraint fixed to compare placements fairly.

## Select the calculation

- Use [`fit`](src/square.py) for **one** layout and [`examples/compare.py`](examples/compare.py) for two. Read [Applications](APPLICATIONS.md) before treating log loss as a performance measure.
- For four words, [`exhaustive_two` and `key_two`](src/square.py) rank every layout with rational arithmetic. Use `key_two` only on a four-word result returned by this library.
- For the best possible rate across sizes, use the [formal statement](formal/Arithmetica/BestSquare.lean). The proof concerns a mathematical infimum. It does not verify Python or select the best grid for a given size.

## Import from another project

Python 3.11 or newer, standard library only. Use the source checkout. There is no package to install. Start in this repository on a Unix-like system with a POSIX shell. Set `caller` to your own directory to use it there.

```sh
repo=$PWD
caller=/tmp
(
  cd "$caller" || exit 1
  PYTHONPATH="$repo/src" python3 -BS - <<'PY'
from fractions import Fraction
from square import fit

grid = [[1, 2], [4, 3]]
result = fit(grid)
assert result.rows == (Fraction(18, 25), Fraction(7, 25))
assert result.columns == (Fraction(3, 5), Fraction(2, 5))
print(result.joint[0][0], result.rows[0] * result.columns[0])
print(f"{result.nats:.8f}")
PY
)
```

Expect `12/25 54/125` and `0.02350720`. Frequencies in row order are 12, 6, 3 and 4 out of 25. Column sums are 15 and 10. Multiplying the first row and column shares gives the prediction 54/125 for rank 1. Transpose the grid. The marginals swap, and the exact two-by-two key stays fixed.

Pass a list or tuple of equally long rows, each a list or tuple. Use every integer rank from 1 through $m^2$ exactly once, with side length $2 \le m \le 32$. Missing ranks, repeats, floats, booleans and nonsquares are errors. Catch `ValueError` and ask for a valid ranking. Never fill an empty cell or silently change the exponent.

The result holds a tuple of rank tuples, exact joint probabilities, row and column sums and approximate extra nats per word. Treat decimal near-ties as unresolved. `zipf_grid(m)` puts ranks 1 through $m$ in the first column and fills other cells in row order. The [loss derivation](README.md#what-the-fit-minimizes) explains why to refit both marginals.

## Reproduce the checks

From the root, run

```sh
python3 -BS src/square.py
PYTHONPATH=src python3 -BS examples/compare.py
PYTHONPATH=src python3 -BS -m unittest discover -s tests -v
```

Expect 24 placements, 8 winners, then 0.00424050 and 0.01940690 nats per word. All six [tests](tests/test_square.py) should pass. These commands make no downloads or result files. Test any parser change with duplicate ranks. For example, `python3 -BS src/square.py --grid '[[1,2],[3,3]]'` must exit 2. For changes to scoring, recheck the marginal sums and the exact winner criterion independently of logs. The 25 units split as 18 and 7 along one axis, 16 and 9 along the other.

For proof changes, follow [the Lean build and replay](formal/README.md) from `formal/`. Allow several gigabytes for the compiler and dependencies. Lake writes its builds under `.lake/`. Keep the listed roots and dependency pins under review when changing statements. The upper-bound model uses explicit probabilities, while the Python example refits them.

Before redistributing, check [LICENSE](LICENSE), [NOTICE](NOTICE) and [citation details](CITATION.cff). Record the revision used. Keep commercial requests public and free of confidential information.
