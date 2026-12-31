"""Fit independent row and column predictions to a finite Zipf law."""

import argparse
import json
from dataclasses import dataclass
from decimal import Context, Decimal, localcontext
from fractions import Fraction
from itertools import permutations


Grid = tuple[tuple[int, ...], ...]
Law = tuple[Fraction, ...]
MAX_SIZE = 32


@dataclass(frozen=True)
class Fit:
    grid: Grid
    joint: tuple[Law, ...]
    rows: Law
    columns: Law
    nats: Decimal


def _check_size(m):
    if type(m) is not int or not 2 <= m <= MAX_SIZE:
        raise ValueError(f"side length must be an integer from 2 to {MAX_SIZE}")


def zipf_grid(m: int) -> Grid:
    """Put the top m ranks in the first column, then fill each row in turn."""
    _check_size(m)
    rest = iter(range(m + 1, m * m + 1))
    return tuple(
        (i, *(next(rest) for _ in range(m - 1))) for i in range(1, m + 1)
    )


def _check_grid(grid) -> Grid:
    if not isinstance(grid, (list, tuple)):
        raise ValueError("expected a list or tuple of rows")
    m = len(grid)
    _check_size(m)
    if any(not isinstance(row, (list, tuple)) or len(row) != m for row in grid):
        raise ValueError(f"expected {m} rows of {m} ranks each")
    ranks = [r for row in grid for r in row]
    if any(type(r) is not int for r in ranks) or set(ranks) != set(range(1, m*m + 1)):
        raise ValueError(f"use each integer rank from 1 to {m*m} exactly once")
    return tuple(tuple(row) for row in grid)


def _ratios(joint, rows, columns):
    for row, a in zip(joint, rows, strict=True):
        for p, b in zip(row, columns, strict=True):
            yield p, p / (a * b)


def _decimal(x: Fraction) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def fit(grid) -> Fit:
    """Fit a square permutation of ranks 1 through m², or raise ValueError."""
    grid = _check_grid(grid)
    harmonic = sum(Fraction(1, r) for r in range(1, len(grid)**2 + 1))
    joint = tuple(tuple(Fraction(1, r) / harmonic for r in row) for row in grid)
    rows = tuple(map(sum, joint))
    columns = tuple(map(sum, zip(*joint)))
    with localcontext(Context(prec=50)):
        nats = sum(
            _decimal(p) * _decimal(ratio).ln()
            for p, ratio in _ratios(joint, rows, columns)
        )
    return Fit(grid, joint, rows, columns, nats)


def key_two(result: Fit) -> Fraction:
    """Return exp(25 D) exactly for a 2 by 2 fit, without taking logs."""
    if len(result.grid) != 2:
        raise ValueError("the exact comparison requires a 2 by 2 fit")
    product = Fraction(1)
    for p, ratio in _ratios(result.joint, result.rows, result.columns):
        # The four probabilities have numerators 12, 6, 4, 3 over 25.
        product *= ratio ** int(25 * p)
    return product


def exhaustive_two() -> list[Fit]:
    """Return all 24 fits in exact loss order, breaking ties by grid."""
    results = [fit((p[:2], p[2:])) for p in permutations(range(1, 5))]
    return sorted(results, key=key_two)


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Fit a Zipf square. Default to comparing all 2 by 2 placements."
    )
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--size", type=int, help="use the first-column placement")
    group.add_argument("--grid", help="use a JSON array of rows of integer ranks")
    args = parser.parse_args(argv)
    try:
        if args.grid is not None:
            result = fit(json.loads(args.grid))
        elif args.size is not None:
            result = fit(zipf_grid(args.size))
        else:
            results = exhaustive_two()
            result = results[0]
            best = key_two(result)
            count = sum(key_two(item) == best for item in results)
            print(f"{len(results)} placements, {count} exact minimizers")
    except RecursionError:
        parser.error("the grid JSON is nested too deeply")
    except ValueError as exc:
        parser.error(str(exc))

    print("grid", json.dumps(result.grid))
    print("rows", *result.rows)
    print("columns", *result.columns)
    print(f"fitted loss in nats (approx) {result.nats:.12g}")


if __name__ == "__main__":
    main()
