from contextlib import redirect_stderr, redirect_stdout
from decimal import Decimal, localcontext
from fractions import Fraction as F
from io import StringIO
from itertools import permutations
import unittest

from square import MAX_SIZE, exhaustive_two, fit, key_two, main, zipf_grid


class SquareTests(unittest.TestCase):
    def test_four_ranks(self):
        result = fit([[1, 2], [3, 4]])
        self.assertEqual(result.joint, ((F(12, 25), F(6, 25)), (F(4, 25), F(3, 25))))
        self.assertEqual(result.rows, (F(18, 25), F(7, 25)))
        self.assertEqual(result.columns, (F(16, 25), F(9, 25)))
        expected = F(25, 24)**12 * F(25, 27)**6 * F(25, 28)**4 * F(25, 21)**3
        self.assertEqual(key_two(result), expected)
        with localcontext() as ctx:
            ctx.prec = 70
            exact_key = Decimal(expected.numerator) / Decimal(expected.denominator)
            self.assertLess(abs(result.nats - exact_key.ln() / 25), Decimal("1e-48"))

    def test_all_placements(self):
        results = exhaustive_two()
        self.assertEqual(len(results), 24)
        self.assertEqual(
            {a + b for a, b in (item.grid for item in results)},
            set(permutations(range(1, 5))),
        )
        keys = list(map(key_two, results))
        self.assertEqual(keys, sorted(keys))
        self.assertGreater(keys[0], 1)
        self.assertEqual(len(set(keys)), 3)
        self.assertEqual(keys.count(keys[0]), 8)
        self.assertEqual(results[0].grid, ((1, 2), (3, 4)))
        for result in results:
            opposite = {result.grid[0][0], result.grid[1][1]}
            self.assertEqual(
                key_two(result) == keys[0], opposite in ({1, 4}, {2, 3})
            )

    def test_construction(self):
        grid = zipf_grid(4)
        self.assertEqual(
            grid, ((1, 5, 6, 7), (2, 8, 9, 10), (3, 11, 12, 13), (4, 14, 15, 16))
        )
        result = fit(grid)
        self.assertEqual(sum(result.columns), 1)
        self.assertEqual(sum(result.rows), 1)
        for ranks, probabilities in zip(grid, result.joint):
            for r, p in zip(ranks, probabilities):
                self.assertEqual(r * p, result.joint[0][0])
        self.assertEqual(round(result.nats, 5), Decimal("0.00424"))
        with self.assertRaises(ValueError):
            key_two(result)

    def test_decimal_context(self):
        expected = fit(zipf_grid(3)).nats
        with localcontext() as ctx:
            ctx.prec = 4
            self.assertEqual(fit(zipf_grid(3)).nats, expected)
            self.assertEqual(ctx.prec, 4)

    def test_invalid_grid(self):
        for grid in (
            None, [], [[1]], [1, 2], [[1], [2, 3, 4]],
            [[1, 1], [2, 3]], [[0, 1], [2, 3]], [[1, 2], [3, 5]],
            [[True, 2], [3, 4]], [[1.0, 2], [3, 4]], [["1", 2], [3, 4]],
            [[[], 2], [3, 4]],
        ):
            with self.subTest(grid=grid), self.assertRaises(ValueError):
                fit(grid)
        for side in (0, 1, 2.0, True, MAX_SIZE + 1):
            with self.subTest(side=side), self.assertRaises(ValueError):
                zipf_grid(side)

    def test_commands(self):
        for args, expected in (
            ([], "24 placements, 8 exact minimizers"),
            (["--size", "3"], "grid [[1, 4, 5], [2, 6, 7], [3, 8, 9]]"),
            (["--grid", "[[1,4],[2,3]]"], "grid [[1, 4], [2, 3]]"),
        ):
            with self.subTest(args=args), redirect_stdout(StringIO()) as output:
                main(args)
                self.assertIn(expected, output.getvalue())
        for args in (
            ["--size", "1"], ["--grid", "["], ["--grid", "[[1,2],[2,3]]"],
            ["--grid", "[" * 20000 + "1" + "]" * 20000],
            ["--size", "2", "--grid", "[[1,2],[3,4]]"],
        ):
            with self.subTest(args=args), redirect_stderr(StringIO()):
                with self.assertRaises(SystemExit) as caught:
                    main(args)
                self.assertEqual(caught.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
