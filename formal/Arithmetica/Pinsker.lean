import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A finite Pinsker inequality. A rational minorant with matching curvature
    at one keeps the sharp constant after Cauchy-Schwarz. -/
namespace Arithmetica.Pinsker
open Finset Real Set
noncomputable section
def gap (x : ℝ) := x*log x - 5/2*x + 7 - (27/2)/(x+2)
def slope (x : ℝ) := log x - 3/2 + (27/2)/(x+2)^2

theorem derivative {x : ℝ} (hx : 0 < x) : HasDerivAt gap (slope x) x := by
  have u := hasDerivAt_id' x
  have w := (hasDerivAt_const x (27/2 : ℝ)).div (u.add_const 2)
    (show x + 2 ≠ 0 by positivity)
  convert (((u.mul (hasDerivAt_log hx.ne')).sub (u.const_mul (5/2))).add_const 7).sub w using 1
  simp [slope,mul_inv_cancel₀ hx.ne']
  ring

theorem curvature {x : ℝ} (hx : 0 < x) :
    HasDerivAt slope ((x-1)^2*(x+8)/(x*(x+2)^3)) x := by
  have w := (hasDerivAt_const x (27/2 : ℝ)).div (((hasDerivAt_id' x).add_const 2).pow 2)
    (show (x+2)^2 ≠ 0 by positivity)
  convert ((hasDerivAt_log hx.ne').sub_const (3/2)).add w using 1
  norm_num
  field_simp
  ring

theorem slopes : MonotoneOn slope (Set.Ioi 0) := by
  have d : DifferentiableOn ℝ slope (Set.Ioi 0) :=
    fun _ hx => (curvature hx).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) d.continuousOn
    (d.mono interior_subset) ?_
  intro x hx
  have e : 0 < x := interior_subset hx
  rw [(curvature e).deriv]
  positivity

theorem minorant {x : ℝ} (hx : 0 < x) : 0 ≤ gap x := by
  have w : slope 1 = 0 := by norm_num [slope]
  have z : gap 1 = 0 := by norm_num [gap]
  have h : (1:ℝ) ∈ Set.Ioi 0 := show (0:ℝ)<1 from zero_lt_one
  rcases lt_trichotomy x 1 with lt | eq | gt
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope gap slope lt
      (fun _ hy => (derivative (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun _ hy => derivative (hx.trans hy.1))
    have r := slopes (show c ∈ Set.Ioi 0 from hx.trans hc.1) h hc.2.le
    rw [he,w,z] at r
    rw [div_le_iff₀ (sub_pos.mpr lt),zero_mul] at r
    linarith only [r]
  · exact eq.symm ▸ z.ge
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope gap slope gt
      (fun _ hy => (derivative (zero_lt_one.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun _ hy => derivative (zero_lt_one.trans hy.1))
    have r := slopes h (show c ∈ Set.Ioi 0 from zero_lt_one.trans hc.1) hc.1.le
    rw [he,w,z,sub_zero] at r
    rw [le_div_iff₀ (sub_pos.mpr gt),zero_mul] at r
    exact r

theorem scalar {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x-y|^2 / (x+2*y) ≤ 2/3 * (x*log (x/y) - x + y) := by
  have e : 2/3 * (x*log (x/y) - x + y) - |x-y|^2 / (x+2*y) =
      2/3 * y * gap (x/y) := by
    rw [sq_abs,gap]
    field_simp
    ring
  rw [←sub_nonneg,e]
  exact mul_nonneg (by positivity) (minorant (div_pos hx hy))

variable {I : Type} [Fintype I]
structure Law (p : I → ℝ) : Prop where
  pos : ∀ i, 0 < p i
  total : ∑ i, p i = 1

def D (p q : I → ℝ) := ∑ i, p i * log (p i/q i)
def dist (p q : I → ℝ) := ∑ i, |p i - q i|

theorem pinsker {p q : I → ℝ} (hp : Law p) (hq : Law q) :
    dist p q ^ 2 ≤ 2 * D p q := by
  have s := sq_sum_div_le_sum_sq_div univ (fun i => |p i-q i|)
    (g:=fun i => p i + 2*q i) (fun i _ => add_pos (hp.pos i) (mul_pos two_pos (hq.pos i)))
  have h := s.trans (sum_le_sum (fun i _ => scalar (hp.pos i) (hq.pos i)))
  rw [sum_add_distrib,←mul_sum,hp.total,hq.total,←mul_sum,sum_add_distrib,
    sum_sub_distrib,hp.total,hq.total] at h
  unfold dist D
  linarith only [h]

theorem nonneg {p q : I → ℝ} (hp : Law p) (hq : Law q) : 0 ≤ D p q := by
  linarith only [pinsker hp hq,sq_nonneg (dist p q)]

theorem point {p q : I → ℝ} (hp : Law p) (hq : Law q) {a : ℝ}
    (hs : ∀ i, p i ≤ a * q i) : D p q ≤ log a := by
  have w : ∀ i, log (p i/q i) ≤ log a :=
    fun i => log_le_log (div_pos (hp.pos i) (hq.pos i)) ((div_le_iff₀ (hq.pos i)).mpr (hs i))
  exact (sum_le_sum (s:=univ)
    fun i _ => mul_le_mul_of_nonneg_left (w i) (hp.pos i).le).trans_eq
    (by rw [←sum_mul,hp.total,one_mul])

end
end Arithmetica.Pinsker

#print axioms Arithmetica.Pinsker.derivative
#print axioms Arithmetica.Pinsker.curvature
#print axioms Arithmetica.Pinsker.slopes
#print axioms Arithmetica.Pinsker.minorant
#print axioms Arithmetica.Pinsker.scalar
#print axioms Arithmetica.Pinsker.pinsker
#print axioms Arithmetica.Pinsker.nonneg
#print axioms Arithmetica.Pinsker.point
