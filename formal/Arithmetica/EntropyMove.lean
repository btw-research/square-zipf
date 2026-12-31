import Arithmetica.ZipfLaw

/-! For a vector d perpendicular to the fitted log scores, the directed
    loss is at least the increase in entropy on subtracting d. A row or
    column that receives more mass incurs less cost at smaller weights. -/
namespace Arithmetica.EntropyMove
open Finset Real Pinsker
noncomputable section

def h (x : ℝ) := x * log x
def gain (x d : ℝ) := h x - h (x-d) - d

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x + x*log y ≤ h x + y := by
  have e := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at e
  unfold h
  linarith only [e]

theorem one {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : d < x) :
    gain x d - d*log y ≤ x*log (x/y) - x + y := by
  have z := tangent (sub_pos.mpr hd) hy
  rw [log_div hx.ne' hy.ne',gain,h]
  linarith only [z]

theorem lower {x d : ℝ} (hx : 0 < x) (hd : d < x) :
    d*log x - d^2/x ≤ gain x d := by
  have hp := sub_pos.mpr hd
  have z := log_le_sub_one_of_pos (div_pos hp hx)
  rw [log_div hp.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at z
  have l := mul_le_mul_of_nonneg_right z hp.le
  rw [gain,h,h]
  rw [sub_le_iff_le_add,←sub_le_iff_le_add',le_div_iff₀ hx]
  linarith only [l]

theorem derivative {x b : ℝ} (hx : b < x) :
    HasDerivAt (fun t => h (t-b)) (log (x-b) + 1) x := by
  have w := (sub_pos.mpr hx).ne'
  have d := (hasDerivAt_id' x).sub_const b
  convert d.mul ((hasDerivAt_log w).comp x d) using 1
  simp [mul_inv_cancel₀ w]

theorem order {x y b c : ℝ} (hc : c < x) (hbc : b ≤ c) (hxy : x ≤ y) :
    gain x c - gain x b ≤ gain y c - gain y b := by
  let f (s : ℝ) := h (s-b) - h (s-c)
  have e (t : ℝ) (ht : c < t) :
      HasDerivAt f (log (t-b) + 1 - (log (t-c) + 1)) t :=
    (derivative (hbc.trans_lt ht)).sub (derivative ht)
  have d : DifferentiableOn ℝ f (Set.Ioi c) :=
    fun t u => (e t u).differentiableAt.differentiableWithinAt
  have m : MonotoneOn f (Set.Ioi c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _) d.continuousOn (d.mono interior_subset)
    intro t ht
    have u : c < t := interior_subset ht
    rw [(e t u).deriv]
    exact sub_nonneg.mpr (add_le_add_right (log_le_log (sub_pos.mpr u)
      (sub_le_sub_left hbc t)) 1)
  have v := m (show x ∈ Set.Ioi c from hc)
    (show y ∈ Set.Ioi c from hc.trans_le hxy) hxy
  unfold f at v
  unfold gain
  linarith only [v]

theorem against {A : Type} [Fintype A] {x y d : A → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hd : ∀ i, d i < x i)
    (ht : ∑ i, x i = ∑ i, y i) (hs : ∑ i, d i * log (y i) = 0) :
    ∑ i, gain (x i) (d i) ≤ ∑ i, x i * log (x i / y i) := by
  have e := sum_le_sum (s:=univ) (fun i _ => one (hx i) (hy i) (hd i))
  rw [sum_sub_distrib,hs,sub_zero,sum_add_distrib,sum_sub_distrib,ht,
    sub_add_cancel] at e
  exact e

end
end Arithmetica.EntropyMove

#print axioms Arithmetica.EntropyMove.tangent
#print axioms Arithmetica.EntropyMove.one
#print axioms Arithmetica.EntropyMove.lower
#print axioms Arithmetica.EntropyMove.derivative
#print axioms Arithmetica.EntropyMove.order
#print axioms Arithmetica.EntropyMove.against
