import Arithmetica.ZipfLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Complex.BigOperators

/-! Characteristic function of self-information. It sees a multiset of
    probabilities and is blind to any relabeling of the alphabet. -/
namespace Arithmetica.Oscillation
open Real Finset Pinsker
noncomputable section
def cis (x : ℝ) := Complex.exp (x * Complex.I)
def score (t x : ℝ) := (x:ℂ) * cis (-t * log x)
def wave {A : Type} [Fintype A] (t : ℝ) (p : A → ℝ) := ∑ i, score t (p i)

theorem turn (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem unit (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem re (x : ℝ) : (cis x).re = cos x := by simp [cis,Complex.exp_re]
theorem im (x : ℝ) : (cis x).im = sin x := by simp [cis,Complex.exp_im]

theorem chord (x y : ℝ) : ‖cis x - cis y‖ ≤ |x-y| := by
  have s (u : ℝ) : cis u - cis (-u) = 2*(sin u:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [re,im,-Complex.ofReal_sin]
    ring
  have e : cis x - cis y = cis ((x+y)/2) * (2*(sin ((x-y)/2):ℂ)*Complex.I) := by
    rw [←s,mul_sub,←turn,←turn]
    congr 2 <;> ring
  rw [e,norm_mul,unit,one_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_two,
    Complex.norm_real,Real.norm_eq_abs,mul_one]
  have z := abs_sin_le_abs (x:=(x-y)/2)
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 from two_pos)] at z
  linarith only [z]

theorem radius {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : ‖score t x‖ = x := by
  simp [score,unit,Complex.norm_real,abs_of_nonneg hx]

theorem multiplicative {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    score t (x*y) = score t x * score t y := by
  simp only [score,log_mul hx.ne' hy.ne',mul_add,turn,Complex.ofReal_mul]
  ring

theorem stable_left {x y : ℝ} (hy : 0 < y) (h : y ≤ x) {t : ℝ} (ht : 0 ≤ t) :
    ‖score t x - score t y‖ ≤ (1+t)*|x-y| := by
  have hx := hy.trans_le h
  have l := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne',le_sub_iff_add_le,le_div_iff₀ hy] at l
  have e : score t x - score t y =
      ((x-y:ℝ):ℂ) * cis (-t*log x) + y * (cis (-t*log x) - cis (-t*log y)) := by
    simp only [score,Complex.ofReal_sub]
    ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,unit,mul_one,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hy]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (chord _ _) hy.le)).trans ?_
  rw [←mul_sub,abs_mul,abs_neg,abs_of_nonneg ht,
    abs_of_nonneg (sub_nonneg.mpr (log_le_log hy h)),abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [mul_le_mul_of_nonneg_left l ht]

theorem stable {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {t : ℝ} (ht : 0 ≤ t) :
    ‖score t x - score t y‖ ≤ (1+t)*|x-y| := by
  rcases le_total y x with h|h
  · exact stable_left hy h ht
  rw [norm_sub_rev,abs_sub_comm]
  exact stable_left hx h ht

variable {A B : Type} [Fintype A] [Fintype B] {p q : A → ℝ}
theorem bound (hp : Law p) (t : ℝ) : ‖wave t p‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [radius (hp.pos _).le,hp.total,le_refl]

theorem compare (hp : Law p) (hq : Law q) {t : ℝ} (ht : 0 ≤ t) :
    ‖wave t q‖ - ‖wave t p‖ ≤ (1+t)*Pinsker.dist p q := by
  refine (norm_sub_norm_le _ _).trans ?_
  rw [norm_sub_rev,wave,wave,←sum_sub_distrib,Pinsker.dist,mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => stable (hp.pos i) (hq.pos i) ht)

theorem compare_kl (hp : Law p) (hq : Law q) {t : ℝ} (ht : 0 ≤ t) :
    ‖wave t q‖ ≤ ‖wave t p‖ + (1+t)*√(2 * D p q) := by
  have u : Pinsker.dist p q ≤ √(2 * D p q) := le_sqrt_of_sq_le (pinsker hp hq)
  linarith only [compare hp hq ht,mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1+t)]

theorem invariant (r : B ≃ A) (t : ℝ) : wave t (fun i => p (r i)) = wave t p :=
  r.sum_comp (fun i => score t (p i))

theorem two (hp : Law p) {b : B → ℝ} (hb : Law b) (t : ℝ) :
    wave t (fun i : A × B => p i.1 * b i.2) = wave t p * wave t b := by
  rw [wave,Fintype.sum_prod_type]
  simp only [wave,multiplicative (hp.pos _) (hb.pos _),←mul_sum,←sum_mul]

end
end Arithmetica.Oscillation

#print axioms Arithmetica.Oscillation.turn
#print axioms Arithmetica.Oscillation.unit
#print axioms Arithmetica.Oscillation.re
#print axioms Arithmetica.Oscillation.im
#print axioms Arithmetica.Oscillation.chord
#print axioms Arithmetica.Oscillation.radius
#print axioms Arithmetica.Oscillation.multiplicative
#print axioms Arithmetica.Oscillation.stable_left
#print axioms Arithmetica.Oscillation.stable
#print axioms Arithmetica.Oscillation.bound
#print axioms Arithmetica.Oscillation.compare
#print axioms Arithmetica.Oscillation.compare_kl
#print axioms Arithmetica.Oscillation.invariant
#print axioms Arithmetica.Oscillation.two
