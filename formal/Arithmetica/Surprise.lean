import Arithmetica.Oscillation

/-! Tiny cells with high surprise can lie outside the phase arc. Charge them by
    the largest possible first and second moments above the log alphabet size. -/
namespace Arithmetica.Surprise
open Finset Real Pinsker Oscillation
noncomputable section
def leak (k : ℕ) := log (k:ℝ)/exp 1 + 4/(exp 1)^2
def debt (t : ℝ) (k : ℕ) := t^2 * leak k / 2
def half (t : ℝ) (k : ℕ) := t * log (k:ℝ) / 2

theorem log_size {k : ℕ} (h : 0 < k) : 0 ≤ log (k:ℝ) :=
  log_nonneg (by exact_mod_cast h)

theorem debt_nonneg {k : ℕ} (h : 0 < k) (t : ℝ) : 0 ≤ debt t k := by
  have a := log_size h
  unfold debt leak
  positivity

theorem first (x : ℝ) : x ≤ exp x / exp 1 := by
  rw [←exp_sub]
  simpa using add_one_le_exp (x-1)

theorem second {x : ℝ} (h : 0 ≤ x) : x^2 ≤ exp x * (4/(exp 1)^2) := by
  have u := pow_le_pow_left₀ (div_nonneg h (by norm_num : (0:ℝ)≤2)) (first (x/2)) 2
  rw [div_pow,div_pow, sq (exp _),←exp_add,add_halves] at u
  linarith only [u,show exp x * (4/(exp 1)^2) = 4*(exp x/(exp 1)^2) by ring]

theorem moments {p : ℝ} {k : ℕ} (hp : 0 < p) (hk : 0 < k) {x : ℝ} (h : 0 ≤ x)
    (ex : x = -log p - log k) :
    p * ((log k)*x + x^2) ≤ leak k / k := by
  have s : 0 < (k:ℝ) := by exact_mod_cast hk
  have b : p*exp x = 1/k := by
    rw [ex,exp_sub,exp_neg,exp_log hp,exp_log s,←mul_div_assoc,mul_inv_cancel₀ hp.ne']
  have r : (log k)*x + x^2 ≤ exp x * leak k := by
    unfold leak
    convert add_le_add (mul_le_mul_of_nonneg_left (first x) (log_size hk)) (second h) using 1
    ring
  refine (mul_le_mul_of_nonneg_left r hp.le).trans_eq ?_
  rw [←mul_assoc,b,div_mul_eq_mul_div,one_mul]

theorem taper {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cos a - cos (a+b) ≤ ((2*a+b)*b)/2 := by
  rw [cos_sub_cos,show a-(a+b) = -b by ring,neg_div,sin_neg]
  apply (le_abs_self _).trans
  simp only [abs_mul,abs_neg,abs_of_pos (show (0:ℝ)<2 from two_pos)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left abs_sin_le_abs two_pos.le)
    abs_sin_le_abs (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (a+(a+b))/2),
      abs_of_nonneg (by positivity : 0 ≤ b/2)]
  ring

theorem project {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (hs : half t k ≤ π) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    p * (cos (half t k) - cos (-t*log p - half t k)) ≤ debt t k / k := by
  have a := log_size hk
  by_cases u : -log p ≤ log k
  · have r : |-t*log p - half t k| ≤ half t k := by
      unfold half
      rw [abs_le]
      constructor <;> linarith only [mul_le_mul_of_nonneg_left u ht,
        mul_nonpos_of_nonneg_of_nonpos ht (log_nonpos hp.le hp1)]
    have z := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hs r
    rw [cos_abs] at z
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr z)).trans
      (div_nonneg (debt_nonneg hk _) (Nat.cast_nonneg _))
  let x := -log p - log k
  have h : 0 ≤ x := sub_nonneg.mpr (le_of_not_ge u)
  have m : 0 ≤ half t k := by unfold half; positivity
  rw [show -t*log p - half t k = half t k + t*x by unfold half x; ring]
  refine (mul_le_mul_of_nonneg_left (taper m (mul_nonneg ht h)) hp.le).trans ?_
  have r := mul_le_mul_of_nonneg_left (moments hp hk h (show x = _ from rfl))
    (show 0 ≤ t^2/2 by positivity)
  unfold debt half
  convert r using 1 <;> ring

theorem prob {A : Type} [Fintype A] {p : A → ℝ} (hp : Law p) (i : A) : p i ≤ 1 :=
  (single_le_sum (f:=p) (fun a _ => (hp.pos a).le) (mem_univ i)).trans_eq hp.total

theorem shadow {A : Type} [Fintype A] (p : A → ℝ) (t a : ℝ) :
    ∑ i, p i * cos (-t*log (p i) - a) ≤ ‖wave t p‖ := by
  have s := Complex.re_le_norm (wave t p * cis (-a))
  rw [norm_mul,unit,mul_one,wave,sum_mul,Complex.re_sum] at s
  simp only [score,mul_assoc,←turn,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,re,←sub_eq_add_neg] at s
  exact s

theorem axis {k : ℕ} {p : Fin k → ℝ} (hp : Law p) (hk : 0 < k)
    {t : ℝ} (ht : 0 ≤ t) (hs : half t k ≤ π) :
    cos (half t k) - debt t k ≤ ‖wave t p‖ := by
  have h := sum_le_sum (s:=univ) fun i _ => project hk ht hs (hp.pos i) (prob hp i)
  have u : (k:ℝ) ≠ 0 := by positivity
  simp only [mul_sub,sum_sub_distrib,←sum_mul,hp.total,one_mul,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ u] at h
  linarith only [h,shadow p t (half t k)]

end
end Arithmetica.Surprise

#print axioms Arithmetica.Surprise.log_size
#print axioms Arithmetica.Surprise.debt_nonneg
#print axioms Arithmetica.Surprise.first
#print axioms Arithmetica.Surprise.second
#print axioms Arithmetica.Surprise.moments
#print axioms Arithmetica.Surprise.taper
#print axioms Arithmetica.Surprise.project
#print axioms Arithmetica.Surprise.prob
#print axioms Arithmetica.Surprise.shadow
#print axioms Arithmetica.Surprise.axis
