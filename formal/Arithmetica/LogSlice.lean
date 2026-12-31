import Arithmetica.ZipfLaw

/-! Uniform bounds on the logarithm used in the factorial estimate.
    The common variable z = 1/(2n+1) lies in (0,1). -/
namespace Arithmetica.LogSlice
open Real
noncomputable section

def arc (z : ℝ) := log (1+z) - log (1-z)
def tail (z : ℝ) := 2*z^3/(3*(1-z^2))
def lead (z : ℝ) := 2*z + 2/3*z^3 + 2/5*z^5

theorem arc_d {x : ℝ} (h : 0 ≤ x) (u : x < 1) :
    HasDerivAt arc (2/(1-x^2)) x := by
  have k := hasDerivAt_id' x
  have p : 0 < 1-x := sub_pos.mpr u
  have q : 0 < 1-x^2 := sub_pos.mpr (pow_lt_one₀ h u two_ne_zero)
  convert (((k.const_add 1).log (by positivity)).sub ((k.const_sub 1).log p.ne')) using 1
  field_simp
  ring

theorem tail_d {x : ℝ} (h : 0 ≤ x) (u : x < 1) :
    HasDerivAt (fun z => 2*z + tail z - arc z)
      (4*x^4/(3*(1-x^2)^2)) x := by
  have k := hasDerivAt_id' x
  have q : 0 < 1-x^2 := sub_pos.mpr (pow_lt_one₀ h u two_ne_zero)
  have a := ((k.pow 3).const_mul 2).div (((k.pow 2).const_sub 1).const_mul 3) (by positivity)
  convert ((k.const_mul 2).add a).sub (arc_d h u) using 1
  norm_num
  field_simp
  ring

theorem lead_d {x : ℝ} (h : 0 ≤ x) (u : x < 1) :
    HasDerivAt (fun z => arc z - lead z) (2*x^6/(1-x^2)) x := by
  have k := hasDerivAt_id' x
  have q : 0 < 1-x^2 := sub_pos.mpr (pow_lt_one₀ h u two_ne_zero)
  have a := ((k.const_mul 2).add ((k.pow 3).const_mul (2/3))).add ((k.pow 5).const_mul (2/5))
  convert (arc_d h u).sub a using 1
  norm_num
  field_simp
  ring

theorem rising {x : ℝ} (h : 0 < x) (u : x < 1) (f g : ℝ → ℝ)
    (hf : ∀ z, 0 ≤ z → z < 1 → HasDerivAt f (g z) z)
    (hg : ∀ z, 0 < z → z < 1 → 0 ≤ g z) : f 0 ≤ f x := by
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope f g h
    (fun z hz => (hf z hz.1 (hz.2.trans_lt u)).continuousAt.continuousWithinAt)
    (fun z hz => hf z hz.1.le (hz.2.trans u))
  have k := hg z hz.1 (hz.2.trans u)
  rw [e,sub_zero,le_div_iff₀ h,zero_mul,sub_nonneg] at k
  exact k

theorem bounds {x : ℝ} (h : 0 < x) (u : x < 1) :
    lead x ≤ arc x ∧ arc x ≤ 2*x + tail x := by
  have b := rising h u _ _ (fun _ => lead_d)
    (fun z p q => by
      have := sub_pos.mpr (pow_lt_one₀ p.le q two_ne_zero)
      positivity)
  have e := rising h u _ _ (fun _ => tail_d)
    (fun z p q => by
      have := sub_pos.mpr (pow_lt_one₀ p.le q two_ne_zero)
      positivity)
  have o : arc 0 = 0 := by norm_num [arc]
  simpa [o,show lead 0 = 0 by norm_num [lead],
    show tail 0 = 0 by norm_num [tail],sub_nonneg] using And.intro b e

theorem two : 693/1000 ≤ log 2 := by
  have b := (bounds (show (0:ℝ)<1/3 by norm_num) (by norm_num)).1
  rw [arc,←log_div (by norm_num) (by norm_num),show (1+(1:ℝ)/3)/(1-1/3)=2 by norm_num] at b
  exact le_trans (by norm_num [lead]) b

theorem step {x : ℝ} (hx : 0 < x) :
    1 ≤ (x+1/2) * (log (x+1)-log x) ∧
    (x+1/2) * (log (x+1)-log x) ≤ 1 + 1/(12*x) - 1/(12*(x+1)) := by
  let z := 1/(2*x+1)
  have h : 0 < z := by unfold z; positivity
  have u : z < 1 := by
    rw [show z = 1/(2*x+1) from rfl,div_lt_iff₀ (by positivity)]
    linarith only [hx]
  have p : 0 < x+1/2 := by positivity
  have b := bounds h u
  have e : arc z = log (x+1)-log x := by
    rw [arc,←log_div (by positivity) (sub_pos.mpr u).ne',←log_div (by positivity) hx.ne']
    congr 1
    dsimp [z]
    field_simp
    ring
  rw [←e]
  constructor
  · have k : 2*z ≤ lead z := by
      unfold lead
      linarith only [show 0 ≤ z^3 by positivity,show 0 ≤ z^5 by positivity]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (k.trans b.1) p.le)
    exact le_of_eq (by unfold z; field_simp; ring)
  refine (mul_le_mul_of_nonneg_left b.2 p.le).trans_eq ?_
  have w := sub_pos.mpr (pow_lt_one₀ h.le u two_ne_zero)
  unfold tail
  field_simp
  unfold z
  field_simp
  ring

end
end Arithmetica.LogSlice

#print axioms Arithmetica.LogSlice.arc_d
#print axioms Arithmetica.LogSlice.tail_d
#print axioms Arithmetica.LogSlice.lead_d
#print axioms Arithmetica.LogSlice.rising
#print axioms Arithmetica.LogSlice.bounds
#print axioms Arithmetica.LogSlice.two
#print axioms Arithmetica.LogSlice.step
