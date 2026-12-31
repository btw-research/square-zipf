import Arithmetica.RankMove

/-! The explicit square construction loses order 1/log m. No bijection
    to independent categorical outputs can improve the order. -/
namespace Arithmetica.SquareRate
open Real GridBound RankMove Star ProductCode Pinsker ZipfLaw
noncomputable section

variable {m : ℕ} {t : ℝ}
theorem split_size (hm : 2 ≤ m) : GridBound.size 2 m = 2*m-1 := by
  unfold GridBound.size
  omega

theorem inside (hm : 2 ≤ m) : GridBound.size 2 m < m^2 := by
  have h : GridBound.size 2 m + 1 = 2*m := by unfold GridBound.size; omega
  exact Nat.succ_le_iff.mp (h.trans_le (by nlinarith only [hm]))

theorem first (hm : 2 ≤ m) (ht : 0 < t) (hu : t < 1) : GridBound.center 2 m t < 1 := by
  have p : (2:ℝ) ≤ m := by exact_mod_cast hm
  have w : 0 < (m:ℝ) := by linarith
  apply lt_of_le_of_lt _ hu
  unfold GridBound.center
  apply mul_le_of_le_one_right ht.le
  norm_num only [Nat.cast_ofNat]
  rw [sub_le_iff_le_add]
  have e : 1/(m:ℝ)^2 ≤ 2/m := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [p]
  linarith only [e]

theorem term (hm : 2 ≤ m) (ht : 0 < t) :
    t/12 ≤ G (m^2) (GridBound.size 2 m) (edge 2 m t) (bulk 2 m t) := by
  have p : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have w := mul_le_mul_of_nonneg_left (LogRanks.gap hm) ht.le
  rw [split_size hm,G,edge,bulk]
  have e := (le_div_iff₀ (sq_pos_of_pos p)).mpr
    (show t/12 * (m:ℝ)^2 ≤ t*(m*LogRanks.L (2*m-1)-LogRanks.L (m^2)) by
      linarith only [w])
  refine e.trans_eq ?_
  field_simp
  ring

theorem poly {x : ℝ} (hx : 2 ≤ x) :
    (1-2/x)*(3-3/x+1/x^2) + (1+1/x^2)/2 ≤ 7/2 := by
  have p : 0 < x := by linarith
  have t : 0 ≤ 18*x^2 - 15*x + 4 := by nlinarith only [hx,sq_nonneg (x-2)]
  refine le_trans (le_of_eq ?_) (sub_le_self _ (div_nonneg t (by positivity : 0 ≤ 2*x^3)))
  field_simp
  ring

theorem quad (hm : 2 ≤ m) (t : ℝ) :
    V (m^2) (GridBound.size 2 m) (GridBound.center 2 m t) (edge 2 m t) (bulk 2 m t) ≤
      t^2*(7/2) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have p : 0 < (m:ℝ) := by linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (poly h) (sq_nonneg t))
  rw [V,split_size hm,count,count,Nat.cast_sub (by omega : 1 ≤ 2*m)]
  unfold GridBound.center edge bulk
  push_cast
  field_simp
  ring

theorem rate (hm : 2 ≤ m) (ht : 0 < t) (hu : t < 1) :
    t/12 - t^2*(7/2) ≤ GridBound.score 2 m t := by
  have h := inside hm
  have e : 0 < GridBound.size 2 m := by unfold GridBound.size; omega
  exact (sub_le_sub (term hm ht) (quad hm t)).trans
    (RankMove.lower e h.le (first hm ht hu)
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) ht.le)
      (fun _ hi => GridBound.low (by omega) hu hi))

theorem sharp_order (hm : 2 ≤ m) {p : Fin 2 → Fin m → ℝ} (hp : ∀ j, Law (p j))
    (r : Grid 2 m ≃ Fin (m^2)) :
    1/(2016 * H (m^2)) ≤ D (fun x => z (r x)) (joint p) := by
  have n : 0 < m := by omega
  have a := rate hm (by norm_num : (0:ℝ) < 1/84) (by norm_num)
  have w := a.trans (GridBound.bound n (inside hm) hp r
    (by norm_num) (by norm_num) (first hm (by norm_num) (by norm_num)))
  rw [div_le_iff₀ (mul_pos (by norm_num) (pos (pow_pos n 2)))]
  linarith only [w]

theorem logarithmic (hm : 2 ≤ m) {p : Fin 2 → Fin m → ℝ} (hp : ∀ j, Law (p j))
    (r : Grid 2 m ≃ Fin (m^2)) :
    1/(7056 * log m) ≤ D (fun x => z (r x)) (joint p) := by
  have n : 0 < m := by omega
  have h := upper (pow_pos n 2)
  rw [Nat.cast_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have k := LogSlice.two.trans (log_le_log (by norm_num) (show (2:ℝ) ≤ m by exact_mod_cast hm))
  exact le_trans (one_div_le_one_div_of_le (mul_pos (by norm_num) (pos (pow_pos n 2)))
    (by linarith only [k,h])) (sharp_order hm hp r)

end
end Arithmetica.SquareRate

#print axioms Arithmetica.SquareRate.split_size
#print axioms Arithmetica.SquareRate.inside
#print axioms Arithmetica.SquareRate.first
#print axioms Arithmetica.SquareRate.term
#print axioms Arithmetica.SquareRate.poly
#print axioms Arithmetica.SquareRate.quad
#print axioms Arithmetica.SquareRate.rate
#print axioms Arithmetica.SquareRate.sharp_order
#print axioms Arithmetica.SquareRate.logarithmic
