import Arithmetica.Pinsker

/-! A finite inverse-rank law and the elementary logarithmic integral test.
    Ranks start at one. The argument i in the sums starts at zero. -/
namespace Arithmetica.ZipfLaw
open Real Finset Pinsker
noncomputable section

def w (i : ℕ) : ℝ := 1 / ((i:ℝ) + 1)
def H (N : ℕ) := ∑ i ∈ range N, w i
def z {N : ℕ} (i : Fin N) := w i / H N
def inc (i : ℕ) := log ((i:ℝ)+1+1) - log ((i:ℝ)+1)

theorem lo (i : ℕ) : w (i+1) ≤ inc i := by
  have h : 0 < (i:ℝ)+1 := by positivity
  have k := log_le_sub_one_of_pos (div_pos h (add_pos h zero_lt_one))
  rw [log_div h.ne' (add_pos h zero_lt_one).ne'] at k
  have u : 1 - ((i:ℝ)+1)/((i:ℝ)+1+1) = w (i+1) := by
    simp only [w,Nat.cast_add,Nat.cast_one]
    field_simp
  unfold inc
  linarith only [u,k]

theorem hi (i : ℕ) : inc i ≤ w i := by
  have h : 0 < (i:ℝ)+1 := by positivity
  have k := log_le_sub_one_of_pos (div_pos (add_pos h zero_lt_one) h)
  rw [log_div (add_pos h zero_lt_one).ne' h.ne'] at k
  refine k.trans_eq ?_
  rw [w]
  field_simp

theorem positive (i : ℕ) : 0 < w i := by unfold w; positivity
theorem inc_pos (i : ℕ) : 0 < inc i := (positive _).trans_le (lo i)

theorem squares (i : ℕ) : (inc i)^2 ≤ 2 * (w i - w (i+1)) := by
  refine (pow_le_pow_left₀ (inc_pos i).le (hi i) 2).trans ?_
  simp only [w,Nat.cast_add,Nat.cast_one]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [Nat.cast_nonneg (α:=ℝ) i]

theorem sum_inc (N : ℕ) : ∑ i ∈ range N, inc i = log ((N:ℝ)+1) := by
  have e (i : ℕ) : inc i = log (((i+1:ℕ):ℝ)+1) - log ((i:ℝ)+1) := by simp [inc]
  simp only [e]
  rw [sum_range_sub (fun j => log ((j:ℝ)+1))]
  simp

theorem small (N : ℕ) : log ((N:ℝ)+1) ≤ H N := by
  rw [←sum_inc]
  exact sum_le_sum fun i _ => hi i

theorem upper {N : ℕ} (h : 0 < N) : H N ≤ 1 + log N := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [H,sum_range_succ',Nat.cast_succ,←sum_inc,add_comm]
  exact add_le_add (by norm_num [w]) (sum_le_sum fun i _ => lo i)

theorem lower {N : ℕ} (h : 0 < N) : log N ≤ H N :=
  (log_le_log (Nat.cast_pos.mpr h) (le_add_of_nonneg_right zero_le_one)).trans (small N)

theorem pos {N : ℕ} (h : 0 < N) : 0 < H N :=
  (log_pos (lt_add_of_pos_left 1 (Nat.cast_pos.mpr h))).trans_le (small N)

theorem law {N : ℕ} (h : 0 < N) : Law (@z N) := by
  refine ⟨fun i => div_pos (positive i) (pos h), ?_⟩
  simp only [z,div_eq_mul_inv,←sum_mul,Fin.sum_univ_eq_sum_range]
  exact mul_inv_cancel₀ (pos h).ne'

theorem perm {N : ℕ} {I : Type} [Fintype I] (h : 0 < N) (r : I ≃ Fin N) :
    Law (fun i => z (r i)) :=
  ⟨fun i => (law h).pos (r i),(r.sum_comp z).trans (law h).total⟩

theorem excess {m : ℕ} (hm : 1 < m) : log (2*H m/H (m^2)) ≤ 1 / log m := by
  have a := Nat.zero_lt_of_lt hm
  have b := pos (pow_pos a 2)
  have e := lower (pow_pos a 2)
  rw [Nat.cast_pow,log_pow] at e
  norm_num at e
  have u : 0 < log m := log_pos (by exact_mod_cast hm)
  refine (log_le_sub_one_of_pos (div_pos (mul_pos two_pos (pos a)) b)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ b]
  have k := mul_le_mul_of_nonneg_left e
    (show 0 ≤ 1/log m + 1 by positivity)
  rw [add_mul,one_mul,←mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ u.ne'] at k
  linarith only [upper a,k]

end
end Arithmetica.ZipfLaw

#print axioms Arithmetica.ZipfLaw.lo
#print axioms Arithmetica.ZipfLaw.hi
#print axioms Arithmetica.ZipfLaw.positive
#print axioms Arithmetica.ZipfLaw.inc_pos
#print axioms Arithmetica.ZipfLaw.squares
#print axioms Arithmetica.ZipfLaw.sum_inc
#print axioms Arithmetica.ZipfLaw.small
#print axioms Arithmetica.ZipfLaw.upper
#print axioms Arithmetica.ZipfLaw.lower
#print axioms Arithmetica.ZipfLaw.pos
#print axioms Arithmetica.ZipfLaw.law
#print axioms Arithmetica.ZipfLaw.perm
#print axioms Arithmetica.ZipfLaw.excess
