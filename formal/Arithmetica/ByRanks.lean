import Arithmetica.EntropyMove

/-! The top-ranked cell has one coefficient. Among all sets of k-1
    further cells, the least favorable are ranks 2 through k. -/
namespace Arithmetica.ByRanks
open Finset Real ZipfLaw Pinsker EntropyMove
noncomputable section

def cut (k : ℕ) (a b c : ℝ) (i : ℕ) := if i = 0 then a else if i < k then b else c
def certificate (N k : ℕ) (a b c : ℝ) :=
  ∑ i ∈ range N, gain (w i) (cut k a b c i)

theorem down {i j : ℕ} (h : i ≤ j) : w j ≤ w i := by
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right h 1

theorem least {i k : ℕ} {a b c d : ℝ}
    (h : b < c) (hc : c < w i) (hw : c < w k)
    (ha : i = 0 → d = a) (hd : i ≠ 0 → d = b ∨ d = c) :
    gain (w i) (cut k a b c i) +
      (d - cut k a b c i) * ((gain (w k) c - gain (w k) b) / (c - b)) ≤
      gain (w i) d := by
  have eq : (c-b) * ((gain (w k) c - gain (w k) b) / (c - b)) =
      gain (w k) c - gain (w k) b :=
    mul_div_cancel₀ _ (sub_pos.mpr h).ne'
  by_cases e : i = 0
  · simp [ha e,cut,e]
  rw [cut,if_neg e]
  by_cases m : i < k
  · rw [if_pos m]
    rcases hd e with rfl|rfl
    · simp
    rw [eq]
    linarith only [EntropyMove.order hw h.le (down m.le)]
  rw [if_neg m]
  rcases hd e with w|w
  · rw [w,←neg_sub c b,neg_mul,eq]
    linarith only [EntropyMove.order hc h.le (down (le_of_not_gt m))]
  simp [w]

theorem low {N k : ℕ} {a b c : ℝ} {d : Fin N → ℝ}
    (h : b < c) (hc : ∀ i < N, c < w i) (hw : c < w k)
    (ha : ∀ i, i.val = 0 → d i = a) (hd : ∀ i, i.val ≠ 0 → d i = b ∨ d i = c)
    (hs : ∑ i, d i = ∑ i ∈ range N, cut k a b c i) :
    certificate N k a b c ≤ ∑ i, gain (w i.val) (d i) := by
  have e := sum_le_sum (s:=univ) (fun (i : Fin N) _ =>
    least h (hc _ i.isLt) hw (ha i) (hd i))
  rw [sum_add_distrib,←sum_mul,sum_sub_distrib,Fin.sum_univ_eq_sum_range,hs,
    sub_self,zero_mul,add_zero] at e
  simpa only [certificate,Fin.sum_univ_eq_sum_range
    (fun i => gain (w i) (cut k a b c i))] using e

theorem sum_cut {N k : ℕ} (hk : 0 < k) (h : k ≤ N) (a b c : ℝ) :
    ∑ i ∈ range N, cut k a b c i = a - b + k*(b-c) + N*c := by
  have e (i : ℕ) : cut k a b c i = (if i = 0 then a-b else 0) +
      (if i < k then b-c else 0) + c := by
    by_cases hi : i = 0
    · simp [cut,hi,hk]
    simp only [cut,if_neg hi]
    split <;> ring
  have u : (range N).filter (fun i => i < k) = range k := by
    ext i
    simp
    omega
  rw [sum_congr rfl (fun i _ => e i),sum_add_distrib,sum_add_distrib,
    sum_ite_eq',if_pos (mem_range.mpr (hk.trans_le h)),←sum_filter,u,
    sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul]

theorem scaled {N : ℕ} {q : Fin N → ℝ} (h : 0 < N) :
    H N * D z q = ∑ i, w i.val * log (w i.val / (H N * q i)) := by
  have hh := pos h
  unfold D z
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [div_div,←mul_assoc,mul_div_cancel₀ _ hh.ne']

theorem bound {N k : ℕ} {q d : Fin N → ℝ} {a b c : ℝ}
    (h : 0 < N) (hq : Law q) (hb : b < c) (hc : ∀ i < N, c < w i) (hw : c < w k)
    (ha : ∀ i, i.val = 0 → d i = a) (hd : ∀ i, i.val ≠ 0 → d i = b ∨ d i = c)
    (hs : ∑ i, d i = ∑ i ∈ range N, cut k a b c i) (ha' : a < 1)
    (he : ∑ i, d i * log (H N * q i) = 0) :
    certificate N k a b c ≤ H N * D z q := by
  have hh := pos h
  rw [scaled h]
  refine (low hb hc hw ha hd hs).trans
    (against (fun i => positive i.val) (fun i => mul_pos hh (hq.pos i)) ?_ ?_ he)
  · intro i
    by_cases u : i.val = 0
    · simpa [ha i u,w,u] using ha'
    rcases hd i u with e|e
    · exact e.trans_lt (hb.trans (hc _ i.isLt))
    exact e.trans_lt (hc _ i.isLt)
  rw [Fin.sum_univ_eq_sum_range,←mul_sum,hq.total,mul_one,H]

end
end Arithmetica.ByRanks

#print axioms Arithmetica.ByRanks.down
#print axioms Arithmetica.ByRanks.least
#print axioms Arithmetica.ByRanks.low
#print axioms Arithmetica.ByRanks.sum_cut
#print axioms Arithmetica.ByRanks.scaled
#print axioms Arithmetica.ByRanks.bound
