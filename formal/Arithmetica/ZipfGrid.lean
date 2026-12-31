import Arithmetica.ZipfLaw

/-! An explicit square code. The first column lists the frequent words.
    Each of the other n columns gets an equal share of half the mass. -/
namespace Arithmetica.ZipfGrid
open Real Finset Pinsker ZipfLaw
noncomputable section
variable {n : ℕ}
abbrev Axis (n : ℕ) := Fin (n+1)
abbrev Cell (n : ℕ) := Axis n × Axis n

def ix (p : Cell n) : ℕ :=
  if p.2.val = 0 then p.1.val else n * p.1.val + n + p.2.val

theorem valid (p : Cell n) : ix p < (n+1)^2 := by
  have h := Nat.mul_le_mul_left n (Nat.le_of_lt_succ p.1.isLt)
  rw [ix,add_sq,sq n]
  split <;> omega

theorem separated {a b : Cell n} (ha : a.2.val ≠ 0)
    (hb : b.2.val ≠ 0) (hab : a.1.val < b.1.val) : ix a < ix b := by
  have e := Nat.mul_le_mul_left n (show a.1.val+1 ≤ b.1.val from hab)
  rw [Nat.mul_add,Nat.mul_one] at e
  rw [ix,ix,if_neg ha,if_neg hb]
  omega

theorem distinct : Function.Injective (@ix n) := by
  intro a b he
  by_cases ha : a.2.val = 0
  · by_cases hb : b.2.val = 0
    · rw [ix,ix,if_pos ha,if_pos hb] at he
      exact Prod.ext (Fin.ext he) (Fin.ext (ha.trans hb.symm))
    rw [ix,ix,if_pos ha,if_neg hb] at he
    omega
  by_cases hb : b.2.val = 0
  · rw [ix,ix,if_neg ha,if_pos hb] at he
    omega
  rcases lt_trichotomy a.1.val b.1.val with h|h|h
  · exact False.elim ((separated ha hb h).ne he)
  · rw [ix,ix,if_neg ha,if_neg hb,h] at he
    exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
  · exact False.elim ((separated hb ha h).ne he.symm)

def place (n : ℕ) : Cell n ≃ Fin ((n+1)^2) :=
  Equiv.ofBijective (fun p => ⟨ix p,valid p⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => distinct (congrArg Fin.val e),by simp [Cell,Axis,sq]⟩)

def column (j : Axis n) : ℝ := if j.val = 0 then 1/2 else 1/(2*(n:ℝ))
def model (p : Cell n) := z p.1 * column p.2
def target (p : Cell n) := z (place n p)

theorem second (h : 0 < n) : Law (@column n) := by
  constructor
  · intro j
    unfold column
    split <;> positivity
  rw [Fin.sum_univ_succ]
  simp [column]
  have t : (0:ℝ) < n := by exact_mod_cast h
  field_simp
  ring

theorem joint (h : 0 < n) : Law (@model n) := by
  have a := law (Nat.succ_pos n)
  have b := second h
  refine ⟨fun p => mul_pos (a.pos p.1) (b.pos p.2),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [model,←mul_sum,b.total,mul_one,a.total]

theorem cover (h : 0 < n) (p : Cell n) :
    w (ix p) ≤ 2 * w p.1.val * column p.2 := by
  by_cases e : p.2.val = 0
  · rw [ix,if_pos e,column,if_pos e]
    exact le_of_eq (by ring)
  rw [ix,if_neg e,column,if_neg e,w,w]
  push_cast
  rw [show 2*(1/((p.1.val:ℝ)+1))*(1/(2*(n:ℝ))) = 1/(((p.1.val:ℝ)+1)*n) by
    field_simp
    ring]
  apply one_div_le_one_div_of_le (by positivity)
  linarith only [Nat.cast_nonneg (α:=ℝ) p.2.val]

theorem uniform (h : 0 < n) (p : Cell n) :
    target p ≤ (2 * H (n+1) / H ((n+1)^2)) * model p := by
  have a := pos (Nat.succ_pos n)
  have b := pos (pow_pos (Nat.succ_pos n) 2)
  change w (ix p) / H ((n+1)^2) ≤ 2 * H (n+1) / H ((n+1)^2) *
    (w p.1.val / H (n+1) * column p.2)
  convert div_le_div_of_nonneg_right (cover h p) b.le using 1
  field_simp
  ring

theorem penalty (h : 0 < n) :
    D (@target n) model ≤ log (2 * H (n+1) / H ((n+1)^2)) :=
  point (perm (pow_pos (Nat.succ_pos n) 2) (place n)) (joint h) (uniform h)

theorem small_cost (h : 0 < n) : D (@target n) model ≤ 1 / log (n+1:ℝ) := by
  simpa using (penalty h).trans (excess (by omega))

end
end Arithmetica.ZipfGrid

#print axioms Arithmetica.ZipfGrid.valid
#print axioms Arithmetica.ZipfGrid.separated
#print axioms Arithmetica.ZipfGrid.distinct
#print axioms Arithmetica.ZipfGrid.second
#print axioms Arithmetica.ZipfGrid.joint
#print axioms Arithmetica.ZipfGrid.cover
#print axioms Arithmetica.ZipfGrid.uniform
#print axioms Arithmetica.ZipfGrid.penalty
#print axioms Arithmetica.ZipfGrid.small_cost
