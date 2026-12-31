import Arithmetica.ByRanks
import Arithmetica.ProductCode

/-! A signed measure on the grid which annihilates all additive scores.
    The center is arbitrary. Each other point is distinguished only by
    whether it shares a coordinate line with this center. -/
namespace Arithmetica.Star
open Finset Real Function
noncomputable section

abbrev Grid (d m : ℕ) := Fin d → Fin m
variable {d m : ℕ}
def visits (a x : Grid d m) := ∑ j, ∑ u, if update a j u = x then (1:ℝ) else 0
def v (t : ℝ) (a x : Grid d m) := t *
  (1 / (m:ℝ)^d + (if x = a then (d:ℝ)-1 else 0) - visits a x / m)

theorem on_axis (a x : Grid d m) (j : Fin d) :
    (∑ u, if update a j u = x then (1:ℝ) else 0) =
      if update a j (x j) = x then (1:ℝ) else 0 := by
  refine sum_eq_single_of_mem (x j) (mem_univ _) ?_
  intro u _ h
  exact if_neg (fun e => h (update_eq_iff.mp e).1)

theorem center (a : Grid d m) : visits a a = d := by
  simp [visits,on_axis,update_eq_self]

theorem other {a x : Grid d m} (ha : x ≠ a) : visits a x = 1 ∨ visits a x = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ a i := not_forall.mp (fun h => ha (funext h))
  unfold visits
  simp_rw [on_axis]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · split <;> simp
  intro j _ hj
  exact if_neg (fun e => hi ((update_eq_iff.mp e).2 i (Ne.symm hj)).symm)

theorem independent (j : Fin d) (f : Fin m → ℝ) :
    (m:ℝ) * (∑ x : Grid d m, f (x j)) = (m:ℝ)^d * ∑ u, f u := by
  let s : (Fin m × Grid d m) → (Fin m × Grid d m) :=
    fun p => (p.2 j,update p.2 j p.1)
  have e : LeftInverse s s := by
    intro p
    simp [s,update_eq_self]
  let r : Equiv.Perm (Fin m × Grid d m) := ⟨s,s,e,e⟩
  have g := Equiv.sum_comp r (fun p => f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at g
  change ∑ _ : Fin m, ∑ x : Grid d m, f (x j) = ∑ u, ∑ _ : Grid d m, f u at g
  simpa only [sum_const,card_univ,Grid,Fintype.card_fin,Fintype.card_fun,nsmul_eq_mul,
    Nat.cast_pow,←mul_sum] using g

theorem dot (a : Grid d m) (f : Grid d m → ℝ) :
    ∑ x, visits a x * f x = ∑ j, ∑ u, f (update a j u) := by
  simp only [visits,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp [ite_mul]

theorem additive (a x : Grid d m) (f : Grid d m → ℝ) (c : ℝ)
    (g : Fin d → Fin m → ℝ) (h : ∀ y, f y = c + ∑ j, g j (y j)) :
    ∑ j, f (update a j (x j)) = f x + ((d:ℝ)-1)*f a := by
  have e (j : Fin d) :
      f (update a j (x j)) = f a + (g j (x j) - g j (a j)) := by
    rw [h,h,add_assoc,add_right_inj,←sub_eq_iff_eq_add',←sum_sub_distrib]
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · simp
    intro i _ hi
    rw [update_of_ne hi,sub_self]
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    h,h]
  ring

theorem cancel (hm : 0 < m) {f : Grid d m → ℝ} (a : Grid d m) (t : ℝ)
    (hf : ∀ x, ∑ j, f (update a j (x j)) = f x + ((d:ℝ)-1)*f a) :
    ∑ x, v t a x * f x = 0 := by
  have s := congrArg (fun h : Grid d m → ℝ => ∑ x, h x) (funext hf)
  simp only [sum_add_distrib,sum_const,card_univ,Grid,Fintype.card_fun,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at s
  rw [sum_comm] at s
  have e : (m:ℝ)^d * (∑ j, ∑ u, f (update a j u)) =
      (m:ℝ)*((∑ x, f x)+(m:ℝ)^d*(((d:ℝ)-1)*f a)) := by
    rw [←s,mul_sum,mul_sum]
    exact sum_congr rfl (fun j _ => (independent j (fun u => f (update a j u))).symm)
  simp only [v,mul_assoc,←mul_sum,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,
    div_mul_eq_mul_div,ite_mul,zero_mul,one_mul]
  simp only [div_eq_mul_inv,←sum_mul]
  rw [sum_ite_eq',if_pos (mem_univ _),dot]
  have hh : (0:ℝ) < m := by exact_mod_cast hm
  refine mul_eq_zero_of_right _ ?_
  field_simp
  linarith only [e]

end
end Arithmetica.Star

#print axioms Arithmetica.Star.on_axis
#print axioms Arithmetica.Star.center
#print axioms Arithmetica.Star.other
#print axioms Arithmetica.Star.independent
#print axioms Arithmetica.Star.dot
#print axioms Arithmetica.Star.additive
#print axioms Arithmetica.Star.cancel
