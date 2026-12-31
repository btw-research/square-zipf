import Arithmetica.SquareRate
import Arithmetica.ZipfGrid

/-! A matching upper and lower order for the infimum over distributions
    and dictionaries. The infimum uses the very same type on both sides. -/
namespace Arithmetica.BestSquare
open Real Star ZipfLaw ProductCode Pinsker
noncomputable section

def costs (m : ℕ) : Set ℝ :=
  {x | ∃ (p : Fin 2 → Fin m → ℝ) (_ : ∀ j, Law (p j)) (r : Grid 2 m ≃ Fin (m^2)),
       D (fun y => z (r y)) (joint p) = x}
def best (m : ℕ) := sInf (costs m)
def pair (n : ℕ) (j : Fin 2) : Fin (n+1) → ℝ :=
  if j = 0 then z else ZipfGrid.column

theorem feasible {n : ℕ} (hn : 0 < n) :
    D (@ZipfGrid.target n) ZipfGrid.model ∈ costs (n+1) := by
  let r := finTwoArrowEquiv (Fin (n+1))
  refine ⟨pair n,?_,r.trans (ZipfGrid.place n),?_⟩
  · intro j
    rw [pair]
    split
    · exact ZipfLaw.law (Nat.succ_pos _)
    exact ZipfGrid.second hn
  have e (x : Grid 2 (n+1)) : joint (pair n) x = ZipfGrid.model (r x) := by
    rw [joint,Fin.prod_univ_two,pair,pair,if_pos rfl,if_neg one_ne_zero]
    rfl
  unfold D
  rw [←Equiv.sum_comp r (fun y => ZipfGrid.target y *
    log (ZipfGrid.target y / ZipfGrid.model y))]
  exact Finset.sum_congr rfl fun x _ => by rw [e]; rfl

theorem interval {m : ℕ} (hm : 2 ≤ m) :
    1/(7056*log m) ≤ best m ∧ best m ≤ 1/log m := by
  have g : ∀ x ∈ costs m, 1/(7056*log m) ≤ x := by
    rintro _ ⟨p,hp,r,rfl⟩
    exact SquareRate.logarithmic hm hp r
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have h : 0 < n := by omega
  have f := feasible h
  exact ⟨le_csInf ⟨_,f⟩ g,(csInf_le ⟨_,g⟩ f).trans (by simpa using ZipfGrid.small_cost h)⟩

end
end Arithmetica.BestSquare

#print axioms Arithmetica.BestSquare.feasible
#print axioms Arithmetica.BestSquare.interval
