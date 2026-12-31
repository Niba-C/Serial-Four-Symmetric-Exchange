import SafeSerialFour.SafeCharFour
import SafeSerialFour.ActiveTripleDispatch
import SafeSerialFour.TwoOmittedUnique

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

namespace ActiveTripleEndpoint
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
variable (E : ActiveTripleEndpoint A B)

theorem two_omitted_zero [SafeCharFour K] (hMin : MinimumFailure A B)
    {g p q : Fin 3} (hgp : g≠p) (hgq : g≠q) (hpq : p≠q) (hp : ¬E.Retains p) (hq : ¬E.Retains q) :
    tripleTerm (B*A) (E.label g) (E.label p) (E.label q)=0 := by
  have hcast (i : Fin 3) : (3 : Fin 4).succAbove i=i.castSucc := by fin_cases i <;> rfl
  obtain ⟨u,hu,hv⟩ := E.active g
  have h := minimum_two_omitted_principal3_unconditional A B hMin E.f E.u 3 E.fullA E.fullB E.localA E.localB
    hgp hgq hpq
    (fun i=>by simpa [omitA3,omitB3,Matrix.submatrix_apply,hcast,row,label] using E.notRetains_zero hp i)
    (fun i=>by simpa [omitA3,omitB3,Matrix.submatrix_apply,hcast,row,label] using E.notRetains_zero hq i)
    (by simpa [hcast,label] using E.notRetains_active hp)
    (by simpa [hcast,label] using E.notRetains_active hq)
    ⟨u,by simpa [hcast,label] using mul_ne_zero hu hv⟩
  simpa [hcast,label] using h

theorem triple_zero_of_same [SafeCharFour K] (hMin : MinimumFailure A B)
    (hSame : SameCenterResolution A B) :
    tripleTerm (B*A) (E.label 0) (E.label 1) (E.label 2)=0 := by
  classical
  by_cases hall : ∀ i,E.Retains i
  · exact False.elim (E.all_retains_impossible hMin hall)
  · push_neg at hall
    obtain ⟨d,hd⟩ := hall
    obtain ⟨g,h,hdg,hdh,hgh⟩ := exists_other_labels3 d
    have hgd := Ne.symm hdg
    have hhd := Ne.symm hdh
    by_cases hg : E.Retains g
    · by_cases hh : E.Retains h
      · exact (E.tripleTerm_order hgh hgd hhd).symm.trans
          (E.single_omitted_zero hMin hSame hgh hgd hhd hg hh hd)
      · exact (E.tripleTerm_order hgh hgd hhd).symm.trans
          (E.two_omitted_zero hMin hgh hgd hhd hh hd)
    · exact (E.tripleTerm_order (Ne.symm hgh) hhd hgd).symm.trans
        (E.two_omitted_zero hMin (Ne.symm hgh) hhd hgd hg hd)

end ActiveTripleEndpoint

/-- Once the one remaining same-center case is provided, the full active
principal triple statement follows from the actual endpoint
classification, not from any extra feasibility assumption. -/
theorem minimum_active_triple_zero_of_same [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (hSame : SameCenterResolution A B) (g h p : J)
    (hg : IsActive A B g) (hh : IsActive A B h) (hp : IsActive A B p) :
    tripleTerm (B*A) g h p=0 := by
  by_contra hT
  obtain ⟨q,hFull⟩ := tripleEndpoint_exists A B hMin.1 hT
  obtain ⟨u,hTriple⟩ := pairedTriple_exists_of_full hFull hT
  have hrs : u.succAbove (0:Fin 3)≠u.succAbove 1 := fun he=>by
    have hh := Fin.succAbove_right_injective he
    omega
  have hrk : u.succAbove (0:Fin 3)≠u.succAbove 2 := fun he=>by
    have hh := Fin.succAbove_right_injective he
    omega
  have hsk : u.succAbove (1:Fin 3)≠u.succAbove 2 := fun he=>by
    have hh := Fin.succAbove_right_injective he
    omega
  obtain ⟨E⟩ := exists_orderedEndpointChart A B hrs hrk (Fin.succAbove_ne _ _) hsk
    (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) hTriple hFull
  let F : ActiveTripleEndpoint A B := {
    f := E.f
    u := u
    fullA := E.fullA
    fullB := E.fullB
    localA := E.localA
    localB := E.localB
    active := fun i=>by
      fin_cases i
      · change IsActive A B (E.f 0); rw [E.f0]; exact hg
      · change IsActive A B (E.f 1); rw [E.f1]; exact hh
      · change IsActive A B (E.f 2); rw [E.f2]; exact hp
  }
  have he := F.triple_zero_of_same hMin hSame
  change tripleTerm (B*A) (E.f 0) (E.f 1) (E.f 2)=0 at he
  rw [E.f0,E.f1,E.f2] at he
  exact hT he

end
end SafeSerialFour

#print axioms SafeSerialFour.minimum_active_triple_zero_of_same
