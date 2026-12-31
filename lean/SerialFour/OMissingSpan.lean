import SerialFour.CharThreeActualClassificationFinal
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.CutSaturation
import SerialFour.OMissingViable

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def missingPlane (A : Matrix (Fin 4) J K) (g : J) (k : Fin 4) :
    Submodule K (Fin 4→K) :=
  Submodule.span K (Set.range (![fun i=>A i g,basisVec k] : Fin 2→Fin 4→K))

theorem missingPlane_mem_iff (A : Matrix (Fin 4) J K) (g : J) (k : Fin 4)
    (v : Fin 4→K) :
    v∈missingPlane A g k ↔ ∃ lam mu : K,∀ i,v i=lam*A i g+mu*basisVec k i := by
  unfold missingPlane
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c 0,c 1,fun i=>?_⟩
    have h := congrFun hc i
    simpa [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using h.symm
  · rintro ⟨lam,mu,h⟩
    refine ⟨![lam,mu],?_⟩
    funext i
    simpa [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using (h i).symm

theorem column_mem_colSpan (A : Matrix (Fin 4) J K) (S : Finset J) {d : J} (hd : d∈S) :
    (fun i=>A i d)∈colSpan A S := Submodule.subset_span ⟨⟨d,hd⟩,rfl⟩

/-- The low-column-rank side of a near-tight cut for a missing-row donor
is exactly contained in the two-dimensional missing-coordinate plane. -/
theorem missing_cut_plane [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {g h : J} {k : Fin 4} (hM : MissingDonor A B g k)
    (hh : A k h*B h k≠0)
    (S T : Finset J) (hST : S∪T=Finset.univ) (hInter : S∩T={g,h})
    (hSrank : (columnBlock A S).rank=2) (hTrank : (rowBlock B T).rank=3) :
    colSpan A S ≤ missingPlane A g k := by
  obtain ⟨f,hAf,hBf,⟨r,hr⟩⟩ := minimum_bilateral_usable A B hMin g
  have hgS : g∈S := (Finset.mem_inter.mp (by rw [hInter]; simp)).1
  have hhS : h∈S := (Finset.mem_inter.mp (by rw [hInter]; simp)).1
  have hAbs : h∉Set.range f := fun hF=> missing_no_coactive (minimum_noFlag A B hMin)
    hM hh ⟨f,hAf,hBf,⟨r,hr⟩,hF⟩
  obtain ⟨hcard,_,hSat,_⟩ := near_tight_basis_saturation A B f hAf hBf S T hST hInter
    hr hAbs (by omega)
  let I := basisFilter f S
  have hrI : r∈I := by simp [I,hr,hgS]
  have hcardI : I.card=2 := hcard.trans hSrank
  have hmem : (fun i=>A i h)∈basisColSpan A f S := hSat.symm ▸ column_mem_colSpan A S hhS
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
  obtain ⟨u,hu⟩ : ∃ u : ↥I,A k (f u.val)≠0 := by
    by_contra hn
    push_neg at hn
    have h := congrFun hv k
    exact (mul_ne_zero_iff.mp hh).1 (by simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hn] using h.symm)
  have hue : (u.val:Fin 4)≠r := by
    intro he
    exact hu (by rw [he,hr,hM.1])
  have hI : ({r,u.val}:Finset (Fin 4))=I := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rcases Finset.mem_insert.mp hi with h|h
      · exact h.symm ▸ hrI
      · exact (Finset.mem_singleton.mp h).symm ▸ u.property
    · rw [hcardI,Finset.card_pair (Ne.symm hue)]
  rw [←hSat]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have hj : j.val∈({r,u.val}:Finset (Fin 4)) := hI.symm ▸ j.property
  rcases Finset.mem_insert.mp hj with H|H
  · apply (missingPlane_mem_iff A g k _).mpr
    exact ⟨1,0,fun i=>by simp [H,hr]⟩
  · have he := Finset.mem_singleton.mp H
    apply (missingPlane_mem_iff A g k _).mpr
    obtain ⟨lam,mu,hform⟩ := missing_viable_column hMin.1 (minimum_noFlag A B hMin) hM
      ⟨f,hAf,hBf,⟨r,hr⟩,⟨u.val,rfl⟩⟩ hu
    exact ⟨lam,mu,fun i=>by simpa [he] using hform i⟩

end
end SerialFour

#print axioms SerialFour.missing_cut_plane
