import SerialFour.FinalZeroFinish

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

namespace NormalizedPlane
variable (P : NormalizedPlane A B)

/-- Relabel the four coordinates of the normalized model; its level
classes and active singleton centers are transported by the same
literal row permutation. -/
def permute (e : Equiv.Perm (Fin 4)) :
    NormalizedPlane (chartA A e (fun _=>1)) (chartB B e (fun _=>1)) := by
  let A' := chartA A e (fun _=>1)
  let B' := chartB B e (fun _=>1)
  have hw (i : Fin 4) : (1:K)≠0 := one_ne_zero
  obtain ⟨hA,hB⟩ := chart_ranks A B e (fun _=>1) hw
  refine ⟨P.z∘e,hA.trans P.rankA,hB.trans P.rankB,chart_N1 A B e _ hw P.n1,?_,?_,?_,?_⟩
  · obtain ⟨i,j,hij⟩ := P.z_nonconstant
    exact ⟨e.symm i,e.symm j,by simpa using hij⟩
  · intro i j k hij hik hjk h1 h2
    exact P.no_three (e i) (e j) (e k) (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk) h1 h2
  · intro d hd
    obtain ⟨i,j,c,hi,hij,hc,hspan⟩ := P.column_shape d ((chart_active_iff A B e _ hw d).mp hd)
    refine ⟨e.symm i,e.symm j,c,(chart_centered_iff A B e _ hw d (e.symm i)).mpr (by simpa using hi),
      by simpa using hij,hc,?_⟩
    intro k
    simp [A',hspan,Function.comp_def]
  · intro d hd
    have hh := P.row_sum d ((chart_active_iff A B e _ hw d).mp hd)
    change (∑ i : Fin 4,B' d i)=0
    calc
      _ = ∑ i : Fin 4,B d (e i) := by simp [B']
      _ = _ := (Equiv.sum_comp e (fun i=>B d i)).trans hh

@[simp] theorem permute_z (e : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (P.permute A B e).z i=P.z (e i) := rfl

end NormalizedPlane

/-- Canonical normalized level partitions. The singleton case uses
z0=0,z1=1; a double class is always placed at rows0,1 and normalized to
0, with row2 normalized to1. -/
structure SingletonCanonical (P : NormalizedPlane A B) : Prop where
  z0 : P.z 0=0
  z1 : P.z 1=1
  distinct : Function.Injective P.z

structure DoubleDoubleCanonical (P : NormalizedPlane A B) : Prop where
  z0 : P.z 0=0
  z1 : P.z 1=0
  z2 : P.z 2=1
  z3 : P.z 3=1

structure DoubleSingleCanonical (P : NormalizedPlane A B) : Prop where
  z0 : P.z 0=0
  z1 : P.z 1=0
  z2 : P.z 2=1
  z3_ne0 : P.z 3≠0
  z3_ne1 : P.z 3≠1

/-- All possible level partitions of the dense-radical model reduce to
the three canonical cases. The branch proofs take literal normalized
parameters, not extra matroid assumptions. -/
theorem normalized_plane_dispatch [CharP K 3] (hMin : MinimumFailure A B)
    (P : NormalizedPlane A B)
    (hSingle : ∀ (C : Matrix (Fin 4) J K) (D : Matrix J (Fin 4) K),
      MinimumFailure C D→∀ Q : NormalizedPlane C D,SingletonCanonical C D Q→False)
    (hDouble : ∀ (C : Matrix (Fin 4) J K) (D : Matrix J (Fin 4) K),
      MinimumFailure C D→∀ Q : NormalizedPlane C D,DoubleDoubleCanonical C D Q→False)
    (hSplit : ∀ (C : Matrix (Fin 4) J K) (D : Matrix J (Fin 4) K),
      MinimumFailure C D→∀ Q : NormalizedPlane C D,DoubleSingleCanonical C D Q→False) :
    False := by
  classical
  by_cases hInj : Function.Injective P.z
  · have hne : P.z 1-P.z 0≠0 := sub_ne_zero.mpr (hInj.ne (by decide : (1:Fin 4)≠0))
    let b := (P.z 1-P.z 0)⁻¹
    let a := -(b*P.z 0)
    let Q := P.affine_z A B a b (inv_ne_zero hne)
    have h0 : Q.z 0=0 := by simp [Q,a,NormalizedPlane.affine_z_z]
    have h1 : Q.z 1=1 := by simp only [Q,NormalizedPlane.affine_z_z]; dsimp [a,b]; field_simp [hne]; ring
    have hQInj : Function.Injective Q.z := by
      intro i j he
      simp only [Q,NormalizedPlane.affine_z_z] at he
      exact hInj (mul_left_cancel₀ (inv_ne_zero hne) (add_left_cancel he))
    exact hSingle A B hMin Q ⟨h0,h1,hQInj⟩
  · unfold Function.Injective at hInj
    push_neg at hInj
    obtain ⟨r,s,hrsEq,hrs⟩ := hInj
    obtain ⟨k,l,hrk,hrl,hsk,hsl,hkl⟩ := PairData.exists_complement_pair r s hrs
    have hrk' : P.z r≠P.z k := fun he=>P.no_three r s k hrs hrk hsk hrsEq he
    have hrl' : P.z r≠P.z l := fun he=>P.no_three r s l hrs hrl hsl hrsEq he
    obtain ⟨e,he0,he1,he2,he3⟩ := PairData.exists_perm_four r s k l hrs hrk hrl hsk hsl hkl
    let A' := chartA A e (fun _=>1)
    let B' := chartB B e (fun _=>1)
    let P' := P.permute A B e
    have hMin' := chart_minimum A B hMin e (fun _=>1) (fun _=>one_ne_zero)
    have hp0 : P'.z 0=P.z r := by simp [P',he0]
    have hp1 : P'.z 1=P.z s := by simp [P',he1]
    have hp2 : P'.z 2=P.z k := by simp [P',he2]
    have hp3 : P'.z 3=P.z l := by simp [P',he3]
    have hne : P'.z 2-P'.z 0≠0 := by rw [hp2,hp0]; exact sub_ne_zero.mpr hrk'.symm
    let b := (P'.z 2-P'.z 0)⁻¹
    let a := -(b*P'.z 0)
    let Q := P'.affine_z A' B' a b (inv_ne_zero hne)
    have h0 : Q.z 0=0 := by simp [Q,a,NormalizedPlane.affine_z_z]
    have h1 : Q.z 1=0 := by
      simp only [Q,NormalizedPlane.affine_z_z]
      rw [hp1,←hrsEq]
      dsimp [a]
      rw [hp0,neg_add_cancel]
    have h2 : Q.z 2=1 := by simp only [Q,NormalizedPlane.affine_z_z]; dsimp [a,b]; field_simp [hne]; ring
    have h3ne : Q.z 3≠0 := by
      intro he
      have hEq : Q.z 3=Q.z 0 := he.trans h0.symm
      simp only [Q,NormalizedPlane.affine_z_z] at hEq
      have hh := mul_left_cancel₀ (inv_ne_zero hne) (add_left_cancel hEq)
      rw [hp3,hp0] at hh
      exact hrl' hh.symm
    by_cases he : P.z k=P.z l
    · have h3 : Q.z 3=1 := by
        rw [←h2]
        simp only [Q,NormalizedPlane.affine_z_z]
        rw [hp3,hp2,he]
      exact hDouble A' B' hMin' Q ⟨h0,h1,h2,h3⟩
    · have h3ne1 : Q.z 3≠1 := by
        intro hh
        have hEq : Q.z 3=Q.z 2 := hh.trans h2.symm
        simp only [Q,NormalizedPlane.affine_z_z] at hEq
        have hh' := mul_left_cancel₀ (inv_ne_zero hne) (add_left_cancel hEq)
        rw [hp3,hp2] at hh'
        exact he hh'.symm
      exact hSplit A' B' hMin' Q ⟨h0,h1,h2,h3ne,h3ne1⟩

/-- All remaining mathematical work is in the literal rank-(2,2) case
or one of the three canonical rank-(2,3) branches. The verified active
layers, O/N2 elimination, plane rank bound, radical-zero, transpose,
and normalization are used here as actual theorems. -/
theorem minimum_failure_final_dispatch [CharP K 3] (hMin : MinimumFailure A B)
    (hN1 : N1Frame A B)
    (hTriple : ∀ (C : Matrix (Fin 4) J K) (D : Matrix J (Fin 4) K), MinimumFailure C D →
      ∀ g h p,IsActive C D g→IsActive C D h→IsActive C D p→tripleTerm (D*C) g h p=0)
    (hPartner : ∀ (C : Matrix (Fin 4) J K) (D : Matrix J (Fin 4) K), MinimumFailure C D →
      ∀ g : J,(D*C) g g≠0→∃ d : J,pairTerm (D*C) g d≠0)
    (h22 : ∀ (C : Matrix (Fin 4) J K) (D : Matrix J (Fin 4) K),MinimumFailure C D→N1Frame C D→
      Module.finrank K (colSpace C D)=2→Module.finrank K (rowSpace C D)=2→False)
    (hSingle : ∀ (C : Matrix (Fin 4) J K) (D : Matrix J (Fin 4) K),
      MinimumFailure C D→∀ Q : NormalizedPlane C D,SingletonCanonical C D Q→False)
    (hDouble : ∀ (C : Matrix (Fin 4) J K) (D : Matrix J (Fin 4) K),
      MinimumFailure C D→∀ Q : NormalizedPlane C D,DoubleDoubleCanonical C D Q→False)
    (hSplit : ∀ (C : Matrix (Fin 4) J K) (D : Matrix J (Fin 4) K),
      MinimumFailure C D→∀ Q : NormalizedPlane C D,DoubleSingleCanonical C D Q→False) :
    False := by
  have h23 (C : Matrix (Fin 4) J K) (D : Matrix J (Fin 4) K) (hM : MinimumFailure C D)
      (hN : N1Frame C D) (ha : Module.finrank K (colSpace C D)=2) (hb : Module.finrank K (rowSpace C D)=3) : False := by
    obtain ⟨R⟩ := exists_radical_plane C D hM hN (hTriple C D hM) ha hb
    have hDense := minimum_radical_dense C D hM (hPartner C D hM) hN R
    obtain ⟨Q⟩ := normalized_plane_of_dense_radical C D hM hN R hDense
    have hM' := chart_minimum C D hM (Equiv.refl _) (fun i=>(R.P.u i)⁻¹) (fun i=>inv_ne_zero (hDense i))
    exact normalized_plane_dispatch _ _ hM' Q hSingle hDouble hSplit
  rcases active_rank_cases A B hMin hN1 (hTriple A B hMin) with h|h|h
  · exact h22 A B hMin hN1 h.1 h.2
  · exact h23 A B hMin hN1 h.1 h.2
  · exact h23 B.transpose A.transpose (minimum_transpose A B hMin) (N1Frame_transpose A B hN1)
      (by rw [colSpace_transpose A B]; exact h.2) (by rw [rowSpace_transpose A B]; exact h.1)

#print axioms normalized_plane_dispatch
#print axioms minimum_failure_final_dispatch
end
end SerialFour.FinalRanks
