import SafeSerialFour.SafeCharFour
import SafeSerialFour.SingletonCycleFinish
import SafeSerialFour.SingletonPlane

open scoped BigOperators Matrix
open SafeSerialFour.FinalRanks
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def replaceF (f : Fin 4→Fin 4) (i j : Fin 4) : Fin 4→Fin 4 := fun r=>if r=i then j else f r
def replaceN (n : Fin 4→J) (i : Fin 4) (d : J) : Fin 4→J := fun r=>if r=i then d else n r

theorem Chosen.replace {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J} (C : Chosen A B z f n)
    (i j : Fin 4) (ij : i≠j) (d : J) (H : HasRep A B d (Arrow z i j)) :
    Chosen A B z (replaceF f i j) (replaceN n i d) := by
  refine ⟨C.zd,?_,?_⟩
  · intro r
    by_cases ri : r=i
    · subst r; simpa [replaceF] using ij.symm
    · simpa [replaceF,ri] using C.fl r
  · intro r
    by_cases ri : r=i
    · subst r; simpa [replaceF,replaceN,Arrow,N] using H
    · simpa [replaceF,replaceN,Arrow,N,ri] using C.rep r

def crossPair (i j : Fin 4) : Prop :=
  (i=0∨i=1) ↔ ¬(j=0∨j=1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cross_relabel_1002 :
    ∀ i j : Fin 4,crossPair i j→∃ p : Equiv.Perm (Fin 4),
      relabelF (replaceF f1032 i j) p=f1002 := by
  unfold crossPair
  decide

theorem crossing_of_pair_mix {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {d : J} {i j : Fin 4} (H : HasRep A B d (Arrow z i j))
    (mix : B d 0+B d 1≠0) : crossPair i j := by
  obtain ⟨a,b,an,bn,ae,be⟩ := H
  rw [be 0,be 1] at mix
  fin_cases i <;> fin_cases j
  all_goals norm_num [crossPair] at ⊢
  all_goals norm_num [Arrow,N,e] at mix
  all_goals ring_nf at mix

theorem singleton1032_impossible [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1032 n)
    (arrows : AllArrows A B (zxy x y)) (mix : PairMix A B) : False := by
  obtain ⟨d,hd,m⟩ := mix 0 1 (by decide)
  obtain ⟨i,j,ij,H⟩ := arrows d hd
  have cr := crossing_of_pair_mix H m
  obtain ⟨p,hp⟩ := cross_relabel_1002 i j cr
  have C' := (C.replace i j ij d H).relabel p
  rw [hp] at C'
  obtain ⟨u,v,C'⟩ := C'.normalize
  exact singleton1002_impossible _ _ (chart_minimum hMin p) u v _ C'

theorem singleton_plane_impossible [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (P : NormalizedPlane A B) (zd : Function.Injective P.z) : False := by
  obtain ⟨f,n,C⟩ := plane_chosen P zd hMin.1
  have arr := plane_all_arrows P zd
  have mix := plane_pair_mix P
  obtain ⟨p,cases⟩ := function_six_types f C.fl
  let A' := chartA A p (fun _=>1)
  let B' := chartB B p (fun _=>1)
  have min' : MinimumFailure A' B' := chart_minimum hMin p
  have C' := C.relabel p
  have arr' := arr.relabel p
  have mix' := mix.relabel p
  obtain ⟨a,b,x,y,bn,eq⟩ := normalize_zxy (P.z∘p) C'.zd
  have C'' := C'.affine a b bn
  have arr'' := arr'.affine a b bn
  rw [eq] at C'' arr''
  rcases cases with h|h|h|h|h|h <;> rw [h] at C''
  · exact singleton1230_impossible A' B' min' x y (n∘p) C'' arr''
  · exact singleton1200_impossible A' B' min' x y (n∘p) C''
  · exact singleton1000_impossible A' B' min' x y (n∘p) C''
  · exact singleton1001_impossible A' B' min' x y (n∘p) C''
  · exact singleton1002_impossible A' B' min' x y (n∘p) C''
  · exact singleton1032_impossible A' B' min' x y (n∘p) C'' arr'' mix'

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.singleton1032_impossible
#print axioms SafeSerialFour.FinalCert.singleton_plane_impossible
