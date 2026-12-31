import SerialFour.CharThree.SingletonFiveCases
import SerialFour.SingletonMain

open Matrix
open scoped BigOperators Matrix
open SerialFour.FinalRanks
namespace SerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- A pure coordinate relabeling preserves the actual five singleton
geometry facts, including genuine mixed partner existence. -/
theorem SingletonFacts.relabel
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    (F : SingletonFacts A B) (p : Equiv.Perm (Fin 4)) :
    SingletonFacts (chartA A p (fun _=>1)) (chartB B p (fun _=>1)) := by
  have gram : chartB B p (fun _=>1) * chartA A p (fun _=>1)=B*A :=
    chart_gram A B p _ (fun _=>one_ne_zero)
  have act (d : J) (h : IsActive (chartA A p (fun _=>1)) (chartB B p (fun _=>1)) d) :
      IsActive A B d := by
    obtain ⟨i,ha,hb⟩ := h
    exact ⟨p i,by simpa using ha,by simpa using hb⟩
  constructor
  · intro g d hg hd
    rw [gram]
    exact F.activePairZero g d (act g hg) (act d hd)
  · intro g d i ha ht hb
    rw [gram] at ht
    obtain ⟨j,H⟩ := F.columnCross (i:=p i) (g:=g) (d:=d)
      (by simpa using ha) ht (by simpa using hb)
    let j' := p.symm j
    have ji : i≠j' := by
      intro h
      exact H.ne (by simpa [j'] using congrArg p h)
    have outside (k : Fin 4) (hk : k≠j') : p k≠j := by
      intro h
      exact hk (by simpa [j'] using congrArg p.symm h)
    refine ⟨j',⟨ji,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · simpa [j'] using H.gAj
    · simpa [j'] using H.gBj
    · intro k ki kj
      exact ⟨by simpa using (H.gRest (p k) (p.injective.ne ki) (outside k kj)).1,
        by simpa using (H.gRest (p k) (p.injective.ne ki) (outside k kj)).2⟩
    · simpa [j'] using H.dAj
    · intro k kj
      simpa using H.dPure (p k) (outside k kj)
    · simpa [j'] using H.dBj
    · intro k kj
      simpa using H.dRest (p k) (outside k kj)
  · intro g d i ha ht hb
    rw [gram] at ht
    obtain ⟨j,H⟩ := F.rowCross (i:=p i) (g:=g) (d:=d)
      (by simpa using ha) ht (by simpa using hb)
    let j' := p.symm j
    have ji : i≠j' := by
      intro h
      exact H.ne (by simpa [j'] using congrArg p h)
    have outside (k : Fin 4) (hk : k≠j') : p k≠j := by
      intro h
      exact hk (by simpa [j'] using congrArg p.symm h)
    refine ⟨j',⟨ji,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · simpa [j',Matrix.transpose_apply] using H.gAj
    · simpa [j',Matrix.transpose_apply] using H.gBj
    · intro k ki kj
      exact ⟨by simpa [Matrix.transpose_apply] using (H.gRest (p k) (p.injective.ne ki) (outside k kj)).1,
        by simpa [Matrix.transpose_apply] using (H.gRest (p k) (p.injective.ne ki) (outside k kj)).2⟩
    · simpa [j',Matrix.transpose_apply] using H.dAj
    · intro k kj
      simpa [Matrix.transpose_apply] using H.dPure (p k) (outside k kj)
    · simpa [j',Matrix.transpose_apply] using H.dBj
    · intro k kj
      simpa [Matrix.transpose_apply] using H.dRest (p k) (outside k kj)
  · intro g d i ha ht hb
    rw [gram] at ht
    obtain ⟨v,hv,hcan⟩ := F.columnCancel (i:=p i) (g:=g) (d:=d)
      (by simpa using ha) ht (by simpa using hb)
    refine ⟨p.symm v,?_,?_⟩
    · intro h
      exact hv (by simpa using congrArg p h)
    · simpa using hcan
  · intro g hg
    rw [gram] at hg ⊢
    exact F.mixedPartner g hg

/-- The two disjoint two-cycles case has an actual crossing arrow because
the active row space has rank three. Replacing its outgoing arrow gives
the previously eliminated 1002 graph; relabeling transports all facts. -/
theorem singleton1032_impossible_c3
    (hTwo : (2:K)≠0)
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (F : SingletonFacts A B)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1032 n)
    (arrows : AllArrows A B (zxy x y)) (mix : PairMix A B) : False := by
  obtain ⟨d,hd,m⟩ := mix 0 1 (by decide)
  obtain ⟨i,j,ij,H⟩ := arrows d hd
  have cr := crossing_of_pair_mix H m
  obtain ⟨p,hp⟩ := cross_relabel_1002 i j cr
  have C' := (C.replace i j ij d H).relabel p
  rw [hp] at C'
  obtain ⟨u,v,C'⟩ := C'.normalize
  exact singleton1002_impossible_c3 hTwo _ _ (chart_minimum hMin p) (F.relabel p) u v _ C'

/-- Complete characteristic-three exclusion of all singleton level classes
in the actual normalized (2,3) plane. Each local fact is derived from
the recovered global lemmas via F, and the zero pair sum is explicit.
All six loopless patterns are covered. -/
theorem singleton_plane_impossible_c3 [CharP K 3]
    (hTwo : (2:K)≠0)
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (F : SingletonFacts A B)
    (hSum : ∀ g : J, (∑ d : J, pairTerm (B*A) g d) = 0)
    (P : NormalizedPlane A B) (zd : Function.Injective P.z) : False := by
  obtain ⟨f,n,C⟩ := plane_chosen P zd hMin.1
  have arr := plane_all_arrows P zd
  have mix := plane_pair_mix P
  obtain ⟨p,cases⟩ := function_six_types f C.fl
  let A' := chartA A p (fun _=>1)
  let B' := chartB B p (fun _=>1)
  have min' : MinimumFailure A' B' := chart_minimum hMin p
  have F' : SingletonFacts A' B' := F.relabel p
  have sum' : ∀ g : J, (∑ d : J, pairTerm (B'*A') g d)=0 := by
    have gram : B'*A'=B*A := chart_gram A B p _ (fun _=>one_ne_zero)
    rw [gram]
    exact hSum
  have C' := C.relabel p
  have arr' := arr.relabel p
  have mix' := mix.relabel p
  obtain ⟨a,b,x,y,bn,eq⟩ := normalize_zxy (P.z∘p) C'.zd
  have C'' := C'.affine a b bn
  have arr'' := arr'.affine a b bn
  rw [eq] at C'' arr''
  rcases cases with h|h|h|h|h|h <;> rw [h] at C''
  · exact singleton1230_impossible_c3 A' B' min' F' sum' x y (n∘p) C''
  · exact singleton1200_impossible_c3 A' B' min' F' x y (n∘p) C''
  · exact singleton1000_impossible_c3 A' B' min' F' sum' x y (n∘p) C''
  · exact singleton1001_impossible_c3 A' B' min' F' x y (n∘p) C''
  · exact singleton1002_impossible_c3 hTwo A' B' min' F' x y (n∘p) C''
  · exact singleton1032_impossible_c3 hTwo A' B' min' F' x y (n∘p) C'' arr'' mix'

#print axioms SingletonFacts.relabel
#print axioms singleton1032_impossible_c3
#print axioms singleton_plane_impossible_c3
end
end SerialFour.FinalCert
