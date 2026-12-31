import SafeSerialFour.SafeCharFour
import SafeSerialFour.PairPlane

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def NoPurePlane (U : Submodule K (Fin 4→K)) : Prop :=
  ∀ v∈U,∀ i,v i≠0→∃ j≠i,v j≠0

def AllActiveTraced (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) : Prop :=
  ∀ d,IsActive A B d→(B*A) d d≠0

def AllActiveTripleZero (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) : Prop :=
  ∀ g h p,IsActive A B g→IsActive A B h→IsActive A B p→tripleTerm (B*A) g h p=0

theorem no_active_prod (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    {d : J} (hn : ¬IsActive A B d) (i : Fin 4) : A i d*B d i=0 :=
  by_contra (fun h=>hn ⟨i,(mul_ne_zero_iff.mp h).1,(mul_ne_zero_iff.mp h).2⟩)

theorem gram_trace_zero_of_inactive (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    {d : J} (hn : ¬IsActive A B d) : (B*A) d d=0 := by
  rw [Matrix.mul_apply]
  apply Fintype.sum_eq_zero
  intro i
  rw [mul_comm]
  exact no_active_prod A B hn i

theorem col_ne_zero_of_minimum [SafeCharFour K] (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (d : J) : (fun i=>A i d)≠0 := by
  obtain ⟨i,hi⟩ := (minimum_bilateral A B hMin).1 d
  intro he
  exact hi (congrFun he i)

theorem row_ne_zero_of_minimum [SafeCharFour K] (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (d : J) : (fun i=>B d i)≠0 := by
  obtain ⟨i,hi⟩ := (minimum_bilateral A B hMin).2 d
  intro he
  exact hi (congrFun he i)

theorem in_cut_colSpan (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A*B=1) (S T : Finset J) (hST : S∪T=Finset.univ)
    (w : Fin 4→K) (hw : ∀d∈T,evalRow B d w=0) : w∈colSpan A S := by
  rw [identity_reconstruct A B hAB w]
  apply Submodule.sum_mem
  intro d _
  by_cases hd : d∈S
  · exact Submodule.smul_mem _ _ (column_mem_colSpan A S hd)
  · have hT : d∈T := by
      have hh : d∈S∪T := by rw [hST]; simp
      exact (Finset.mem_union.mp hh).resolve_left hd
    rw [hw d hT,zero_smul]
    exact Submodule.zero_mem _

theorem eval_plane_active_proportional [SafeCharFour K] (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (hTrace : AllActiveTraced A B) (hTriple : AllActiveTripleZero A B)
    {g h n : J} (hg : IsActive A B g) (hh : IsActive A B h) (hn : IsActive A B n)
    {w : Fin 4→K} (hw : w∈pairPlane (fun i=>A i g) (fun i=>A i h)) :
    evalRow B n w*(B*A) g g=(B*A) n g*evalRow B g w := by
  obtain ⟨a,b,he⟩ := (pairPlane_mem_iff _ _ _).mp hw
  have h1 := pairPlane_eval B n _ _ w a b he
  have h2 := pairPlane_eval B g _ _ w a b he
  simp only [evalRow_on_col] at h1 h2
  rw [h1,h2]
  have hrec := traced_rectangle (B*A) g n h (hTrace g hg) (hTrace n hn) (hTrace h hh)
    (minimum_trace_pair_zero A B hMin g n (hTrace g hg) (hTrace n hn))
    (minimum_trace_pair_zero A B hMin g h (hTrace g hg) (hTrace h hh))
    (minimum_trace_pair_zero A B hMin n h (hTrace n hn) (hTrace h hh))
    (hTriple g n h hg hn hh)
  linear_combination b*hrec

theorem identity_active_at [SafeCharFour K] (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (i : Fin 4) : ∃d,A i d*B d i≠0 := by
  by_contra hn
  push_neg at hn
  have he : (A*B) i i=0 := by rw [Matrix.mul_apply]; exact Fintype.sum_eq_zero _ hn
  rw [hMin.1,Matrix.one_apply_eq] at he
  exact one_ne_zero he

theorem lowColumn_cut_impossible [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (hTrace : AllActiveTraced A B) (hTriple : AllActiveTripleZero A B)
    {g h : J} (hg : IsActive A B g) (hh : IsActive A B h)
    (hIndA : ¬∃ c : K,∀ i,A i h=c*A i g)
    (hPlane : ∀n,IsActive A B n→(fun i=>A i n)∈pairPlane (fun i=>A i g) (fun i=>A i h))
    (hNoPure : NoPurePlane (pairPlane (fun i=>A i g) (fun i=>A i h)))
    (S T : Finset J) (hST : S∪T=Finset.univ)
    (hgS : g∈S) (hhS : h∈S) (hgT : g∈T)
    (hRankS : (columnBlock A S).rank=2) (hRankT : (rowBlock B T).rank=3) : False := by
  let U := pairPlane (fun i=>A i g) (fun i=>A i h)
  have hS : colSpan A S=U := pairColSpan_eq A S hgS hhS hRankS (col_ne_zero_of_minimum A B hMin g) hIndA
  obtain ⟨w,hwne,hwT⟩ := rank_three_has_kernel B T hRankT
  have hw : w∈U := hS ▸ in_cut_colSpan A B hMin.1 S T hST w hwT
  have hwN (n : J) (hn : IsActive A B n) : evalRow B n w=0 := by
    have he := eval_plane_active_proportional A B hMin hTrace hTriple hg hh hn hw
    rw [hwT g hgT,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (hTrace g hg)
  obtain ⟨d,hd⟩ : ∃d,evalRow B d w≠0 := by
    by_contra hn
    push_neg at hn
    apply hwne
    rw [identity_reconstruct A B hMin.1 w]
    simp [hn]
  have hdS : d∈S := by
    by_contra hn
    have he : d∈S∪T := by rw [hST]; simp
    exact hd (hwT d ((Finset.mem_union.mp he).resolve_left hn))
  have hdU : (fun i=>A i d)∈U := hS ▸ column_mem_colSpan A S hdS
  have hdIn : ¬IsActive A B d := fun ha=>hd (hwN d ha)
  have hdtrace := gram_trace_zero_of_inactive A B hdIn
  have hdg : (B*A) g d≠0 := by
    by_contra hn
    obtain ⟨c,hc⟩ := eval_pairPlane_kernel_line B g _ _ w (fun i=>A i d) hw hdU hwne
      (hwT g hgT) hn (Or.inl (hTrace g hg))
    have ht : (B*A) d d=c*evalRow B d w := by
      rw [←evalRow_on_col A B d d]
      exact (show evalRow B d (fun i=>A i d)=c*evalRow B d w from by
        have he : (fun i=>A i d)=(fun i=>c*w i) := funext hc
        rw [he,evalRow_smul])
    rw [hdtrace] at ht
    have hc0 : c=0 := (mul_eq_zero.mp ht.symm).resolve_right hd
    apply col_ne_zero_of_minimum A B hMin d
    funext i
    simp [hc i,hc0]
  obtain ⟨i,hi⟩ := (minimum_bilateral A B hMin).2 d
  obtain ⟨n,hn⟩ := identity_active_at A B hMin i
  have hnAct : IsActive A B n := ⟨i,(mul_ne_zero_iff.mp hn).1,(mul_ne_zero_iff.mp hn).2⟩
  have hnd : (B*A) n d≠0 := by
    have he := eval_plane_active_proportional A B hMin hTrace hTriple hg hh hnAct hdU
    simp only [evalRow_on_col] at he
    have hng := (cross_nonzero_of_traced_pair (hTrace n hnAct) (hTrace g hg)
      (minimum_trace_pair_zero A B hMin n g (hTrace n hnAct) (hTrace g hg))).1
    intro hz
    rw [hz,zero_mul] at he
    exact mul_ne_zero hng hdg he.symm
  have hdn : (B*A) d n≠0 := by
    by_contra hn'
    obtain ⟨c,hc⟩ := eval_pairPlane_kernel_line B d _ _ (fun i=>A i d) (fun i=>A i n)
      hdU (hPlane n hnAct) (col_ne_zero_of_minimum A B hMin d) hdtrace hn'
      (eval_plane_nonzero B d hw hd)
    have hai := (mul_eq_zero.mp (no_active_prod A B hdIn i)).resolve_right hi
    exact (mul_ne_zero_iff.mp hn).1 (by rw [hc i,hai,mul_zero])
  have hT : pairTerm (B*A) n d≠0 := by simp [pairTerm,hdtrace,hnd,hdn]
  obtain ⟨j,P⟩ := center_column_partner A B hMin hn hT hi
  obtain ⟨k,hkj,hk⟩ := hNoPure _ hdU j P.dAj
  exact hk (P.dPure k hkj)

end
end SafeSerialFour

#print axioms SafeSerialFour.lowColumn_cut_impossible
