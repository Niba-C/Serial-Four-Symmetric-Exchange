import SafeSerialFour.ContractRank
import SafeSerialFour.OverlapCut

open scoped BigOperators Matrix

namespace SafeSerialFour
open MatroidGap

variable {K R N X : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype N] [DecidableEq N] [Fintype X] [DecidableEq X]

noncomputable section

def lowerUnit (C : Matrix X Unit K) (D : Matrix X R K) :
    Matrix (Unit ⊕ X) (Unit ⊕ R) K :=
  Matrix.fromBlocks 1 0 C D

/-- Adjoin the contracted label (the unique left label) to a residual
candidate donor set. -/
def liftSet (S : Finset X) : Finset (Unit ⊕ X) := by
  classical
  exact Finset.univ.filter (Sum.elim (fun _ : Unit => True) (fun d => d ∈ S))

@[simp] theorem liftSet_left (S : Finset X) (u : Unit) : Sum.inl u ∈ liftSet S := by
  simp [liftSet]

@[simp] theorem liftSet_right (S : Finset X) (d : X) : Sum.inr d ∈ liftSet S ↔ d ∈ S := by
  simp [liftSet]

def liftSetEquiv (S : Finset X) : (Unit ⊕ ↥S) ≃ ↥(liftSet S) :=
  Equiv.ofBijective (Sum.elim (fun u : Unit => ⟨Sum.inl u,liftSet_left S u⟩)
    (fun d : ↥S => ⟨Sum.inr d.val,(liftSet_right S d.val).mpr d.property⟩)) (by
    constructor
    · intro a b h
      have he := congrArg (fun d : ↥(liftSet S) => d.val) h
      rcases a with a|a <;> rcases b with b|b
      · exact congrArg Sum.inl (Subsingleton.elim a b)
      · cases he
      · cases he
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))
    · intro d
      rcases hd : d.val with u|x
      · exact ⟨Sum.inl u,Subtype.ext hd.symm⟩
      · exact ⟨Sum.inr ⟨x,(liftSet_right S x).mp (hd ▸ d.property)⟩,
          Subtype.ext hd.symm⟩)

theorem lift_column_rank (C : Matrix Unit X K) (D : Matrix R X K) (S : Finset X) :
    (columnBlock (upperUnit C D) (liftSet S)).rank = (columnBlock D S).rank + 1 := by
  have he : (columnBlock (upperUnit C D) (liftSet S)).submatrix
      (Equiv.refl (Unit ⊕ R)) (liftSetEquiv S) =
      upperUnit (C.submatrix id Subtype.val) (columnBlock D S) := by
    ext i j
    cases i <;> cases j <;> rfl
  have hr := Matrix.rank_submatrix (columnBlock (upperUnit C D) (liftSet S))
    (Equiv.refl (Unit ⊕ R)) (liftSetEquiv S)
  rw [he,rank_upperUnit] at hr
  exact hr.symm

theorem lift_row_rank (C : Matrix X Unit K) (D : Matrix X R K) (S : Finset X) :
    (rowBlock (lowerUnit C D) (liftSet S)).rank = (rowBlock D S).rank + 1 := by
  have he : (rowBlock (lowerUnit C D) (liftSet S)).submatrix
      (liftSetEquiv S) (Equiv.refl (Unit ⊕ R)) =
      lowerUnit (C.submatrix Subtype.val id) (rowBlock D S) := by
    ext i j
    cases i <;> cases j <;> rfl
  have hr := Matrix.rank_submatrix (rowBlock (lowerUnit C D) (liftSet S))
    (liftSetEquiv S) (Equiv.refl (Unit ⊕ R))
  rw [he,lowerUnit,rank_lowerUnit] at hr
  exact hr.symm

/-- A literal paired full residual selection extends by the contracted
unit label to a literal paired full selection in the original chart. -/
theorem lift_paired (C : Matrix Unit X K) (A : Matrix R X K)
    (D : Matrix X Unit K) (B : Matrix X R K)
    (f : R ↪ X)
    (ha : (A.submatrix id f).det ≠ 0) (hb : (B.submatrix f id).det ≠ 0) :
    ((upperUnit C A).submatrix id ((Function.Embedding.refl Unit).sumMap f)).det ≠ 0 ∧
    ((lowerUnit D B).submatrix ((Function.Embedding.refl Unit).sumMap f) id).det ≠ 0 := by
  have hA : (upperUnit C A).submatrix id ((Function.Embedding.refl Unit).sumMap f) =
      upperUnit (C.submatrix id f) (A.submatrix id f) := by
    ext i j
    cases i <;> cases j <;> rfl
  have hB : (lowerUnit D B).submatrix ((Function.Embedding.refl Unit).sumMap f) id =
      lowerUnit (D.submatrix f id) (B.submatrix f id) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [hA,hB,upperUnit,lowerUnit,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul,one_mul]
  exact ⟨ha,hb⟩

/-- In a normalized chart with one fixed common-reference label and one
external label, if there is no full common basis through both, then the
actual factor ranks of two overlapping donor subsets sum to ambient
dimension plus one. The subsets cover all labels and intersect exactly
in the designated pair. Both ranks are at least two. -/
theorem normalized_absent_pair_near_tight
    (a : Matrix R N K) (b : Matrix N R K)
    (u : Matrix R Unit K) (v : Matrix Unit R K)
    (C : Matrix Unit ((R ⊕ N) ⊕ Unit) K)
    (D : Matrix ((R ⊕ N) ⊕ Unit) Unit K)
    (hNo : ∀ f : (Unit ⊕ R) ↪ (Unit ⊕ ((R ⊕ N) ⊕ Unit)),
      Sum.inl () ∈ Set.range f → Sum.inr (Sum.inr ()) ∈ Set.range f →
      ¬ (((upperUnit C (fullA a u)).submatrix id f).det ≠ 0 ∧
      ((lowerUnit D (fullB b v)).submatrix f id).det ≠ 0))
    (ha : ∃ i, u i () ≠ 0) (hb : ∃ j, v () j ≠ 0) :
    ∃ S T : Finset (Unit ⊕ ((R ⊕ N) ⊕ Unit)),
      S ∪ T = Finset.univ ∧ S ∩ T = {Sum.inl (),Sum.inr (Sum.inr ())} ∧
      2 ≤ (columnBlock (upperUnit C (fullA a u)) S).rank ∧
      2 ≤ (rowBlock (lowerUnit D (fullB b v)) T).rank ∧
      (columnBlock (upperUnit C (fullA a u)) S).rank +
        (rowBlock (lowerUnit D (fullB b v)) T).rank = Fintype.card R + 2 := by
  classical
  have hNo' : ∀ f : R ↪ ((R ⊕ N) ⊕ Unit), UsesExternal () f →
      ¬ CommonBasis a b u v f := by
    intro f hf hP
    obtain ⟨i,hi,_⟩ := hf
    let g := (Function.Embedding.refl Unit).sumMap f
    apply hNo g
    · exact ⟨Sum.inl (),rfl⟩
    · exact ⟨Sum.inr i,congrArg Sum.inr hi⟩
    · exact lift_paired C (fullA a u) D (fullB b v) f hP.1 hP.2
  obtain ⟨S,T,hunion,hinter,hp,hq,hr⟩ :=
    normalized_overlap_rank_cut a b u v hNo' ha hb
  have ha' := lift_column_rank C (fullA a u) S
  have hb' := lift_row_rank D (fullB b v) T
  refine ⟨liftSet S,liftSet T,?_,?_,?_,?_,?_⟩
  · ext d
    cases d with
    | inl u => simp
    | inr d =>
      simp only [Finset.mem_union,liftSet_right,Finset.mem_univ,iff_true]
      have hh : d ∈ S ∪ T := by rw [hunion]; simp
      exact Finset.mem_union.mp hh
  · ext d
    cases d with
    | inl u =>
      cases u
      simp
    | inr d =>
      have hh : d ∈ S ∩ T ↔ d = Sum.inr () := by
        rw [hinter,Finset.mem_singleton]
      simpa only [Finset.mem_inter,liftSet_right,Finset.mem_insert,Finset.mem_singleton,
        Sum.inr.injEq,reduceCtorEq,false_or] using hh
  · rw [ha']
    omega
  · rw [hb']
    omega
  · rw [ha',hb']
    omega

#print axioms lift_column_rank
#print axioms lift_row_rank
#print axioms lift_paired
#print axioms normalized_absent_pair_near_tight

end
end SafeSerialFour
