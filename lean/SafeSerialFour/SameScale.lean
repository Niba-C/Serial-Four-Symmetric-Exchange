import SafeSerialFour.SafeCharFour
import SafeSerialFour.DetFour
import SafeSerialFour.MonoEndpointFinish
import SafeSerialFour.TripleRows

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Independent nonzero scales of the donor's column and row.  They
need not preserve AB, so the minimum-failure hypothesis stays on the
original factors.  Every paired-minor and Gram nonvanishing test
transports literally. -/
structure TestScale (J K : Type) [Zero K] where
  a : J → K
  b : J → K
  an : ∀ j, a j ≠ 0
  bn : ∀ j, b j ≠ 0

variable (w : TestScale J K)
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

def testA : Matrix (Fin 4) J K := A * Matrix.diagonal w.a
def testB : Matrix J (Fin 4) K := Matrix.diagonal w.b * B

@[simp] theorem testA_apply (i : Fin 4) (g : J) :
    testA w A i g = A i g * w.a g := by simp [testA]
@[simp] theorem testB_apply (g : J) (i : Fin 4) :
    testB w B g i = w.b g * B g i := by simp [testB]

theorem testA_ne (i : Fin 4) (g : J) : testA w A i g ≠ 0 ↔ A i g ≠ 0 := by
  simp [w.an]
theorem testB_ne (g : J) (i : Fin 4) : testB w B g i ≠ 0 ↔ B g i ≠ 0 := by
  simp [w.bn]

theorem testA_zero (i : Fin 4) (g : J) : testA w A i g = 0 ↔ A i g = 0 := by
  simp [w.an]
theorem testB_zero (g : J) (i : Fin 4) : testB w B g i = 0 ↔ B g i = 0 := by
  simp [w.bn]

theorem test_active_at (i : Fin 4) (g : J) :
    testA w A i g * testB w B g i ≠ 0 ↔ A i g * B g i ≠ 0 := by
  simp only [mul_ne_zero_iff,testA_ne,testB_ne]

theorem testA_det {R : Type} [Fintype R] [DecidableEq R]
    (r : R → Fin 4) (f : R → J) :
    ((testA w A).submatrix r f).det ≠ 0 ↔ (A.submatrix r f).det ≠ 0 := by
  have he : (testA w A).submatrix r f =
      A.submatrix r f * Matrix.diagonal (fun j => w.a (f j)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact testA_apply w A _ _
  rw [he,Matrix.det_mul,Matrix.det_diagonal,mul_ne_zero_iff]
  exact ⟨fun h=>h.1,fun h=>⟨h,Finset.prod_ne_zero_iff.mpr (fun j _=>w.an (f j))⟩⟩

theorem testB_det {R : Type} [Fintype R] [DecidableEq R]
    (r : R → Fin 4) (f : R → J) :
    ((testB w B).submatrix f r).det ≠ 0 ↔ (B.submatrix f r).det ≠ 0 := by
  have he : (testB w B).submatrix f r =
      Matrix.diagonal (fun j => w.b (f j)) * B.submatrix f r := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact testB_apply w B _ _
  rw [he,Matrix.det_mul,Matrix.det_diagonal,mul_ne_zero_iff]
  exact ⟨fun h=>h.2,fun h=>⟨Finset.prod_ne_zero_iff.mpr (fun j _=>w.bn (f j)),h⟩⟩

theorem test_triple {i j k : Fin 4} {g h p : J} :
    PairedTriple (testA w A) (testB w B) i j k g h p ↔
      PairedTriple A B i j k g h p := by
  unfold PairedTriple
  rw [testA_det w A,testB_det w B]

theorem test_full {g h p q : J} :
    PairedFull (testA w A) (testB w B) g h p q ↔ PairedFull A B g h p q := by
  unfold PairedFull
  rw [testA_det w A,testB_det w B]

theorem testFlag_iff :
    SerialFlag (testA w A) (testB w B) ↔ SerialFlag A B := by
  constructor <;> rintro ⟨r,d,h⟩ <;> refine ⟨r,d,fun k hk=>?_⟩
  · exact ⟨(testA_det w A _ _).mp (h k hk).1,(testB_det w B _ _).mp (h k hk).2⟩
  · exact ⟨(testA_det w A _ _).mpr (h k hk).1,(testB_det w B _ _).mpr (h k hk).2⟩

theorem testGram (g h : J) :
    (testB w B * testA w A) g h = w.b g * (B*A) g h * w.a h := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [testA_apply,testB_apply]
  ring

theorem testGram_ne (g h : J) :
    (testB w B * testA w A) g h ≠ 0 ↔ (B*A) g h ≠ 0 := by
  rw [testGram]
  simp [w.an,w.bn]

theorem testGram_zero (g h : J) :
    (testB w B * testA w A) g h = 0 ↔ (B*A) g h = 0 := by
  rw [testGram]
  simp [w.an,w.bn]

theorem test_pairTerm (g h : J) :
    pairTerm (testB w B * testA w A) g h =
      (w.a g*w.b g)*(w.a h*w.b h)*pairTerm (B*A) g h := by
  unfold pairTerm
  simp only [testGram]
  ring

theorem test_pairZero (g h : J) :
    pairTerm (testB w B * testA w A) g h = 0 ↔ pairTerm (B*A) g h = 0 := by
  rw [test_pairTerm]
  simp [w.an,w.bn]

theorem test_tripleTerm (g h p : J) :
    tripleTerm (testB w B * testA w A) g h p =
      (w.a g*w.b g)*(w.a h*w.b h)*(w.a p*w.b p)*tripleTerm (B*A) g h p := by
  unfold tripleTerm
  simp only [testGram]
  ring

theorem test_triple_ne (g h p : J) :
    tripleTerm (testB w B * testA w A) g h p ≠ 0 ↔ tripleTerm (B*A) g h p ≠ 0 := by
  rw [test_tripleTerm]
  simp [w.an,w.bn]

theorem testReach (g h : J) (i j : Fin 4) :
    (framePair (testA w A) (testB w B) g h).Reach i j ↔
      (framePair A B g h).Reach i j := by
  have hm :
      (framePair (testA w A) (testB w B) g h).pairWeight i j =
      w.a g*w.b g*w.a h*w.b h*(framePair A B g h).pairWeight i j := by
    unfold PairData.pairWeight PairData.minorA PairData.minorB framePair
    simp only [testA_apply,testB_apply]
    ring
  unfold PairData.Reach PairData.Active PairData.alpha PairData.beta
  rw [hm]
  change (_ ≠ 0 ∧
      ((testA w A i g*testB w B g i ≠ 0 ∨ testA w A i h*testB w B h i ≠ 0) ∨
        (testA w A j g*testB w B g j ≠ 0 ∨ testA w A j h*testB w B h j ≠ 0))) ↔ _
  simp [testA,testB,framePair,w.an,w.bn,mul_ne_zero_iff]
  <;> tauto

theorem min_test_active_pair [SafeCharFour K] (hM : MinimumFailure A B)
    (g h : J) (hg : ∃ i,testA w A i g*testB w B g i ≠ 0)
    (hh : ∃ i,testA w A i h*testB w B h i ≠ 0) :
    pairTerm (testB w B*testA w A) g h = 0 := by
  apply (test_pairZero w A B g h).mpr
  obtain ⟨i,hi⟩:=hg
  obtain ⟨j,hj⟩:=hh
  exact senior_pair_zero_of_noFlag A B hM.1 (minimum_noFlag A B hM)
    ⟨i,(mul_ne_zero_iff.mp ((test_active_at w A B i g).mp hi)).1,
        (mul_ne_zero_iff.mp ((test_active_at w A B i g).mp hi)).2⟩
    ⟨j,(mul_ne_zero_iff.mp ((test_active_at w A B j h).mp hj)).1,
        (mul_ne_zero_iff.mp ((test_active_at w A B j h).mp hj)).2⟩

theorem min_test_O_pair [SafeCharFour K] (hM : MinimumFailure A B)
    (g : J) (ht : (testB w B*testA w A) g g=0)
    (ha : ∃i,testA w A i g*testB w B g i≠0) (h : J) :
    pairTerm (testB w B*testA w A) g h=0 := by
  apply (test_pairZero w A B g h).mpr
  obtain ⟨i,hi⟩:=ha
  exact minimum_zero_trace_active_all_pair_zero A B hM g
    ((testGram_zero w A B g g).mp ht) ⟨i,(test_active_at w A B i g).mp hi⟩ h

theorem min_test_no_pure [SafeCharFour K] (hM : MinimumFailure A B)
    {i : Fin 4} {g : J} (hi : testA w A i g*testB w B g i≠0) :
    (∃ j≠i,testA w A j g≠0)∧(∃ j≠i,testB w B g j≠0) := by
  obtain ⟨ha,hb⟩:=mul_ne_zero_iff.mp ((test_active_at w A B i g).mp hi)
  obtain ⟨⟨j,hj,hja⟩,⟨k,hk,hkb⟩⟩:=minimum_no_pure_active A B hM ha hb
  exact ⟨⟨j,hj,(testA_ne w A j g).mpr hja⟩,⟨k,hk,(testB_ne w B g k).mpr hkb⟩⟩

theorem min_test_has_active (hM : MinimumFailure A B) (i : Fin 4) :
    ∃g,testA w A i g*testB w B g i≠0 := by
  by_contra hn
  push_neg at hn
  have he : (A*B) i i=0 := by
    rw [Matrix.mul_apply]
    apply Fintype.sum_eq_zero
    intro g
    by_contra ht
    exact ((test_active_at w A B i g).mpr ht) (hn g)
  rw [hM.1,Matrix.one_apply_eq] at he
  exact one_ne_zero he

theorem min_test_endpoint [SafeCharFour K] (hM : MinimumFailure A B)
    {g h p : J} (ht : tripleTerm (testB w B*testA w A) g h p≠0) :
    ∃ q,PairedFull (testA w A) (testB w B) g h p q := by
  obtain ⟨q,hq⟩:=tripleEndpoint_exists A B hM.1 ((test_triple_ne w A B g h p).mp ht)
  exact ⟨q,(test_full w A B).mpr hq⟩

theorem min_test_paired_rows {g h p : J}
    (ht : tripleTerm (testB w B*testA w A) g h p≠0) :
    PairedTriple (testA w A) (testB w B) 0 1 2 g h p ∨
    PairedTriple (testA w A) (testB w B) 0 1 3 g h p ∨
    PairedTriple (testA w A) (testB w B) 0 2 3 g h p ∨
    PairedTriple (testA w A) (testB w B) 1 2 3 g h p :=
  tripleTerm_has_paired_rows _ _ ht

end
end SafeSerialFour

#print axioms SafeSerialFour.testFlag_iff
#print axioms SafeSerialFour.test_pairZero
#print axioms SafeSerialFour.test_triple_ne
#print axioms SafeSerialFour.testReach
#print axioms SafeSerialFour.min_test_active_pair
#print axioms SafeSerialFour.min_test_O_pair
#print axioms SafeSerialFour.min_test_endpoint
