import ExactExchange.LiftMatrices
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open scoped BigOperators Matrix

namespace MatroidGap
namespace WitnessChart

variable {I F G K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G]
  {A : Matrix I (F ⊕ G) K} {B : Matrix (F ⊕ G) I K}

noncomputable section

private theorem det_permute_col_ne {W : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix W W K) (p : Equiv.Perm W) (h : M.det ≠ 0) :
    (M.submatrix id p).det ≠ 0 := by
  intro hz
  have he : M = (M.submatrix id p).submatrix id p.symm := by
    ext i j
    simp
  apply h
  rw [he,Matrix.det_permute',hz,mul_zero]

private theorem det_permute_row_ne {W : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix W W K) (p : Equiv.Perm W) (h : M.det ≠ 0) :
    (M.submatrix p id).det ≠ 0 := by
  intro hz
  have he : M = (M.submatrix p id).submatrix p.symm id := by
    ext i j
    simp
  apply h
  rw [he,Matrix.det_permute,hz,mul_zero]

/-- Delete the row and column of a literal standard identity row. -/
private theorem det_erase_of_identity_row {W : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix W W K) (i0 : W)
    (hr : ∀ j, M i0 j = if i0 = j then 1 else 0) :
    (M.submatrix (fun x : ↥(Finset.univ.erase i0) => x.val)
      (fun x : ↥(Finset.univ.erase i0) => x.val)).det = M.det := by
  classical
  let s : Finset W := Finset.univ.erase i0
  have he : Matrix.of (s.piecewise M.row (Matrix.row (1 : Matrix W W K))) = M := by
    ext i j
    by_cases h : i = i0
    · subst i
      simp [s,hr,Matrix.one_apply]
    · simp [s,h]
  change (M.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).det = M.det
  rw [← Matrix.det_piecewise_one_eq_submatrix_det M s,he]

private theorem attained_of_no_axis (c : WitnessChart A B) (ld : c.W ↪ c.Aug)
    (hreal : ∀ w, ∃ d : F ⊕ G, ld w = Sum.inl d)
    (Gs : Finset G)
    (hGs : ∀ g, g ∈ Gs ↔ ∃ w : c.W, ld w = Sum.inl (Sum.inr g))
    (ha : (c.actualA.submatrix id ld).det ≠ 0)
    (hb : (c.actualB.submatrix ld id).det ≠ 0) :
    Attained A B Gs.card := by
  classical
  let d : c.W ↪ (F ⊕ G) :=
    ⟨fun w => Classical.choose (hreal w), by
      intro x y hxy
      have hx := Classical.choose_spec (hreal x)
      have hy := Classical.choose_spec (hreal y)
      change Classical.choose (hreal x) = Classical.choose (hreal y) at hxy
      rw [hxy] at hx
      exact ld.injective (hx.trans hy.symm)⟩
  have hd (w : c.W) : ld w = Sum.inl (d w) := Classical.choose_spec (hreal w)
  have hg (g : G) : g ∈ Gs ↔ ∃ w : c.W, d w = Sum.inr g := by
    rw [hGs g]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w, Sum.inl.inj ((hd w).symm.trans hw)⟩
    · rintro ⟨w,hw⟩
      exact ⟨w, (hd w).trans (congrArg Sum.inl hw)⟩
  have hAE : c.actualA.submatrix id ld = A.submatrix c.target d := by
    ext i j
    change c.actualA i (ld j) = A (c.target i) (d j)
    rw [hd]
    rfl
  have hBE : c.actualB.submatrix ld id = B.submatrix d c.target := by
    ext i j
    change c.actualB (ld i) j = B (d i) (c.target j)
    rw [hd]
    rfl
  rw [hAE] at ha
  rw [hBE] at hb
  exact attained_of_injections A B c.target d Gs hg ha hb

/-- If the augmented basis contains one artificial axis, delete exactly
that original target coordinate and the unique axis label.  The minors
on the remaining actual target/donor sets are both nonsingular. -/
private theorem attained_of_one_axis (c : WitnessChart A B) (ld : c.W ↪ c.Aug)
    (w0 i0 : c.W) (haxis : ld w0 = Sum.inr i0)
    (hreal : ∀ w, w ≠ w0 → ∃ d : F ⊕ G, ld w = Sum.inl d)
    (Gs : Finset G)
    (hGs : ∀ g, g ∈ Gs ↔ ∃ w : c.W, ld w = Sum.inl (Sum.inr g))
    (ha : (c.actualA.submatrix id ld).det ≠ 0)
    (hb : (c.actualB.submatrix ld id).det ≠ 0) :
    Attained A B Gs.card := by
  classical
  let p : Equiv.Perm c.W := Equiv.swap i0 w0
  have hpi : p i0 = w0 := by simp [p]
  let ld' : c.W ↪ c.Aug := p.toEmbedding.trans ld
  have haxis' : ld' i0 = Sum.inr i0 := by
    change ld (p i0) = _
    rw [hpi,haxis]
  have hreal' (w : c.W) (hw : w ≠ i0) : ∃ d : F ⊕ G, ld' w = Sum.inl d := by
    exact hreal (p w) (fun hh => hw (p.injective (hh.trans hpi.symm)))
  let MA : Matrix c.W c.W K := c.actualA.submatrix id ld'
  let MB : Matrix c.W c.W K := c.actualB.submatrix ld' id
  have hMA : MA.det ≠ 0 := by
    change ((c.actualA.submatrix id ld).submatrix id p).det ≠ 0
    exact det_permute_col_ne _ p ha
  have hMB : MB.det ≠ 0 := by
    change ((c.actualB.submatrix ld id).submatrix p id).det ≠ 0
    exact det_permute_row_ne _ p hb
  have hrowA (j : c.W) : MA.transpose i0 j = if i0 = j then 1 else 0 := by
    change c.actualA j (ld' i0) = _
    rw [haxis']
    simp [actualA,eq_comm]
  have hrowB (j : c.W) : MB i0 j = if i0 = j then 1 else 0 := by
    change c.actualB (ld' i0) j = _
    rw [haxis']
    rfl
  let s : Finset c.W := Finset.univ.erase i0
  have hAred : (MA.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).det ≠ 0 := by
    have h := det_erase_of_identity_row MA.transpose i0 hrowA
    change ((MA.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).transpose).det =
      MA.transpose.det at h
    have he : (MA.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).det = MA.det := by
      simpa only [Matrix.det_transpose] using h
    rw [he]
    exact hMA
  have hBred : (MB.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).det ≠ 0 := by
    have h := det_erase_of_identity_row MB i0 hrowB
    change (MB.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).det = MB.det at h
    rw [h]
    exact hMB
  have hsub (w : ↥s) : w.val ≠ i0 := (Finset.mem_erase.mp w.property).1
  let d : ↥s ↪ (F ⊕ G) :=
    ⟨fun w => Classical.choose (hreal' w.val (hsub w)), by
      intro x y hxy
      have hx := Classical.choose_spec (hreal' x.val (hsub x))
      have hy := Classical.choose_spec (hreal' y.val (hsub y))
      change Classical.choose (hreal' x.val (hsub x)) =
        Classical.choose (hreal' y.val (hsub y)) at hxy
      rw [hxy] at hx
      exact Subtype.ext (ld'.injective (hx.trans hy.symm))⟩
  let t : ↥s ↪ I := ⟨fun w => c.target w.val,
    fun _ _ h => Subtype.ext (c.target.injective h)⟩
  have hd (w : ↥s) : ld' w.val = Sum.inl (d w) :=
    Classical.choose_spec (hreal' w.val (hsub w))
  have hg' (g : G) : g ∈ Gs ↔ ∃ w : c.W, ld' w = Sum.inl (Sum.inr g) := by
    rw [hGs g]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨p.symm w, by change ld (p (p.symm w)) = _; rw [p.apply_symm_apply,hw]⟩
    · rintro ⟨w,hw⟩
      exact ⟨p w,hw⟩
  have hg (g : G) : g ∈ Gs ↔ ∃ w : ↥s, d w = Sum.inr g := by
    rw [hg']
    constructor
    · rintro ⟨w,hw⟩
      have hn : w ≠ i0 := by
        intro hn
        subst w
        rw [haxis'] at hw
        simp at hw
      let w' : ↥s := ⟨w, Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩⟩
      exact ⟨w', Sum.inl.inj ((hd w').symm.trans hw)⟩
    · rintro ⟨w,hw⟩
      exact ⟨w.val,(hd w).trans (congrArg Sum.inl hw)⟩
  have hAE : MA.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val) =
      A.submatrix t d := by
    ext i j
    change c.actualA i.val (ld' j.val) = A (t i) (d j)
    rw [hd]
    rfl
  have hBE : MB.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val) =
      B.submatrix d t := by
    ext i j
    change c.actualB (ld' i.val) j.val = B (d i) (t j)
    rw [hd]
    rfl
  rw [hAE] at hAred
  rw [hBE] at hBred
  exact attained_of_injections A B t d Gs hg hAred hBred

/-- A common projected basis with exactly one external label forces the
actual predecessor count, including the artificial-axis case. -/
theorem predecessor_of_common (c : WitnessChart A B)
    (f : c.R ↪ ((c.R ⊕ c.N) ⊕ c.E))
    (ho : OneExternal f) (hf : CommonBasis c.Ag c.Bg c.U c.V f) :
    Attained A B (c.Gs.card - 1) := by
  classical
  obtain ⟨r0,e,he,hother⟩ := ho
  let Gs := c.goodSet f r0 hother
  have hcard : Gs.card = c.Gs.card - 1 := c.goodSet_card f r0 hother
  have hg (g : G) : g ∈ Gs ↔
      ∃ w : c.W, c.liftDonors f w = Sum.inl (Sum.inr g) :=
    c.mem_goodSet f r0 e he hother g
  obtain ⟨ha,hb⟩ := c.lifted_augmented_nonzero f hf
  rw [← hcard]
  cases e with
  | inl i =>
      have hx : c.liftDonors f (Sum.inr r0) = Sum.inr i := by
        rw [c.lift_external f r0 _ he]; rfl
      have hreal (w : c.W) (hw : w ≠ Sum.inr r0) : ∃ d : F ⊕ G,
          c.liftDonors f w = Sum.inl d := by
        cases w with
        | inl x => exact ⟨Sum.inl x.val,rfl⟩
        | inr r =>
          have hr : r ≠ r0 := fun hh => hw (congrArg Sum.inr hh)
          obtain ⟨g,hg⟩ := c.lift_good_other f r0 hother ⟨r,hr⟩
          exact ⟨Sum.inr g,hg⟩
      exact c.attained_of_one_axis (c.liftDonors f) (Sum.inr r0) i hx hreal Gs hg ha hb
  | inr x =>
      have hreal (w : c.W) : ∃ d : F ⊕ G, c.liftDonors f w = Sum.inl d := by
        cases w with
        | inl y => exact ⟨Sum.inl y.val,rfl⟩
        | inr r =>
          by_cases hr : r = r0
          · subst r
            exact ⟨Sum.inl x.val, by rw [c.lift_external f r0 _ he]; rfl⟩
          · obtain ⟨g,hg⟩ := c.lift_good_other f r0 hother ⟨r,hr⟩
            exact ⟨Sum.inr g,hg⟩
      exact c.attained_of_no_axis (c.liftDonors f) hreal Gs hg ha hb

end
end WitnessChart

variable {I F G K : Type} [Field K]
  [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G]

/-- Actual downward-gap theorem for two finite arrays with left-right
identity transition. In particular it holds in every field. -/
theorem downward_gap (A : Matrix I (F ⊕ G) K) (B : Matrix (F ⊕ G) I K)
    (hAB : A * B = 1) (q : ℕ) (hq : 0 < q)
    (ha : Attained A B q) (hno : ¬ Attained A B (q - 1)) :
    2*q ≤ Fintype.card G := by
  classical
  obtain ⟨Fs,Gs,t,hq',ha,hb⟩ := ha
  let c : WitnessChart A B := ⟨Fs,Gs,t,ha,hb⟩
  have hn (f : c.R ↪ ((c.R ⊕ c.N) ⊕ c.E)) (ho : OneExternal f) :
      ¬ CommonBasis c.Ag c.Bg c.U c.V f := by
    intro hf
    apply hno
    simpa [c,hq'] using c.predecessor_of_common f ho hf
  have hc := normalized_gap c.Ag c.Bg c.U c.V (c.normalized_relation hAB) hn
  change Fintype.card (↥Gs) ≤ Fintype.card {g : G // g ∉ Gs} at hc
  rw [Fintype.card_subtype_compl] at hc
  simp only [Fintype.card_coe] at hc
  omega

#print axioms WitnessChart.predecessor_of_common
#print axioms downward_gap

end MatroidGap
