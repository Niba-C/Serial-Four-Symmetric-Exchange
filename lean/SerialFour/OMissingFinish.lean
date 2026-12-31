import SerialFour.CharThreeTranspose
import SerialFour.CharThreeActualClassificationFinal
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.OMissingSpan
import SerialFour.OUnionActual

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def evalRow (B : Matrix J (Fin 4) K) (d : J) (v : Fin 4→K) : K :=
  ∑ i,B d i*v i

theorem evalRow_on_col (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (d e : J) :
    evalRow B d (fun i=>A i e) = (B*A) d e := rfl

theorem evalRow_smul (B : Matrix J (Fin 4) K) (d : J) (c : K) (v : Fin 4→K) :
    evalRow B d (fun i=>c*v i) = c*evalRow B d v := by
  rw [evalRow,evalRow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem evalRow_plane (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g h : J) (k : Fin 4) (v : Fin 4→K) (lam mu : K)
    (he : ∀ i,v i=lam*A i g+mu*basisVec k i) :
    evalRow B h v = lam*(B*A) h g+mu*B h k := by
  unfold evalRow
  simp_rw [he,mul_add]
  rw [Finset.sum_add_distrib,Matrix.mul_apply,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · calc
      _ = ∑ i, mu*(B h i*basisVec k i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [←Finset.mul_sum]; simp [basisVec]

theorem identity_reconstruct (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A*B=1) (w : Fin 4→K) :
    w = ∑ d:J, evalRow B d w • (fun i=>A i d) := by
  have hh := Matrix.mulVec_mulVec w A B
  rw [hAB,Matrix.one_mulVec] at hh
  funext i
  rw [← congrFun hh i]
  simp [Matrix.mulVec,dotProduct,evalRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem rank_three_has_kernel (B : Matrix J (Fin 4) K) (T : Finset J)
    (hr : (rowBlock B T).rank=3) :
    ∃ w : Fin 4→K,w≠0 ∧ ∀ d∈T,evalRow B d w=0 := by
  let M := rowBlock B T
  let W := LinearMap.ker M.mulVecLin
  have hdim : Module.finrank K W=1 := by
    have hh := M.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at hh
    change M.rank+Module.finrank K W=Fintype.card (Fin 4) at hh
    change M.rank=3 at hr
    rw [hr,Fintype.card_fin] at hh
    omega
  have hW : W≠⊥ := fun h=>by rw [h,finrank_bot] at hdim; omega
  obtain ⟨w,hw,hne⟩ := (Submodule.ne_bot_iff W).mp hW
  have hw' := LinearMap.mem_ker.mp hw
  exact ⟨w,hne,fun d hd=>congrFun hw' ⟨d,hd⟩⟩

theorem in_plane_of_annihilating_cut (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A*B=1) (S T : Finset J) (hST : S∪T=Finset.univ)
    {g : J} {k : Fin 4} (hPlane : colSpan A S≤missingPlane A g k)
    (w : Fin 4→K) (hw : ∀ d∈T,evalRow B d w=0) : w∈missingPlane A g k := by
  rw [identity_reconstruct A B hAB w]
  apply Submodule.sum_mem
  intro d _
  by_cases hd : d∈S
  · exact Submodule.smul_mem _ _ (hPlane (column_mem_colSpan A S hd))
  · have hT : d∈T := by
      have hh : d∈S∪T := by rw [hST]; simp
      exact (Finset.mem_union.mp hh).resolve_left hd
    rw [hw d hT,zero_smul]
    exact Submodule.zero_mem _

/-- If h is an active member of the missing plane with trace zero and
nonzero coefficient along the original donor, then its row annihilator
inside the plane is exactly its own column line. -/
theorem missing_plane_kernel_line (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g h : J) (k : Fin 4) {L M : K} (hL : L≠0)
    (hForm : ∀ i,A i h=L*A i g+M*basisVec k i)
    (hTrace : (B*A) h h=0) (hBk : B h k≠0)
    (w : Fin 4→K) (hW : w∈missingPlane A g k)
    (hOrth : evalRow B h w=0) :
    ∃ c : K,∀ i,w i=c*A i h := by
  obtain ⟨lam,mu,hform⟩ := (missingPlane_mem_iff A g k w).mp hW
  have h1 := evalRow_plane A B g h k w lam mu hform
  rw [hOrth] at h1
  have h2 := evalRow_plane A B g h k (fun i=>A i h) L M hForm
  rw [evalRow_on_col,hTrace] at h2
  have hh : L*mu=lam*M := by
    apply mul_right_cancel₀ hBk
    linear_combination -L*h1+lam*h2
  have hm : mu=lam/L*M := by
    apply (mul_left_cancel₀ hL)
    calc
      L*mu = lam*M := hh
      _ = L*(lam/L*M) := by field_simp [hL]
  refine ⟨lam/L,fun i=>?_⟩
  rw [hform,hForm,hm]
  field_simp [hL]
  <;> ring

/-- The low-column-rank cut branch cannot occur for two donors g,h when
g is missing exactly row k and h is active there. -/
theorem missing_low_column_cut_impossible [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {g h : J} {k : Fin 4} (hM : MissingDonor A B g k) (hh : A k h*B h k≠0)
    (S T : Finset J) (hST : S∪T=Finset.univ) (hInter : S∩T={g,h})
    (hSrank : (columnBlock A S).rank=2) (hTrank : (rowBlock B T).rank=3) : False := by
  have hhS : h∈S := (Finset.mem_inter.mp (by rw [hInter]; simp)).1
  have hhT : h∈T := (Finset.mem_inter.mp (by rw [hInter]; simp)).2
  have hPlane := missing_cut_plane A B hMin hM hh S T hST hInter hSrank hTrank
  obtain ⟨L,M,hform⟩ := (missingPlane_mem_iff A g k _).mp (hPlane (column_mem_colSpan A S hhS))
  obtain ⟨hAk,hBk⟩ := mul_ne_zero_iff.mp hh
  obtain ⟨⟨i,hik,hi⟩,_⟩ := minimum_no_pure_active A B hMin hAk hBk
  have hL : L≠0 := by
    intro he
    exact hi (by rw [hform,he]; simp [basisVec,hik])
  have hDense : ∀ i,A i h≠0 := by
    intro i
    by_cases hi : i=k
    · exact hi.symm ▸ hAk
    · rw [hform]
      simpa [basisVec,hi] using mul_ne_zero hL (mul_ne_zero_iff.mp (hM.2.2 i hi)).1
  have hTrace : (B*A) h h=0 := by
    by_contra ht
    obtain ⟨i,hi⟩ := (minimum_nonzero_trace_no_dense A B hMin h ht).1
    exact hDense i hi
  obtain ⟨w,hwne,hw⟩ := rank_three_has_kernel B T hTrank
  have hwP := in_plane_of_annihilating_cut A B hMin.1 S T hST hPlane w hw
  obtain ⟨c,hcw⟩ := missing_plane_kernel_line A B g h k hL hform hTrace hBk w hwP (hw h hhT)
  have hcne : c≠0 := by
    intro hz
    apply hwne
    funext i
    rw [hcw,hz,zero_mul]
    rfl
  obtain ⟨d,hd⟩ : ∃ d,evalRow B d w≠0 := by
    by_contra hn
    push_neg at hn
    apply hwne
    rw [identity_reconstruct A B hMin.1 w]
    simp [hn]
  have hdS : d∈S := by
    by_contra hn
    have hT : d∈T := by
      have hm : d∈S∪T := by rw [hST]; simp
      exact (Finset.mem_union.mp hm).resolve_left hn
    exact hd (hw d hT)
  have hdCross : (B*A) d h≠0 := by
    have he : w=(fun i=>c*A i h) := funext hcw
    rw [he,evalRow_smul,evalRow_on_col] at hd
    exact (mul_ne_zero_iff.mp hd).2
  have hhCross : (B*A) h d=0 := by
    have he := minimum_zero_trace_active_all_pair_zero A B hMin h hTrace ⟨k,hh⟩ d
    unfold pairTerm at he
    rw [hTrace,zero_mul,zero_sub,neg_eq_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hdCross
  have hdPlane := hPlane (column_mem_colSpan A S hdS)
  obtain ⟨e,hed⟩ := missing_plane_kernel_line A B g h k hL hform hTrace hBk _ hdPlane
    (by rw [evalRow_on_col]; exact hhCross)
  have hene : e≠0 := by
    intro hz
    obtain ⟨i,hi⟩ := (minimum_bilateral A B hMin).1 d
    exact hi (by rw [hed,hz,zero_mul])
  have hdTrace : (B*A) d d≠0 := by
    have hh' : (fun i=>A i d)=(fun i=>e*A i h) := funext hed
    rw [←evalRow_on_col,hh',evalRow_smul,evalRow_on_col]
    exact mul_ne_zero hene hdCross
  obtain ⟨j,hj⟩ := (minimum_nonzero_trace_no_dense A B hMin d hdTrace).1
  rw [hed] at hj
  exact mul_ne_zero hene (hDense j) hj

/-- The full missing-row case is impossible in a minimum failure.
The proof invokes the actual absent-pair rank cut and transpose duality. -/
theorem minimum_missing_donor_impossible [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) {g : J} {k : Fin 4}
    (hM : MissingDonor A B g k) : False := by
  obtain ⟨h,hh⟩ : ∃ h : J,A k h*B h k≠0 := by
    by_contra hn
    push_neg at hn
    have he : (A*B) k k=0 := Fintype.sum_eq_zero _ hn
    rw [hMin.1,Matrix.one_apply_eq] at he
    exact one_ne_zero he
  have hna : ¬∃ c : K,∀ i,A i h=c*A i g := by
    rintro ⟨c,hc⟩
    exact (mul_ne_zero_iff.mp hh).1 (by rw [hc,hM.1,mul_zero])
  have hnb : ¬∃ c : K,∀ i,B h i=c*B g i := by
    rintro ⟨c,hc⟩
    exact (mul_ne_zero_iff.mp hh).2 (by rw [hc,hM.2.1,mul_zero])
  have hAbs := missing_no_coactive (minimum_noFlag A B hMin) hM hh
  obtain ⟨S,T,hST,hInter,hS,hT,hSum⟩ := minimum_absent_pair_near_tight A B hMin g h hna hnb
    (fun f hg hh hf=>hAbs ⟨f,hf.1,hf.2,hg,hh⟩)
  by_cases h2 : (columnBlock A S).rank=2
  · exact missing_low_column_cut_impossible A B hMin hM hh S T hST hInter h2 (by omega)
  · have h3 : (columnBlock A S).rank=3 := by omega
    have hT2 : (rowBlock B T).rank=2 := by omega
    have hM' : MissingDonor B.transpose A.transpose g k :=
      ⟨hM.2.1,hM.1,fun i hi=>by simpa [mul_comm] using hM.2.2 i hi⟩
    have hh' : B.transpose k h*A.transpose h k≠0 := by simpa [mul_comm] using hh
    have hT' : (columnBlock B.transpose T).rank=2 := by
      change (rowBlock B T).transpose.rank=2
      rwa [Matrix.rank_transpose]
    have hS' : (rowBlock A.transpose S).rank=3 := by
      change (columnBlock A S).transpose.rank=3
      rwa [Matrix.rank_transpose]
    exact missing_low_column_cut_impossible B.transpose A.transpose (minimum_transpose A B hMin)
      hM' hh' T S (by simpa [Finset.union_comm] using hST)
      (by simpa [Finset.inter_comm] using hInter) hT' hS'

/-- Every trace-zero active atom in an actual minimum failure has exactly
two active rows. This excludes all O3 and O4 possibilities, including the
one missing-coordinate case. -/
theorem minimum_O_two_active [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g=0)
    (ha : ∃ i,A i g*B g i≠0) :
    ∃ r s : Fin 4,r≠s ∧ A r g*B g r≠0 ∧ A s g*B g s≠0 ∧
      (∀ i,A i g*B g i≠0→i=r∨i=s) := by
  obtain ⟨r,s,hrs,hr,hs⟩ := zero_trace_two_active A B g ht ha
  refine ⟨r,s,hrs,hr,hs,fun t ht'=>?_⟩
  by_contra hn
  push_neg at hn
  by_cases hu : ∀ i,A i g≠0∨B g i≠0
  · exact minimum_O_three_union_impossible A B hMin g ht hrs (Ne.symm hn.1) (Ne.symm hn.2)
      hr hs ht' hu
  · push_neg at hu
    obtain ⟨k,hA,hB⟩ := hu
    have hkr : k≠r := fun he=>hr (by rw [←he,hA,zero_mul])
    have hks : k≠s := fun he=>hs (by rw [←he,hA,zero_mul])
    have hkt : k≠t := fun he=>ht' (by rw [←he,hA,zero_mul])
    have hall := four_exhaust hrs hn.1 hn.2 hkr hks (Ne.symm hkt)
    have hM : MissingDonor A B g k := ⟨hA,hB,fun i hi=>by
      rcases hall i with h|h|h|h
      · exact h.symm ▸ hr
      · exact h.symm ▸ hs
      · exact h.symm ▸ ht'
      · exact False.elim (hi h)⟩
    exact minimum_missing_donor_impossible A B hMin hM

end
end SerialFour

#print axioms SerialFour.missing_low_column_cut_impossible
#print axioms SerialFour.minimum_missing_donor_impossible
#print axioms SerialFour.minimum_O_two_active
