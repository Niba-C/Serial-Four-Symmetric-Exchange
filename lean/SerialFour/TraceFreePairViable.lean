import SerialFour.CharThreeNearTight
import SerialFour.OverlapRange

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

private theorem traced_column_nonzero (A : Matrix (Fin 4) J K)
    (B : Matrix J (Fin 4) K) (g : J) (ht : (B*A) g g≠0) :
    ∃ i, A i g≠0 := by
  by_contra hn
  push_neg at hn
  apply ht
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  simp [hn i]

private theorem independent_column_minor (A : Matrix (Fin 4) J K)
    (g h : J) (hn : ∃ i, A i g≠0)
    (hInd : ¬∃ c : K, ∀ i, A i h=c*A i g) :
    ∃ r s : Fin 4, (A.submatrix (![r,s] : Fin 2 → Fin 4) ![g,h]).det≠0 := by
  obtain ⟨r,hr⟩ := hn
  by_contra hn'
  push_neg at hn'
  apply hInd
  refine ⟨A r h / A r g,fun i => ?_⟩
  have hh := hn' r i
  rw [Matrix.det_fin_two] at hh
  change A r g*A i h-A r h*A i g=0 at hh
  field_simp [hr]
  linear_combination hh

private theorem overlap_span_two (A : Matrix (Fin 4) J K)
    (S : Finset J) (g h : J) (hg : g∈S) (hh : h∈S)
    (hr : (columnBlock A S).rank=2) (hn : ∃ i,A i g≠0)
    (hInd : ¬∃ c : K,∀ i,A i h=c*A i g)
    (v : Fin 4→K) (hv : v ∈ LinearMap.range (columnBlock A S).mulVecLin) :
    ∃ a b : K,∀ i,v i=a*A i g+b*A i h := by
  obtain ⟨r,s,hm⟩ := independent_column_minor A g h hn hInd
  let gS : ↥S := ⟨g,hg⟩
  let hS : ↥S := ⟨h,hh⟩
  have hm' : ((columnBlock A S).submatrix (![r,s] : Fin 2→Fin 4) ![gS,hS]).det≠0 := hm
  exact rank_two_range_span (columnBlock A S) hr r s gS hS hm' hv

private theorem eval_column_span (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g h : J) (v : Fin 4→K) (a b : K)
    (hv : ∀ i,v i=a*A i g+b*A i h) (d : J) :
    B.mulVec v d = a*(B*A) d g + b*(B*A) d h := by
  unfold Matrix.mulVec dotProduct
  simp_rw [hv,mul_add]
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

/-- The low-column half of the trace-free traced-pair argument. In a
covering two/three rank cut, every contributor reconstructing its kernel
vector must be proportional to the traced g, a contradiction. The proof
does not assume all donors usable, or the original global no-tight cut. -/
theorem traced_zeroT_lowColumn_impossible
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A*B=1) (g h : J) (ht : (B*A) g g≠0)
    (hT : ∀ d, pairTerm (B*A) g d=0)
    (hna : ¬∃ c : K,∀ i,A i h=c*A i g)
    (S T : Finset J) (hcover : S∪T=Finset.univ)
    (hgS : g∈S) (hhS : h∈S) (hgT : g∈T)
    (hRankS : (columnBlock A S).rank=2)
    (hRankT : (rowBlock B T).rank=3) : False := by
  obtain ⟨r,hr⟩ := traced_column_nonzero A B g ht
  obtain ⟨w,hwne,hwker⟩ := rank_three_kernel (rowBlock B T) hRankT
  have hwg : B.mulVec w g=0 := by
    have hh := congrFun hwker (⟨g,hgT⟩ : ↥T)
    exact hh
  have hwU := cover_kernel_range A B hAB S T hcover w hwker
  obtain ⟨a,b,hw⟩ := overlap_span_two A S g h hgS hhS hRankS ⟨r,hr⟩ hna w hwU
  have hwg' := eval_column_span A B g h w a b hw g
  rw [hwg] at hwg'
  have hb : b≠0 := by
    intro hz
    rw [hz,zero_mul,add_zero] at hwg'
    have ha : a=0 := (mul_eq_zero.mp hwg'.symm).resolve_right ht
    apply hwne
    funext i
    simp [hw i,ha,hz]
  have hProp (d : J) (hd : B.mulVec w d≠0) :
      ∀ i,A i d=(A r d/A r g)*A i g := by
    have hdS : d∈S := by
      by_contra hn
      have he : d∈S∪T := by rw [hcover]; simp
      have hdT := (Finset.mem_union.mp he).resolve_left hn
      exact hd (congrFun hwker (⟨d,hdT⟩ : ↥T))
    have hdU : (fun i=>A i d)∈LinearMap.range (columnBlock A S).mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨⟨d,hdS⟩,rfl⟩
    obtain ⟨c,e,hde⟩ := overlap_span_two A S g h hgS hhS hRankS ⟨r,hr⟩ hna
      (fun i=>A i d) hdU
    have hgd := eval_column_span A B g h (fun i=>A i d) c e hde g
    have hdd := eval_column_span A B g h (fun i=>A i d) c e hde d
    change (B*A) g d = _ at hgd
    change (B*A) d d = _ at hdd
    have hwd := eval_column_span A B g h w a b hw d
    have htd := hT d
    rw [pairTerm,hdd,hgd] at htd
    have hz : e*(B*A) g g*(B.mulVec w d)=0 := by
      rw [hwd]
      linear_combination b*htd+e*(B*A) d g*hwg'.symm
    have he : e=0 := by
      by_contra hn
      exact mul_ne_zero (mul_ne_zero hn ht) hd hz
    intro i
    have heq : A r d=c*A r g := by simpa [he] using hde r
    have hc : A r d / A r g=c := (div_eq_iff hr).mpr heq
    rw [hc,hde i,he,zero_mul,add_zero]
  let z := ∑ d : J, B.mulVec w d*(A r d/A r g)
  have hws (i : Fin 4) : w i=z*A i g := by
    have hh := congrFun (show A.mulVec (B.mulVec w)=w from by
      rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]) i
    rw [←hh]
    change (∑ d : J,A i d*B.mulVec w d)=z*A i g
    unfold z
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : B.mulVec w d=0
    · simp [hd]
    · rw [hProp d hd i]
      ring
  have hzero : B.mulVec w g=z*(B*A) g g := by
    have hh := eval_column_span A B g h w z 0
      (fun i=>by rw [hws i,zero_mul,add_zero]) g
    simpa only [zero_mul,add_zero] using hh
  rw [hwg] at hzero
  have hz : z=0 := (mul_eq_zero.mp hzero.symm).resolve_right ht
  apply hwne
  funext i
  simp [hws i,hz]

private theorem rank_column_transpose (B : Matrix J (Fin 4) K) (S : Finset J) :
    (columnBlock B.transpose S).rank=(rowBlock B S).rank := by
  rw [show columnBlock B.transpose S=(rowBlock B S).transpose from rfl,Matrix.rank_transpose]

private theorem rank_row_transpose (A : Matrix (Fin 4) J K) (S : Finset J) :
    (rowBlock A.transpose S).rank=(columnBlock A S).rank := by
  rw [show rowBlock A.transpose S=(columnBlock A S).transpose from rfl,Matrix.rank_transpose]

/-- For a traced g with every mixed principal 2-minor zero, every donor
independent of g in both factors occurs with g in some exact full endpoint.
This uses the trace-specific covering cut, not the global tight-cut gate. -/
theorem traced_all_zeroT_pair_viable
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A*B=1) (g h : J) (ht : (B*A) g g≠0)
    (hT : ∀ d,pairTerm (B*A) g d=0)
    (hna : ¬∃ c : K,∀ i,A i h=c*A i g)
    (hnb : ¬∃ c : K,∀ i,B h i=c*B g i) :
    ∃ f : Fin 4↪J, g∈Set.range f ∧ h∈Set.range f ∧
      (A.submatrix id f).det≠0 ∧ (B.submatrix f id).det≠0 := by
  by_contra hNo
  have hNo' (f : Fin 4↪J) (hg : g∈Set.range f) (hh : h∈Set.range f) :
      ¬((A.submatrix id f).det≠0 ∧ (B.submatrix f id).det≠0) :=
    fun hw=>hNo ⟨f,hg,hh,hw.1,hw.2⟩
  obtain ⟨S,T,hcover,hinter,hS,hT',hr⟩ :=
    traced_absent_pair_near_tight A B hAB g h ht hna hnb hNo'
  have hg : g∈S∩T := by rw [hinter]; simp
  have hh : h∈S∩T := by rw [hinter]; simp
  obtain ⟨hgS,hgT⟩ := Finset.mem_inter.mp hg
  obtain ⟨hhS,hhT⟩ := Finset.mem_inter.mp hh
  have hRanks : ((columnBlock A S).rank=2 ∧ (rowBlock B T).rank=3) ∨
      ((columnBlock A S).rank=3 ∧ (rowBlock B T).rank=2) := by omega
  rcases hRanks with h1|h2
  · exact traced_zeroT_lowColumn_impossible A B hAB g h ht hT hna S T hcover
      hgS hhS hgT h1.1 h1.2
  · have hABt : B.transpose*A.transpose=1 := by
      rw [←Matrix.transpose_mul,hAB,Matrix.transpose_one]
    have htt : (A.transpose*B.transpose) g g≠0 := by
      rw [←Matrix.transpose_mul,Matrix.transpose_apply]
      exact ht
    have hTt (d : J) : pairTerm (A.transpose*B.transpose) g d=0 := by
      rw [←Matrix.transpose_mul,pairTerm]
      simpa [pairTerm,Matrix.transpose_apply,mul_comm] using hT d
    have hS2 : (columnBlock B.transpose T).rank=2 := by
      rw [rank_column_transpose]
      exact h2.2
    have hT3 : (rowBlock A.transpose S).rank=3 := by
      rw [rank_row_transpose]
      exact h2.1
    exact traced_zeroT_lowColumn_impossible B.transpose A.transpose hABt g h htt hTt hnb
      T S (by rwa [Finset.union_comm]) hgT hhT hgS hS2 hT3

end
end SerialFour
#print axioms SerialFour.traced_all_zeroT_pair_viable
