import SerialFour.CharThreeNoPureFinal
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33NeutralGeometry

open Matrix
namespace SerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem typeK_impossible [CharP K 3] (hMin : MinimumFailure A B)
    {g p : J} {γ : K} (h : Shape A B g γ) (hp : TypeK A B p)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (E : PairEndpoint A B g p) : False := by
  have hNo := minimum_noFlag A B hMin
  have hProp := typeK_properties A B h hp hMin.1 hNo E
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hSingle (f : Fin 4↪J) (hfA : (A.submatrix id f).det≠0)
      (hfB : (B.submatrix f id).det≠0) (hgf : g∈Set.range f)
      (i j : Fin 4) (hi : IsR B (f i)) (hj : IsR B (f j)) : f i=f j := by
    have hh := (typeK_mandatory A B hMin h hp hProp hSource f hfA hfB hgf).2
    exact (hh i hi).trans (hh j hj).symm
  have hAll (q : J) (hq : IsR B q) : A 2 q=0 := by
    have hqy := (L_R_disjoint A B h hgPair q).resolve_right hq
    have hI := R_inactive A B h hSource hq
    by_cases hu : u A q=0
    · have hEq : A 2 q=A 1 q := sub_eq_zero.mp hu
      by_cases ha1 : A 1 q=0
      · exact hEq.trans ha1
      · have ha2 : A 2 q≠0 := by rwa [hEq]
        have hb1 := (mul_eq_zero.mp (hI 1)).resolve_left ha1
        have hb2 := (mul_eq_zero.mp (hI 2)).resolve_left ha2
        have hb0 : B q 0≠0 := by simpa [IsR,X,hb1,hb2] using hq
        have ha0 := (mul_eq_zero.mp (hI 0)).resolve_right hb0
        have ha3 : A 3 q=A 1 q := by unfold y at hqy; rw [ha0,zero_sub] at hqy; linear_combination hqy
        have hb3 := (mul_eq_zero.mp (hI 3)).resolve_left (by rwa [ha3])
        have hqp : q≠p := fun he=>ha1 (he.symm ▸ hp.a1)
        have hAbs : IsEmpty (PairEndpoint A B g q) := ⟨fun F => hqp (typeK_only_viable_R A B hMin h hp hProp hSource hq F)⟩
        obtain ⟨C⟩ := RCut_exists A B hMin h hSource hq hAbs hSingle
        have hCp : C.p=p := by
          obtain ⟨i,hi⟩ := C.pf
          have hh := (typeK_mandatory A B hMin h hp hProp hSource C.f C.detA C.detB C.gf).2 i
          exact hi.symm.trans (hh (hi.symm ▸ C.pR))
        have hRank : (columnBlock A C.S).rank=2 := by
          by_contra hn
          have haR:=C.rankA
          have hbR:=C.rankB
          have hsum:=C.rankSum
          have hB : (rowBlock B C.T).rank=2 := by omega
          obtain ⟨a,b,hspan⟩ := C.lowB_span A B h hB
          have h0 := hspan 0
          have h3 := hspan 3
          rw [hCp,h.b0,hp.b0,mul_zero,add_zero] at h0
          rw [hCp,h.b3,hp.b3,hb3,mul_zero,add_zero] at h3
          exact hb0 (h0.trans h3.symm)
        obtain ⟨d,a,b,hb,hdS,hdF,hdg,hdp,hdNeu,hspan,⟨F⟩⟩ :=
          C.lowA_pick A B h hMin hSource hq hRank
        have hbx : b*A 1 q≠0 := mul_ne_zero hb ha1
        have hd0 : A 0 d=a := by simp [hspan,h.a0,ha0]
        have hd1 : A 1 d=a+b*A 1 q := by simp [hspan,h.a1]
        have hd2 : A 2 d=a+b*A 1 q := by simp [hspan,h.a2,hEq]
        have hd3 : A 3 d=b*A 1 q := by simp [hspan,h.a3,ha3]
        obtain ⟨hB3,hGeom⟩ := neutral_selected_geometry A B h F hNo hSource
          (minimum_bilateral A B hMin).2 hdNeu (by rwa [hd3])
        have hG : B d 0≠0 ∧ B d 1=0 ∧ B d 2= -B d 0 := by
          rcases hGeom with hh|hh
          · exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
          · exact False.elim (hbx (by have hh' := hh.2.2.2; rw [hd2,hd0] at hh'; linear_combination hh'))
        have ht : (B*A) d d≠0 := by
          rw [Matrix.mul_apply,Fin.sum_univ_four,hd0,hd1,hd2,hd3,hG.2.1,hG.2.2,hB3]
          simp only [zero_mul,zero_add,add_zero]
          intro he
          apply mul_ne_zero (neg_ne_zero.mpr hG.1) hbx
          linear_combination he
        obtain ⟨i,hi⟩ := (minimum_nonzero_trace_no_dense A B hMin d ht).1
        have hChoice : a=0 ∨ a+b*A 1 q=0 := by
          fin_cases i
          · exact Or.inl (hd0.symm.trans hi)
          · exact Or.inr (hd1.symm.trans hi)
          · exact Or.inr (hd2.symm.trans hi)
          · exact False.elim (hbx (hd3.symm.trans hi))
        rcases hChoice with ha|ha
        · have hdA1 : A 1 d≠0 := by simpa [hd1,ha] using hbx
          have hdA2 : A 2 d≠0 := by simpa [hd2,ha] using hbx
          have hdA3 : A 3 d≠0 := by rwa [hd3]
          have hdB2 : B d 2≠0 := by rw [hG.2.2]; exact neg_ne_zero.mpr hG.1
          have hpI : (B*A) p p=0 := by simp [Matrix.mul_apply,Fin.sum_univ_four,hp.a1,hp.a2,hp.b0,hp.b1,hp.b3]
          have hdp' : (B*A) d p≠0 := by simp [Matrix.mul_apply,Fin.sum_univ_four,hp.a1,hp.a2,hB3,hG.1,hp.a0]
          have hpd' : (B*A) p d≠0 := by simp [Matrix.mul_apply,Fin.sum_univ_four,hp.b0,hp.b1,hp.b3,hp.b2,hdA2]
          have hT : pairTerm (B*A) d p≠0 := by
            unfold pairTerm
            rw [hpI,mul_zero,zero_sub,neg_ne_zero]
            exact mul_ne_zero hdp' hpd'
          by_cases hReach : ∃ i j,(framePair A B d p).Reach i j
          · obtain ⟨r,hr⟩ := reachable_partner_pureA A B hMin ⟨2,hdA2,hdB2⟩ hT hReach
              (i:=1) (j:=2) (k:=3) (by decide) (by decide) (by decide) hdA1 hdA2 hdA3
            have hr0 : (0:Fin 4)=r := by by_contra hn; exact hp.a0 (hr 0 hn)
            exact False.elim (neg_ne_zero.mpr hp.a0 (hp.a3.symm.trans (hr 3 (by rw [←hr0]; decide))))
          · push_neg at hReach
            have hT' : (framePair A B d p).gramDet≠0 := by rw [framePair_gram]; exact hT
            have ha' : (framePair A B d p).Active 2 := Or.inl (mul_ne_zero hdA2 hdB2)
            have he := (PairData.crossing_zero_of_active_of_noReach hReach hT' ha').1
            exact False.elim (mul_ne_zero hdA2 hp.b2 he)
        · have hPar : ∃ c : K,∀ i,A i d=c*A i p := by
            refine ⟨a / A 0 p,?_⟩
            intro i
            fin_cases i <;> simp [hd0,hd1,hd2,hd3,ha,hp.a1,hp.a2,hp.a3] <;>
              field_simp [hp.a0] <;> linear_combination ha
          have hpf : p∈Set.range C.f := hCp ▸ C.pf
          have hne : p≠d := by rw [←hCp]; exact hdp.symm
          exact False.elim (full_col_no_parallel A C.f C.detA hpf hdF hne hPar)
    · have hyu : y A q-u A q≠0 := by simp [hqy,hu]
      have hBoth : Z B q=0 ∧ X B q-W B q=0 := by
        by_contra hn
        push_neg at hn
        have hB : Z B q≠0∨X B q-W B q≠0 := by
          by_cases hz : Z B q=0
          · exact Or.inr (hn hz)
          · exact Or.inl hz
        have hh := hProp.pureA q ⟨Or.inl (neg_ne_zero.mpr hu),hB⟩
        exact hh.elim hu hyu
      have hW : W B q≠0 := by rw [←sub_eq_zero.mp hBoth.2]; exact hq
      exact (mul_eq_zero.mp (hI 2)).resolve_right hW
  obtain ⟨q,hq,ha⟩ := R_reconstruct A B h hMin.1 2 (by rw [h.a2]; exact one_ne_zero)
  exact ha (hAll q hq)

#print axioms typeK_impossible

end SerialFour.Source33
