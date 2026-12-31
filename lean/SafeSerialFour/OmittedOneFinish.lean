import SafeSerialFour.SafeCharFour
import SafeSerialFour.OmittedGram

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Actual pair equations annihilate the retaining row's two local extras.
This calculation does not assume that the retaining donor has zero trace. -/
theorem omitted_cancel_partnerA [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (f : Fin 4 ↪ J) (r d : Fin 4) {c i j g p : Fin 3}
    (hci : c≠i) (hcj : c≠j) (hij : i≠j)
    (cg : omitA3 A f r d c g*omitB3 B f r d g c≠0)
    (inP : ∀ t,omitA3 A f r d t p*omitB3 B f r d p t=0)
    (op : A r (f (d.succAbove p))*B (f (d.succAbove p)) r≠0)
    {lmb : K} (ln : lmb≠0)
    (span : ∀ t,A r (f (d.succAbove t))=lmb*omitA3 A f r d c t)
    (aig : omitA3 A f r d i g=0) (ajg : omitA3 A f r d j g=0)
    (aip : omitA3 A f r d i p≠0) (ajp : omitA3 A f r d j p=0)
    (bpc : omitB3 B f r d p c=0) :
    omitB3 B f r d g i=0 := by
  let X := omitA3 A f r d
  let Y := omitB3 B f r d
  let G := f (d.succAbove g)
  let P := f (d.succAbove p)
  have acg : X c g≠0 := (mul_ne_zero_iff.mp cg).1
  have bp : B P r≠0 := (mul_ne_zero_iff.mp op).2
  have gg : (B*A) G G=(B G r*lmb+Y g c)*X c g := by
    rw [gram_omit_three A B f r d g g c i j hci hcj hij,span g]
    change B G r*(lmb*X c g)+(Y g c*X c g+Y g i*X i g+Y g j*X j g)=_
    rw [show X i g=0 from aig,show X j g=0 from ajg]
    ring
  have pp : (B*A) P P=B P r*(lmb*X c p) := by
    rw [trace_omit_inactive A B f r d p inP,span p]
  have gp : (B*A) G P=(B G r*lmb+Y g c)*X c p+Y g i*X i p := by
    rw [gram_omit_three A B f r d g p c i j hci hcj hij,span p]
    change B G r*(lmb*X c p)+(Y g c*X c p+Y g i*X i p+Y g j*X j p)=_
    rw [show X j p=0 from ajp]
    ring
  have pg : (B*A) P G=B P r*(lmb*X c g) := by
    rw [gram_omit_three A B f r d p g c i j hci hcj hij,span g]
    change B P r*(lmb*X c g)+(Y p c*X c g+Y p i*X i g+Y p j*X j g)=_
    rw [show Y p c=0 from bpc,show X i g=0 from aig,show X j g=0 from ajg]
    ring
  have pt : (B*A) P P≠0 := by
    rw [trace_omit_inactive A B f r d p inP]
    exact mul_ne_zero bp (mul_ne_zero_iff.mp op).1
  have pair : pairTerm (B*A) G P=0 := minimum_pair_zero_with_trace A B hMin pt ⟨r.succAbove c,cg⟩
  unfold pairTerm at pair
  rw [gg,pp,gp,pg] at pair
  by_contra nz
  have nn : Y g i*X i p*B P r*lmb*X c g≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero nz aip) bp) ln) acg
  apply nn
  linear_combination -pair

theorem minimum_two_omitted_pivot_A [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (f : Fin 4 ↪ J) (r d : Fin 4) {c i j g p q : Fin 3}
    (hci : c≠i) (hcj : c≠j) (hij : i≠j)
    (cg : omitA3 A f r d c g*omitB3 B f r d g c≠0)
    (inP : ∀ t,omitA3 A f r d t p*omitB3 B f r d p t=0)
    (inQ : ∀ t,omitA3 A f r d t q*omitB3 B f r d q t=0)
    (op : A r (f (d.succAbove p))*B (f (d.succAbove p)) r≠0)
    (oq : A r (f (d.succAbove q))*B (f (d.succAbove q)) r≠0)
    (S : OmittedPivotShape (omitA3 A f r d) (omitB3 B f r d) c i j g p q)
    {lmb : K} (ln : lmb≠0)
    (span : ∀ t,A r (f (d.succAbove t))=lmb*omitA3 A f r d c t) :
    tripleTerm (B*A) (f (d.succAbove g)) (f (d.succAbove p)) (f (d.succAbove q))=0 := by
  let X := omitA3 A f r d
  let Y := omitB3 B f r d
  let G := f (d.succAbove g)
  let P := f (d.succAbove p)
  let Q := f (d.succAbove q)
  have ap : X c p≠0 := by
    intro hp
    exact (mul_ne_zero_iff.mp op).1 (by
      rw [span p]
      change lmb*X c p=0
      rw [hp,mul_zero])
  have aq : X c q≠0 := by
    intro hq
    exact (mul_ne_zero_iff.mp oq).1 (by
      rw [span q]
      change lmb*X c q=0
      rw [hq,mul_zero])
  obtain ⟨aig,ajg,aip,ajq⟩ := S.pure_retainingA ap aq
  have bpc := (mul_eq_zero.mp (inP c)).resolve_left ap
  have bqc := (mul_eq_zero.mp (inQ c)).resolve_left aq
  have big := omitted_cancel_partnerA A B hMin f r d hci hcj hij cg inP op ln span
    aig ajg aip S.A_jp_zero bpc
  have bjg := omitted_cancel_partnerA A B hMin f r d hcj hci hij.symm cg inQ oq ln span
    ajg aig ajq S.A_iq_zero bqc
  have pureA := omitted_local_pure_away (B:=B) hci hcj hij aig ajg
  have pureB := omitted_local_pureB_away (A:=A) hcj hci hij.symm bjg big
  have bgk : B G r≠0 := by
    intro z
    obtain ⟨u,uc,bu⟩ := (minimum_no_pure_active A B hMin
      (i:=r.succAbove c) (g:=G) (mul_ne_zero_iff.mp cg).1 (mul_ne_zero_iff.mp cg).2).2
    by_cases ur : u=r
    · exact bu (ur.symm ▸ z)
    · exact bu (pureB u ur uc)
  have agk : A r G≠0 := by rw [span g]; exact mul_ne_zero ln (mul_ne_zero_iff.mp cg).1
  have gt : (B*A) G G=0 := by
    by_contra nz
    obtain ⟨h,_,opp,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin G nz
      (Fin.succAbove_ne r c) cg (mul_ne_zero agk bgk)
    obtain ⟨u,v,uv,uc,ur,vc,vr,au,_,_,_,_,_,_,_,_⟩ := opp.witness
    exact au (pureA u ur uc)
  have pg : (B*A) P G=B P r*A r G := by
    rw [gram_omit_three A B f r d p g c i j hci hcj hij]
    change B P r*A r G+(Y p c*X c g+Y p i*X i g+Y p j*X j g)=_
    rw [show Y p c=0 from bpc,show X i g=0 from aig,show X j g=0 from ajg]
    ring
  have qg : (B*A) Q G=B Q r*A r G := by
    rw [gram_omit_three A B f r d q g c i j hci hcj hij]
    change B Q r*A r G+(Y q c*X c g+Y q i*X i g+Y q j*X j g)=_
    rw [show Y q c=0 from bqc,show X i g=0 from aig,show X j g=0 from ajg]
    ring
  have npg : (B*A) P G≠0 := by rw [pg]; exact mul_ne_zero (mul_ne_zero_iff.mp op).2 agk
  have nqg : (B*A) Q G≠0 := by rw [qg]; exact mul_ne_zero (mul_ne_zero_iff.mp oq).2 agk
  have pgpair := minimum_zero_trace_active_all_pair_zero A B hMin G gt
    ⟨r.succAbove c,cg⟩ P
  have qgpair := minimum_zero_trace_active_all_pair_zero A B hMin G gt
    ⟨r.succAbove c,cg⟩ Q
  have gp0 : (B*A) G P=0 := by
    unfold pairTerm at pgpair
    rw [gt,zero_mul,zero_sub,neg_eq_zero] at pgpair
    exact (mul_eq_zero.mp pgpair).resolve_right npg
  have gq0 : (B*A) G Q=0 := by
    unfold pairTerm at qgpair
    rw [gt,zero_mul,zero_sub,neg_eq_zero] at qgpair
    exact (mul_eq_zero.mp qgpair).resolve_right nqg
  unfold tripleTerm
  change (B*A) G G*(B*A) P P*(B*A) Q Q -
    (B*A) G G*(B*A) P Q*(B*A) Q P -
    (B*A) G P*(B*A) P G*(B*A) Q Q +
    (B*A) G P*(B*A) P Q*(B*A) Q G +
    (B*A) G Q*(B*A) P G*(B*A) Q P -
    (B*A) G Q*(B*A) P P*(B*A) Q G=0
  rw [gt,gp0,gq0]
  ring

end
end SafeSerialFour
#print axioms SafeSerialFour.omitted_cancel_partnerA
#print axioms SafeSerialFour.minimum_two_omitted_pivot_A
