import SafeSerialFour.SafeCharFour
import SafeSerialFour.SingletonChart

open scoped BigOperators Matrix
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def cycleB (i : Fin 4) : AtomRep K :=
  Btype f1230 i (f1230 (f1230 i)) (f1230 (f1230 (f1230 i))) 1

theorem cycle_rotate :
    ∀ i : Fin 4,∃ p : Equiv.Perm (Fin 4),p 0=i ∧ ∀ r,p (f1230 r)=f1230 (p r) := by
  decide

theorem cycle_relabel_eq (p : Equiv.Perm (Fin 4)) (hp : ∀r,p (f1230 r)=f1230 (p r)) :
    relabelF f1230 p=f1230 := by
  funext r
  apply p.injective
  simp [relabelF,hp]

theorem cycle_onlyB_zero [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1230 n) (d : J)
    (mixed : pairTerm (B*A) (n 0) d≠0) : HasRep A B d (cycleB 0) := by
  obtain ⟨hx,hy,hx1,hy1,hxy⟩ := C.xy_ne
  have T := C.partner_types hMin 0 2 3 d (by decide) (by decide) (by decide) (by decide) (by decide)
    (C.partner_inactive hMin 0 d mixed) mixed
  rcases (types1230_0 A B x y d).mp T with a0|b0|c0
  · exfalso
    obtain ⟨u,T1⟩ := C.exists_type hMin 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases (types1230_1 A B x y u).mp T1 with a1|b1|c1
    · exact contradiction_of_four A B hMin (n 0) (n 1) d u (C.rep 0) (C.rep 1) a0 a1
        (cert1230_AA x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four A B hMin (n 1) (n 2) d u (C.rep 1) (C.rep 2) a0 b1
        (cert1230_AB x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four A B hMin (n 0) (n 1) d u (C.rep 0) (C.rep 1) a0 c1
        (cert1230_AC x y hx hy hx1 hy1 hxy)
  · exact b0
  · exfalso
    obtain ⟨u,T1⟩ := C.exists_type hMin 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases (types1230_1 A B x y u).mp T1 with a1|b1|c1
    · exact contradiction_of_four A B hMin (n 0) (n 1) d u (C.rep 0) (C.rep 1) c0 a1
        (cert1230_CA x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four A B hMin (n 0) (n 1) d u (C.rep 0) (C.rep 1) c0 b1
        (cert1230_CB x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four A B hMin (n 0) (n 1) d u (C.rep 0) (C.rep 1) c0 c1
        (cert1230_CC x y hx hy hx1 hy1 hxy)

theorem cycleB_unchart {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    (p : Equiv.Perm (Fin 4)) (hp : ∀r,p (f1230 r)=f1230 (p r)) {d : J}
    (H : HasRep (chartA A p (fun _=>1)) (chartB B p (fun _=>1)) d (cycleB 0)) :
    HasRep A B d (cycleB (p 0)) := by
  obtain ⟨a,b,an,bn,ae,be⟩ := H
  refine ⟨a,b,an,bn,?_,?_⟩
  · intro t
    have hh := ae (p.symm t)
    have hA : (cycleB 0 : AtomRep K).a (p.symm t)=(cycleB (p 0)).a t := by
      simp [cycleB,Btype,e,←hp,Equiv.symm_apply_eq]
    simpa [hA] using hh
  · intro t
    have hh := be (p.symm t)
    have hB : (cycleB 0 : AtomRep K).b (p.symm t)=(cycleB (p 0)).b t := by
      simp [cycleB,Btype,e,←hp,Equiv.symm_apply_eq]
    simpa [hB] using hh

theorem Chosen.cycle_onlyB [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {n : Fin 4→J}
    (C : Chosen A B z f1230 n) (hMin : MinimumFailure A B) (i : Fin 4) (d : J)
    (mixed : pairTerm (B*A) (n i) d≠0) : HasRep A B d (cycleB i) := by
  obtain ⟨p,p0,hp⟩ := cycle_rotate i
  have C' := C.relabel p
  rw [cycle_relabel_eq p hp] at C'
  obtain ⟨x,y,C'⟩ := C'.normalize
  have mixed' : pairTerm (chartB B p (fun _=>1)*chartA A p (fun _=>1)) ((n∘p) 0) d≠0 := by
    rw [chart_gram A B p _ (fun _=>one_ne_zero)]
    simpa [p0] using mixed
  have hB := cycle_onlyB_zero _ _ (chart_minimum hMin p) x y _ C' d mixed'
  rw [←p0]
  exact cycleB_unchart p hp hB

theorem Chosen.cycle_existsB [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {n : Fin 4→J}
    (C : Chosen A B z f1230 n) (hMin : MinimumFailure A B) (i : Fin 4) :
    ∃ d : J,HasRep A B d (cycleB i) := by
  obtain ⟨d,m,_⟩ := C.exists_partner hMin i
  exact ⟨d,C.cycle_onlyB hMin i d m⟩

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.Chosen.cycle_onlyB
