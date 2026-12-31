import SafeSerialFour.SingletonThreeFunctions
import SafeSerialFour.Singleton1000
import SafeSerialFour.RowChart
import SafeSerialFour.FinalRadical

open scoped BigOperators Matrix
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def Arrow (z : Fin 4→K) (i j : Fin 4) : AtomRep K := N z (fun _=>j) i

def AllArrows (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (z : Fin 4→K) : Prop :=
  ∀ d,SafeSerialFour.IsActive A B d→∃ i j : Fin 4,i≠j ∧ HasRep A B d (Arrow z i j)

theorem HasRep.arrow_active {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} (zd : Function.Injective z) {i j : Fin 4} (ij : i≠j) {d : J}
    (H : HasRep A B d (Arrow z i j)) : A i d*B d i≠0 := by
  obtain ⟨a,b,an,bn,ae,be⟩ := H
  rw [ae i,be i]
  simpa [Arrow,N,e,ij,mul_ne_zero_iff,an,bn] using
    sub_ne_zero.mpr (fun h=>ij (zd h))

theorem chart_minimum {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    (hMin : MinimumFailure A B) (p : Equiv.Perm (Fin 4)) :
    MinimumFailure (chartA A p (fun _=>1)) (chartB B p (fun _=>1)) := by
  refine ⟨chart_identity A B hMin.1 p _ (fun _=>one_ne_zero),?_,hMin.2.2⟩
  exact fun h=>hMin.2.1 (chartFlag_lifts A B p _ h)

def relabelF (f : Fin 4→Fin 4) (p : Equiv.Perm (Fin 4)) : Fin 4→Fin 4 :=
  fun i=>p.symm (f (p i))

theorem Chosen.relabel {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (p : Equiv.Perm (Fin 4)) :
    Chosen (chartA A p (fun _=>1)) (chartB B p (fun _=>1))
      (z∘p) (relabelF f p) (n∘p) := by
  refine ⟨C.zd.comp p.injective,?_,?_⟩
  · intro i eq
    apply C.fl (p i)
    simpa [relabelF] using congrArg p eq
  · intro i
    obtain ⟨a,b,an,bn,ae,be⟩ := C.rep (p i)
    refine ⟨a,b,an,bn,?_,?_⟩
    · intro t
      simpa [N,relabelF] using ae (p t)
    · intro t
      simpa [N,e,relabelF,Equiv.apply_eq_iff_eq,Equiv.eq_symm_apply] using be (p t)

def affineZ (z : Fin 4→K) (a b : K) : Fin 4→K := fun i=>a+b*z i

theorem Chosen.affine {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (a b : K) (bn : b≠0) :
    Chosen A B (affineZ z a b) f n := by
  refine ⟨fun i j h=>C.zd (mul_left_cancel₀ bn (add_left_cancel h)),C.fl,?_⟩
  intro i
  obtain ⟨c,d,cn,dn,ce,de⟩ := C.rep i
  refine ⟨c/b,d,div_ne_zero cn bn,dn,?_,de⟩
  intro t
  rw [ce t]
  change c*(z t-z (f i))=(c/b)*(a+b*z t-(a+b*z (f i)))
  field_simp [bn]
  ring

theorem normalize_zxy (z : Fin 4→K) (zd : Function.Injective z) :
    ∃ a b x y : K,b≠0 ∧ affineZ z a b=zxy x y := by
  let c := z 1-z 0
  have cn : c≠0 := sub_ne_zero.mpr (fun h=>(by decide : (1:Fin 4)≠0) (zd h))
  refine ⟨-z 0/c,c⁻¹,(-z 0/c)+c⁻¹*z 2,(-z 0/c)+c⁻¹*z 3,inv_ne_zero cn,?_⟩
  funext i
  fin_cases i
  · change -z 0/c+c⁻¹*z 0=0
    field_simp [cn]
    ring
  · change -z 0/c+c⁻¹*z 1=1
    field_simp [cn]
    dsimp [c]
    ring
  · rfl
  · rfl

theorem Chosen.normalize {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J} (C : Chosen A B z f n) :
    ∃ x y : K,Chosen A B (zxy x y) f n := by
  obtain ⟨a,b,x,y,bn,eq⟩ := normalize_zxy z C.zd
  exact ⟨x,y,eq ▸ C.affine a b bn⟩

theorem HasRep.relabel_arrow {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {i j : Fin 4} {d : J} (H : HasRep A B d (Arrow z i j))
    (p : Equiv.Perm (Fin 4)) :
    HasRep (chartA A p (fun _=>1)) (chartB B p (fun _=>1)) d
      (Arrow (z∘p) (p.symm i) (p.symm j)) := by
  obtain ⟨a,b,an,bn,ae,be⟩ := H
  refine ⟨a,b,an,bn,?_,?_⟩
  · intro t
    simpa [Arrow,N] using ae (p t)
  · intro t
    simpa [Arrow,N,e,Equiv.eq_symm_apply] using be (p t)

theorem AllArrows.relabel {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} (H : AllArrows A B z) (p : Equiv.Perm (Fin 4)) :
    AllArrows (chartA A p (fun _=>1)) (chartB B p (fun _=>1)) (z∘p) := by
  intro d hd
  obtain ⟨r,har,hbr⟩ := hd
  have act : SafeSerialFour.IsActive A B d := ⟨p r,by simpa using har,by simpa using hbr⟩
  obtain ⟨i,j,ij,h⟩ := H d act
  exact ⟨p.symm i,p.symm j,p.symm.injective.ne ij,h.relabel_arrow p⟩

theorem AllArrows.affine {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} (H : AllArrows A B z) (a b : K) (bn : b≠0) :
    AllArrows A B (affineZ z a b) := by
  intro g hg
  obtain ⟨i,j,ij,c,d,cn,dn,ce,de⟩ := H g hg
  refine ⟨i,j,ij,c/b,d,div_ne_zero cn bn,dn,?_,de⟩
  intro t
  rw [ce t]
  change c*(z t-z j)=(c/b)*(a+b*z t-(a+b*z j))
  field_simp [bn]
  ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem function_six_types :
    ∀ f : Fin 4→Fin 4,(∀ i,f i≠i)→∃ p : Equiv.Perm (Fin 4),
      relabelF f p=f1230 ∨ relabelF f p=f1200 ∨ relabelF f p=f1000 ∨
      relabelF f p=f1001 ∨ relabelF f p=f1002 ∨ relabelF f p=f1032 := by
  decide

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.function_six_types
