import SafeSerialFour.SafeCharFour
import SafeSerialFour.SingletonCycleTypes

open scoped BigOperators Matrix
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem arrow_center_col_zero [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    (hMin : MinimumFailure A B) {z : Fin 4→K} (zd : Function.Injective z)
    {i j : Fin 4} (ij : i≠j) {g d : J}
    (H : HasRep A B g (Arrow z i j)) (ai : A i d≠0) :
    pairTerm (B*A) g d=0 := by
  by_contra bad
  obtain ⟨r,R⟩ := center_row_partner A B hMin (H.arrow_active zd ij) bad ai
  have ex : ∀ i j k : Fin 4,∃ l : Fin 4,l≠i∧l≠j∧l≠k := by decide
  obtain ⟨l,li,lr,lj⟩ := ex i r j
  have nz := (R.gRest l li lr).1
  obtain ⟨a,b,an,bn,ae,be⟩ := H
  apply nz
  change B g l=0
  rw [be l]
  simp [Arrow,N,e,li,lj]

theorem cycle_B_witness :
    ∀ i j : Fin 4,i≠j→j≠f1230 i→∃ t : Fin 4,
      (i=f1230 t∨i=f1230 (f1230 t)) ∧
      j≠f1230 t ∧ j≠f1230 (f1230 t) ∧ j≠f1230 (f1230 (f1230 t)) := by
  decide

theorem cycle_distinct :
    ∀ t : Fin 4,f1230 t≠f1230 (f1230 t) ∧
      f1230 (f1230 (f1230 t))≠f1230 t ∧
      f1230 (f1230 (f1230 t))≠f1230 (f1230 t) := by decide

theorem Chosen.all_arrows_cycle [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {n : Fin 4→J}
    (C : Chosen A B z f1230 n) (hMin : MinimumFailure A B) (arrows : AllArrows A B z) :
    ∀ g,SafeSerialFour.IsActive A B g→∃ i,HasRep A B g (N z f1230 i) := by
  intro g act
  obtain ⟨i,j,ij,H⟩ := arrows g act
  have jeq : j=f1230 i := by
    by_contra ne
    obtain ⟨t,hi,hj1,hj2,hj3⟩ := cycle_B_witness i j ij ne
    obtain ⟨d,a,b,an,bn,ae,be⟩ := C.cycle_existsB hMin t
    let p := f1230 t
    let q := f1230 p
    let r := f1230 q
    obtain ⟨pq',rp',rq'⟩ := cycle_distinct t
    have pq : p≠q := pq'
    have rp : r≠p := rp'
    have rq : r≠q := rq'
    have afi (k : Fin 4) : A k d=a*(e p k+e q k) := by
      rw [ae k]
      simp [cycleB,Btype,p,q,one_mul]
    have bfi (k : Fin 4) : B d k=b*e r k := be k
    have ai : A i d=a := by
      rw [afi i]
      rcases hi with h|h
      · change i=p at h
        simp [h,e,pq]
      · change i=q at h
        simp [h,e,pq.symm]
    have aj : A j d=0 := by rw [afi j]; simp [e,hj1,hj2,p,q]
    have ina (k : Fin 4) : A k d*B d k=0 := by
      rw [afi k,bfi k]
      by_cases h : k=r
      · simp [h,e,rp,rq]
      · simp [e,h]
    have pure (k : Fin 4) (kr : k≠r) : B d k=0 := by rw [bfi k]; simp [e,kr]
    have beta' : beta z (B d) j=b*(z r-z j) := by
      rw [beta_pure z (B d) j r pure,bfi r]
      simp [e]
    have bt : beta z (B d) j≠0 := by
      rw [beta']
      exact mul_ne_zero bn (sub_ne_zero.mpr (fun h=>hj3 (C.zd h).symm))
    have zero := arrow_center_col_zero hMin C.zd ij H (ai ▸ an)
    obtain ⟨c,s,cn,sn,ce,se⟩ := H
    have val := rep_mixed_value z (fun _=>j) i g d c s ce se ina
    rw [zero,ai,aj,sub_zero] at val
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero cn sn)) an) bt val.symm
  exact ⟨i,by simpa [Arrow,N,jeq] using H⟩

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.Chosen.all_arrows_cycle
