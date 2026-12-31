import SerialFour.ActiveFourCert
import SerialFour.ActiveFourConditions

open Matrix SerialFour.ActiveFourCert SerialFour.ActiveFourShape SerialFour.ActiveFourMasks SerialFour.ActiveFourPrefix
open scoped BigOperators
namespace SerialFour.CharThree
noncomputable section
open Classical
variable {K J:Type} [Field K] [Fintype J] [DecidableEq J]

/-- Sort exactly four actual ground positions by a natural key, without
losing duplicate support types (positions remain distinct). -/
theorem four_sort_support (w:Fin 4 → Nat) :
    ∃ e:Equiv.Perm (Fin 4), w (e 0)≤w (e 1) ∧ w (e 1)≤w (e 2) ∧ w (e 2)≤w (e 3) := by
  let S:Finset (Fin 4):=Finset.univ
  obtain ⟨a,ha,hminA⟩ := Finset.exists_min_image S w ⟨0,Finset.mem_univ _⟩
  let T:=S.erase a
  have hT:T.card=3:=by simp [T,S]
  obtain ⟨b,hb,hminB⟩ := Finset.exists_min_image T w (Finset.card_pos.mp (by omega))
  let R:=T.erase b
  have hR:R.card=2:=by simp [R,Finset.card_erase_of_mem hb,hT]
  obtain ⟨c,hc,hminC⟩ := Finset.exists_min_image R w (Finset.card_pos.mp (by omega))
  let Q:=R.erase c
  have hQ:Q.card=1:=by simp [Q,Finset.card_erase_of_mem hc,hR]
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<Q.card by omega)
  have hb':b≠a:=(Finset.mem_erase.mp hb).1
  have hc':c≠b:=(Finset.mem_erase.mp hc).1
  have hd':d≠c:=(Finset.mem_erase.mp hd).1
  have hcT:c∈T:=(Finset.mem_erase.mp hc).2
  have hdR:d∈R:=(Finset.mem_erase.mp hd).2
  have hdT:d∈T:=(Finset.mem_erase.mp hdR).2
  have hca:c≠a:=(Finset.mem_erase.mp hcT).1
  have hda:d≠a:=(Finset.mem_erase.mp hdT).1
  have hdb:d≠b:=(Finset.mem_erase.mp hdR).1
  obtain ⟨e,e0,e1,e2,e3⟩:=PairData.exists_perm_four a b c d hb'.symm hca.symm hda.symm hc'.symm hdb.symm hd'.symm
  refine ⟨e,?_⟩
  rw [e0,e1,e2,e3]
  exact ⟨hminA b (Finset.mem_erase.mp hb).2,hminB c hcT,hminC d hdR⟩

/-- No actual support frame with the three checked row-type alternatives
and all actual classification/matching conditions can exist. -/
theorem no_actual_rows_support (X Y V U:Mat4 K) (hx:X*V=1) (hy:U*Y=1)
    (n:Nat) (hn:n≤2) (hRows:∀ i,actualRow X Y V U i∈rows n)
    (H:Conditions n (actualRow X Y V U)) : False := by
  let R:=actualRow X Y V U
  obtain ⟨e,h01,h12,h23⟩ := four_sort_support (fun i=>key (R i))
  have ne (i j:Fin 4) (hne:i≠j):e i≠e j:=e.injective.ne hne
  have h1:=prefixOK_actual H [e 0] (by simp)
  have h2:=prefixOK_actual H [e 0,e 1] (by simp [ne 0 1 (by decide)])
  have h3:=prefixOK_actual H [e 0,e 1,e 2] (by
    simp [ne 0 1 (by decide),ne 0 2 (by decide),ne 1 2 (by decide)])
  have h4:=prefixOK_actual H [e 0,e 1,e 2,e 3] (by
    simp [ne 0 1 (by decide),ne 0 2 (by decide),ne 0 3 (by decide),
      ne 1 2 (by decide),ne 1 3 (by decide),ne 2 3 (by decide)])
  exact no_rows n hn (R (e 0)) (R (e 1)) (R (e 2)) (R (e 3))
    (hRows _) (hRows _) (hRows _) (hRows _) (mask_lt16 _)
    h01 h12 h23
    (actual_compatible X Y V U hx hy _ _ (ne 0 1 (by decide)))
    (actual_compatible X Y V U hx hy _ _ (ne 0 2 (by decide)))
    (actual_compatible X Y V U hx hy _ _ (ne 0 3 (by decide)))
    (actual_compatible X Y V U hx hy _ _ (ne 1 2 (by decide)))
    (actual_compatible X Y V U hx hy _ _ (ne 1 3 (by decide)))
    (actual_compatible X Y V U hx hy _ _ (ne 2 3 (by decide)))
    h1 h2 h3 h4


/-- The four-active principal-minor gate, conditional only on the actual
previously-established triple determinant gate. The remaining proof
uses the exact finite certificate derived from actual field supports. -/
theorem active_four_det_zero_of_conditions (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hPair : ∀ g h, IsActive A B g → IsActive A B h → pairTerm (B*A) g h = 0)
    (hConditions : ∀ (g : Fin 4 ↪ J), (A.submatrix id g).det ≠ 0 → (B.submatrix g id).det ≠ 0 →
      ∀ n : Nat, (∀ j : Fin 4, j.val < n ↔ (B*A) (g j) (g j) ≠ 0) →
      (∀ j, IsActive A B (g j)) → Conditions n (actualRow (A.submatrix id g) (B.submatrix g id)
        (A.submatrix id g)⁻¹ (B.submatrix g id)⁻¹))
    (hTriple:∀ g h p,IsActive A B g → IsActive A B h → IsActive A B p→
      tripleTerm (B*A) g h p=0)
    (f:Fin 4↪J) (hActive:∀ i,IsActive A B (f i)) :
    ((B*A).submatrix f f).det=0 := by
  by_contra hdet
  let P:=B*A
  let C:Mat4 K:=P.submatrix f f
  have hCP:∀ i j,pairTerm C i j=0 := by
    intro i j
    simpa [C,P,pairTerm] using hPair (f i) (f j) (hActive i) (hActive j)
  have hCT:∀ i j k,tripleTerm C i j k=0 := by
    intro i j k
    simpa [C,P,tripleTerm] using hTriple (f i) (f j) (f k) (hActive i) (hActive j) (hActive k)
  obtain ⟨e,hShape⟩:=canonical C hdet hCP hCT
  let g:Fin 4↪J:=e.toEmbedding.trans f
  let X:=A.submatrix id g
  let Y:=B.submatrix g id
  let V:=X⁻¹
  let U:=Y⁻¹
  let D:Mat4 K:=P.submatrix g g
  have hD:D=C.submatrix e e:=by ext i j; rfl
  have hDdet:D.det≠0:=by
    rw [hD,Matrix.det_submatrix_equiv_self e C]
    exact hdet
  have hMul:Y*X=D:=by
    ext i j
    simp [Y,X,D,P,Matrix.mul_apply,Matrix.submatrix_apply]
  have hABdet:Y.det*X.det≠0:=by
    rw [←Matrix.det_mul,hMul]
    exact hDdet
  have hA:= (mul_ne_zero_iff.mp hABdet).2
  have hB:= (mul_ne_zero_iff.mp hABdet).1
  have hx:X*V=1:=Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA)
  have hy:U*Y=1:=Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)
  have hYD:Y=D*V:=by rw [←hMul,Matrix.mul_assoc,hx,Matrix.mul_one]
  have hXD:X=U*D:=by rw [←hMul,←Matrix.mul_assoc,hy,Matrix.one_mul]
  have hAg:∀ i,IsActive A B (g i):=fun i=>hActive (e i)
  rcases hShape with ⟨t,p,q,r,s,hp,hq,hr,hs,hmat⟩|⟨t,a,b,u,c,z,d,ht,ha,hb,hu,hc,hz,hd,hab,hmat⟩
  · have hM:D=cycleMatrix t p q r s:=hD.trans hmat
    have hTr (j:Fin 4) : j.val<(if t=0 then 0 else 1)↔P (g j) (g j)≠0 := by
      change _↔D j j≠0
      rw [hM]
      by_cases ht:t=0 <;> fin_cases j <;> simp [cycleMatrix,ht]
    have hCond:=hConditions g hA hB _ hTr hAg
    have hRows (i:Fin 4):actualRow X Y V U i∈rows (if t=0 then 0 else 1):=
      cycle_actual_rows X Y V U hx hy hp hq hr hs (by rwa [←hM]) (by rwa [←hM]) i
    apply no_actual_rows_support X Y V U hx hy _ _ hRows hCond
    split <;> omega
  · have hM:D=twoMatrix t a b u c z d:=hD.trans hmat
    have hTr (j:Fin 4) : j.val<2↔P (g j) (g j)≠0 := by
      change _↔D j j≠0
      rw [hM]
      fin_cases j <;> simp [twoMatrix,ht,hu]
    have hCond:=hConditions g hA hB 2 hTr hAg
    have hRows (i:Fin 4):actualRow X Y V U i∈rows 2:=
      two_actual_rows X Y V U hx hy ht ha hb hu hc hz hd hab
        (by rwa [←hM]) (by rwa [←hM]) i
    exact no_actual_rows_support X Y V U hx hy 2 (by decide) hRows hCond


#print axioms no_actual_rows_support
#print axioms active_four_det_zero_of_conditions
end
end SerialFour.CharThree
