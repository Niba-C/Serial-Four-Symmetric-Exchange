import SerialFour.CharThreeInverseSupportLinear
import SerialFour.PairEndpoint

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K : Type} [Field K]

private theorem reciprocal_inverse_contradicts_zero_pair
    (C M : Matrix (Fin 4) (Fin 4) K) (hMC : M*C=1)
    (g i j : Fin 4) (hig : i≠g) (hjg : j≠g) (hij : i≠j)
    (ht : C g g≠0) (hT : ∀ d,pairTerm C g d=0)
    (hii : M i i=0) (hjj : M j j=0)
    (hij' : M i j≠0) (hji' : M j i≠0) : False := by
  obtain ⟨h,hgh,hih,hjh⟩ := PairData.exists_fourth g i j
    (Ne.symm hig) (Ne.symm hjg) hij
  obtain ⟨e,he0,he1,he2,he3⟩ := PairData.exists_perm_four g h i j
    hgh (Ne.symm hig) (Ne.symm hjg) (Ne.symm hih) (Ne.symm hjh) hij
  have sum4 (u : Fin 4→K) : (∑ k : Fin 4,u k)=u g+u h+u i+u j := by
    calc
      _ = ∑ k : Fin 4,u (e k) := (Fintype.sum_equiv e (fun k=>u (e k)) u (fun _=>rfl)).symm
      _ = _ := by rw [Fin.sum_univ_four,he0,he1,he2,he3]
  let v : Fin 4→K := fun k=>if k=g then -C g h else if k=h then C g g else 0
  let w := C.mulVec v
  have hvg : v g= -C g h := by simp [v]
  have hvh : v h=C g g := by simp [v,hgh.symm]
  have hvi : v i=0 := by simp [v,hig,hih]
  have hvj : v j=0 := by simp [v,hjg,hjh]
  have hw (k : Fin 4) : w k=C k g*(-C g h)+C k h*C g g := by
    change (∑ a : Fin 4,C k a*v a)=_
    rw [sum4,hvg,hvh,hvi,hvj,mul_zero,mul_zero,add_zero,add_zero]
  have hwg : w g=0 := by rw [hw];ring
  have hwh : w h=0 := by
    rw [hw]
    have he := hT h
    unfold pairTerm at he
    linear_combination he
  have hMw : M.mulVec w=v := by
    change M.mulVec (C.mulVec v)=v
    rw [Matrix.mulVec_mulVec,hMC,Matrix.one_mulVec]
  have hwj : w j=0 := by
    have hh := congrFun hMw i
    change (∑ k : Fin 4,M i k*w k)=v i at hh
    rw [sum4,hwg,hwh,hii,hvi] at hh
    simp only [mul_zero,zero_mul,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left hij'
  have hwi : w i=0 := by
    have hh := congrFun hMw j
    change (∑ k : Fin 4,M j k*w k)=v j at hh
    rw [sum4,hwg,hwh,hjj,hvj] at hh
    simp only [mul_zero,zero_mul,zero_add,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hji'
  have hw0 : w=0 := by
    funext k
    obtain ⟨r,rfl⟩ := e.surjective k
    fin_cases r
    · simpa [he0] using hwg
    · simpa [he1] using hwh
    · simpa [he2] using hwi
    · simpa [he3] using hwj
  have hv0 : v=0 := by
    rw [hw0,Matrix.mulVec_zero] at hMw
    exact hMw.symm
  have hvh0 := congrFun hv0 h
  change v h=0 at hvh0
  rw [hvh] at hvh0
  exact ht hvh0

/-- Dense-union inverse contradiction. The proof uses an explicit kernel
vector on the two complementary donor labels, avoiding a separate Jacobi
principal cofactor identity. All hypotheses are literal matrices/entries. -/
theorem traced_dense_inverse_impossible
    (X Y : Matrix (Fin 4) (Fin 4) K) (hX : X.det≠0) (hY : Y.det≠0)
    (g : Fin 4) (ht : (Y*X) g g≠0) (hT : ∀ d,pairTerm (Y*X) g d=0)
    (hA : 3≤(support₄ (fun i=>X i g)).card)
    (hB : ∀ i,Y g i≠0)
    (hDis : ∀ j : Fin 4,j≠g→∀ i,X⁻¹ j i*Y⁻¹ i j=0) : False := by
  obtain ⟨i,j,hig,hjg,hij,hi,hj⟩ :=
    reciprocal_inverse_entries_from_sparse X Y hX hY g hA hB hDis
  have hMC : (X⁻¹*Y⁻¹)*(Y*X)=1 := by
    rw [Matrix.mul_assoc,←Matrix.mul_assoc Y⁻¹ Y X,
      Matrix.nonsing_inv_mul Y (isUnit_iff_ne_zero.mpr hY),Matrix.one_mul,
      Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX)]
  have hDiag (d : Fin 4) (hd : d≠g) : (X⁻¹*Y⁻¹) d d=0 := by
    rw [Matrix.mul_apply]
    exact Fintype.sum_eq_zero _ (fun k=>hDis d hd k)
  exact reciprocal_inverse_contradicts_zero_pair (Y*X) (X⁻¹*Y⁻¹) hMC
    g i j hig hjg hij ht hT (hDiag i hig) (hDiag j hjg) hi hj

end
end SerialFour
#print axioms SerialFour.traced_dense_inverse_impossible
