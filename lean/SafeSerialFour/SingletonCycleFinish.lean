import SafeSerialFour.SafeCharFour
import SafeSerialFour.SingletonCycleNeutral

open scoped BigOperators Matrix
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem cycle_entry_active {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {i : Fin 4} {d : J} (H : HasRep A B d (N z f1230 i)) :
    (z 2-z 3)*(A 0 d*B d 3)+(z 0-z 3)*(A 2 d*B d 2)=0 := by
  obtain ⟨a,b,an,bn,ae,be⟩ := H
  rw [ae 0,be 3,ae 2,be 2]
  fin_cases i <;> norm_num [N,e,f1230] <;> ring

theorem cycle_entry_B {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {i : Fin 4} {d : J} (H : HasRep A B d (cycleB i)) :
    (z 2-z 3)*(A 0 d*B d 3)+(z 0-z 3)*(A 2 d*B d 2)=0 := by
  obtain ⟨a,b,an,bn,ae,be⟩ := H
  rw [ae 0,be 3,ae 2,be 2]
  fin_cases i <;> norm_num [cycleB,Btype,e,f1230]

theorem Chosen.exists_cycle_neutral_zero [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {n : Fin 4→J}
    (C : Chosen A B z f1230 n) (hMin : MinimumFailure A B) (arrows : AllArrows A B z) :
    ∃ d, (∀i,A i d*B d i=0) ∧ Neutral A B n d ∧ A 0 d≠0 := by
  by_contra hn
  have eq (d : J) : (z 2-z 3)*(A 0 d*B d 3)+(z 0-z 3)*(A 2 d*B d 2)=0 := by
    by_cases act : SafeSerialFour.IsActive A B d
    · obtain ⟨i,H⟩ := C.all_arrows_cycle hMin arrows d act
      exact cycle_entry_active H
    · have ina (i : Fin 4) : A i d*B d i=0 := by
        by_contra nz
        exact act ⟨i,(mul_ne_zero_iff.mp nz).1,(mul_ne_zero_iff.mp nz).2⟩
      by_cases neu : Neutral A B n d
      · have a0 : A 0 d=0 := by
          by_contra nz
          exact hn ⟨d,ina,neu,nz⟩
        rw [a0,ina 2]
        ring
      · unfold Neutral at neu
        push_neg at neu
        obtain ⟨i,m⟩ := neu
        exact cycle_entry_B (C.cycle_onlyB hMin i d m)
  have s : (∑ d : J, ((z 2-z 3)*(A 0 d*B d 3)+(z 0-z 3)*(A 2 d*B d 2)))=0 := by
    apply Finset.sum_eq_zero
    intro d _
    exact eq d
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at s
  change (z 2-z 3)*(A*B) 0 3+(z 0-z 3)*(A*B) 2 2=0 at s
  rw [hMin.1] at s
  have h : z 0-z 3=0 := by simpa using s
  exact (by decide : (0:Fin 4)≠3) (C.zd (sub_eq_zero.mp h))

def neutralAtom (b : Fin 4→K) : AtomRep K := ⟨e 0,b⟩

theorem cert_cycle_neutral (x y : K) (b : Fin 4→K) [SafeCharFour K]
    (hx1 : x-1≠0) (hxy : x-y≠0) (b3 : b 3≠0) :
    SerialFlag (normA ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,cycleB 1,neutralAtom b])
      (normB ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,cycleB 1,neutralAtom b]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,cycleB 1,neutralAtom b]
  apply certificate_of_tests v (r:=0) (s:=1) (t:=2) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 0 = (-1:K) by
      rw [oneA]
      norm_num [v,normA,normB,N,cycleB,Btype,neutralAtom,e,zxy,f1230,Matrix.submatrix_apply] <;> ring] <;>
      simp [hx1,hxrev,hxy,b3,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 0 = (1:K) by
      rw [oneB]
      norm_num [v,normA,normB,N,cycleB,Btype,neutralAtom,e,zxy,f1230,Matrix.submatrix_apply] <;> ring] <;>
      simp [hx1,hxrev,hxy,b3,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 0 1 = (x-1) by
      rw [twoA, Matrix.det_fin_two]
      norm_num [v,normA,normB,N,cycleB,Btype,neutralAtom,e,zxy,f1230,Matrix.submatrix_apply] <;> ring] <;>
      simp [hx1,hxrev,hxy,b3,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 0 1 = (1:K) by
      rw [twoB, Matrix.det_fin_two]
      norm_num [v,normA,normB,N,cycleB,Btype,neutralAtom,e,zxy,f1230,Matrix.submatrix_apply] <;> ring] <;>
      simp [hx1,hxrev,hxy,b3,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 0 1 2 = (x-1) by
      rw [threeA, Matrix.det_fin_three]
      norm_num [v,normA,normB,N,cycleB,Btype,neutralAtom,e,zxy,f1230,Matrix.submatrix_apply] <;> ring] <;>
      simp [hx1,hxrev,hxy,b3,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 0 1 2 = (1:K) by
      rw [threeB, Matrix.det_fin_three]
      norm_num [v,normA,normB,N,cycleB,Btype,neutralAtom,e,zxy,f1230,Matrix.submatrix_apply] <;> ring] <;>
      simp [hx1,hxrev,hxy,b3,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 0 1 2 3 = (-(x-1)*(x-y)) by
      rw [fourA, det_four]
      norm_num [v,normA,normB,N,cycleB,Btype,neutralAtom,e,zxy,f1230,Matrix.submatrix_apply] <;> ring] <;>
      simp [hx1,hxrev,hxy,b3,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 0 1 2 3 = (b 3) by
      rw [fourB, det_four]
      norm_num [v,normA,normB,N,cycleB,Btype,neutralAtom,e,zxy,f1230,Matrix.submatrix_apply] <;> ring] <;>
      simp [hx1,hxrev,hxy,b3,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

theorem singleton1230_impossible [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1230 n)
    (arrows : AllArrows A B (zxy x y)) : False := by
  obtain ⟨d,ina,neu,a0⟩ := C.exists_cycle_neutral_zero hMin arrows
  obtain ⟨pa,nb⟩ := C.neutral_pure_zero hMin d ina neu a0
  have rep : HasRep A B d (neutralAtom (B d)) :=
    ⟨A 0 d,1,a0,one_ne_zero,pure_vec (fun t=>A t d) 0 pa,fun t=>by simp [neutralAtom]⟩
  obtain ⟨u,bu⟩ := C.cycle_existsB hMin 1
  obtain ⟨_,_,hx1,_,hxy⟩ := C.xy_ne
  exact contradiction_of_four A B hMin (n 0) (n 1) u d (C.rep 0) (C.rep 1) bu rep
    (cert_cycle_neutral x y (B d) hx1 hxy (nb 3 (by decide)))

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.Chosen.exists_cycle_neutral_zero
#print axioms SafeSerialFour.FinalCert.singleton1230_impossible
