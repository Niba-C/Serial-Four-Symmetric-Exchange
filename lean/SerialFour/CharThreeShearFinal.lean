import SerialFour.CharThreeShearSix

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

def shear (A : Matrix (Fin 3) J K) (p q : K) : Matrix (Fin 3) J K :=
  fun i d => A i d + (if i=1 then p else if i=2 then q else 0)*A 0 d

@[simp] theorem shear_zero (A : Matrix (Fin 3) J K) (p q : K) (d : J) :
    shear A p q 0 d=A 0 d := by simp [shear]
@[simp] theorem shear_one (A : Matrix (Fin 3) J K) (p q : K) (d : J) :
    shear A p q 1 d=A 1 d+p*A 0 d := by simp [shear]
@[simp] theorem shear_two (A : Matrix (Fin 3) J K) (p q : K) (d : J) :
    shear A p q 2 d=A 2 d+q*A 0 d := by simp [shear]

theorem shear_mul (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K) (p q : K)
    : shear A p q * B = shear (A*B) p q := by
  ext i j
  simp [shear,Matrix.mul_apply,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem shear_cancel (A : Matrix (Fin 3) J K) (p q : K) :
    shear (shear A (-p) (-q)) p q=A := by
  ext i d
  fin_cases i <;> simp <;> ring

theorem shear_pivot0 (A : Matrix (Fin 3) J K) (p q : K) (g : J) (ha : A 0 g≠0) :
    pivotA (shear A p q) 0 g = pivotA A 0 g := by
  ext j d
  fin_cases j
  · change shear A p q 1 d - (shear A p q 1 g/shear A p q 0 g)*shear A p q 0 d =
      A 1 d-(A 1 g/A 0 g)*A 0 d
    simp only [shear_one,shear_zero]
    field_simp [ha] <;> ring
  · change shear A p q 2 d - (shear A p q 2 g/shear A p q 0 g)*shear A p q 0 d =
      A 2 d-(A 2 g/A 0 g)*A 0 d
    simp only [shear_two,shear_zero]
    field_simp [ha] <;> ring

/-- A literal full three-label endpoint and reached pair give a serial
triple, with the indicated first pivot. -/
theorem serial3_of_reached (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (i : Fin 3) (j : Fin 2) (g h l : J) (ha : A i g≠0) (hb : B g i≠0)
    (hA : A i g*A (i.succAbove j) h-A i h*A (i.succAbove j) g≠0)
    (hB : B g i*B h (i.succAbove j)-B h i*B g (i.succAbove j)≠0)
    (hC : Compatible3 A B g h l) : Serial3 A B := by
  refine ⟨i,g,ha,hb,h,l,compatible_pivot A B ha hb hC,j,?_,?_⟩
  · intro hz
    apply hA
    unfold pivotA at hz
    field_simp [ha] at hz
    linear_combination hz
  · intro hz
    apply hB
    unfold pivotB at hz
    field_simp [hb] at hz
    linear_combination hz

namespace ZeroStart
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K} (H : ZeroStart A B)
include H

theorem flag_ACF (x v y w p q : K) {a c f : J}
    (hxy : x*y=-1) (hvw : v*w=-1)
    (ha : shapeA A B x v y w a) (hc : shapeC A B x v y w c)
    (hf : pureF A B f) (hp : x+p≠0) :
    Serial3 (shear A p q) B := by
  have hyn : y≠0 := by intro hz; rw [hz,mul_zero] at hxy; exact (neg_ne_zero.mpr one_ne_zero) hxy.symm
  have hvn : v≠0 := by intro hz; rw [hz,zero_mul] at hvw; exact (neg_ne_zero.mpr one_ne_zero) hvw.symm
  have hwn : w≠0 := by intro hz; rw [hz,mul_zero] at hvw; exact (neg_ne_zero.mpr one_ne_zero) hvw.symm
  obtain ⟨ha1,ha2,hba1,hba2⟩ := H.actual_entries ha.1
  obtain ⟨hc1,hc2,hbc1,hbc2⟩ := H.actual_entries hc.1
  rw [ha.2.1] at ha1
  rw [ha.2.2.1,zero_mul] at ha2
  rw [ha.2.2.2.1] at hba1
  rw [ha.2.2.2.2] at hba2
  rw [hc.2.1] at hc1
  rw [hc.2.2.1] at hc2
  rw [hc.2.2.2.1,zero_mul] at hbc1
  rw [hc.2.2.2.2] at hbc2
  have hA1 : shear A p q 1 a ≠ 0 := by
    rw [shear_one,ha1,←add_mul]
    exact mul_ne_zero hp ha.1.1
  have hB1 : B a 1≠0 := by rw [hba1]; exact mul_ne_zero hyn ha.1.2
  have hPA : shear A p q 1 a*shear A p q 2 c -
      shear A p q 1 c*shear A p q 2 a=(x+p)*A 0 a*A 0 c*v := by
    simp [ha1,ha2,hc1,hc2] <;> ring
  have hPB : B a 1*B c 2-B c 1*B a 2=y*w*B a 0*B c 0 := by
    rw [hba1,hbc2,hbc1,zero_mul,sub_zero]
    ring
  have hFA : detA3 (shear A p q) a c f= -(A 0 a*A 0 c*A 1 f*v) := by
    rw [detA3_formula]
    simp [ha1,ha2,hc1,hc2,hf.1,hf.2.2.1] <;> ring
  have hFB : detB3 B a c f= -(y*B a 0*B c 0*B f 2) := by
    rw [detB3_formula,hba1,hba2,hbc1,hbc2,hf.2.2.2.1,hf.2.2.2.2.1]
    ring
  apply serial3_of_reached (shear A p q) B 1 1 a c f hA1 hB1
  · change shear A p q 1 a*shear A p q 2 c -
      shear A p q 1 c*shear A p q 2 a ≠ 0
    rw [hPA]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hp ha.1.1) hc.1.1) hvn
  · change B a 1*B c 2-B c 1*B a 2 ≠ 0
    rw [hPB]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hyn hwn) ha.1.2) hc.1.2
  · refine ⟨?_,?_⟩
    · rw [hFA]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero ha.1.1 hc.1.1) hf.2.1) hvn)
    · rw [hFB]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hyn ha.1.2) hc.1.2) hf.2.2.2.2.2)

theorem flag_DBE (x v y w p q : K) {d b e : J}
    (hxy : x*y=-1) (hvw : v*w=-1)
    (hd : shapeD A B x v y w d) (hb : shapeB A B x v y w b)
    (he : pureE A B e) (hq : v+q≠0) :
    Serial3 (shear A p q) B := by
  have hxn : x≠0 := by intro hz; rw [hz,zero_mul] at hxy; exact (neg_ne_zero.mpr one_ne_zero) hxy.symm
  have hyn : y≠0 := by intro hz; rw [hz,mul_zero] at hxy; exact (neg_ne_zero.mpr one_ne_zero) hxy.symm
  have hwn : w≠0 := by intro hz; rw [hz,mul_zero] at hvw; exact (neg_ne_zero.mpr one_ne_zero) hvw.symm
  obtain ⟨hd1,hd2,hbd1,hbd2⟩ := H.actual_entries hd.1
  obtain ⟨hb1,hb2,hbb1,hbb2⟩ := H.actual_entries hb.1
  rw [hd.2.1,zero_mul] at hd1
  rw [hd.2.2.1] at hd2
  rw [hd.2.2.2.1] at hbd1
  rw [hd.2.2.2.2] at hbd2
  rw [hb.2.1] at hb1
  rw [hb.2.2.1] at hb2
  rw [hb.2.2.2.1] at hbb1
  rw [hb.2.2.2.2,zero_mul] at hbb2
  have hA1 : shear A p q 2 d ≠ 0 := by
    rw [shear_two,hd2,←add_mul]
    exact mul_ne_zero hq hd.1.1
  have hB1 : B d 2≠0 := by rw [hbd2]; exact mul_ne_zero hwn hd.1.2
  have hPA : shear A p q 2 d*shear A p q 1 b -
      shear A p q 2 b*shear A p q 1 d=(v+q)*A 0 d*A 0 b*x := by
    simp [hd1,hd2,hb1,hb2] <;> ring
  have hPB : B d 2*B b 1-B b 2*B d 1=w*y*B d 0*B b 0 := by
    rw [hbd2,hbb1,hbb2,zero_mul,sub_zero]
    ring
  have hFA : detA3 (shear A p q) d b e= A 0 d*A 0 b*A 2 e*x := by
    rw [detA3_formula]
    simp [hd1,hd2,hb1,hb2,he.1,he.2.1] <;> ring
  have hFB : detB3 B d b e= w*B d 0*B b 0*B e 1 := by
    rw [detB3_formula,hbd1,hbd2,hbb1,hbb2,he.2.2.2.1,he.2.2.2.2.2]
    ring
  apply serial3_of_reached (shear A p q) B 2 1 d b e hA1 hB1
  · change shear A p q 2 d*shear A p q 1 b -
      shear A p q 2 b*shear A p q 1 d ≠ 0
    rw [hPA]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hq hd.1.1) hb.1.1) hxn
  · change B d 2*B b 1-B b 2*B d 1 ≠ 0
    rw [hPB]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hwn hyn) hd.1.2) hb.1.2
  · refine ⟨?_,?_⟩
    · rw [hFA]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd.1.1 hb.1.1) he.2.2.1) hxn
    · rw [hFB]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hwn hd.1.2) hb.1.2) he.2.2.2.2.1

theorem flag_AFC (x v y w : K) {a c f : J}
    (hxy : x*y=-1) (hvw : v*w=-1)
    (ha : shapeA A B x v y w a) (hc : shapeC A B x v y w c)
    (hf : pureF A B f) :
    Serial3 (shear A (-x) (-v)) B := by
  have hyn : y≠0 := by intro hz; rw [hz,mul_zero] at hxy; exact (neg_ne_zero.mpr one_ne_zero) hxy.symm
  have hvn : v≠0 := by intro hz; rw [hz,zero_mul] at hvw; exact (neg_ne_zero.mpr one_ne_zero) hvw.symm
  have hwn : w≠0 := by intro hz; rw [hz,mul_zero] at hvw; exact (neg_ne_zero.mpr one_ne_zero) hvw.symm
  obtain ⟨ha1,ha2,hba1,hba2⟩ := H.actual_entries ha.1
  obtain ⟨hc1,hc2,hbc1,hbc2⟩ := H.actual_entries hc.1
  rw [ha.2.1] at ha1
  rw [ha.2.2.1,zero_mul] at ha2
  rw [ha.2.2.2.1] at hba1
  rw [ha.2.2.2.2] at hba2
  rw [hc.2.1] at hc1
  rw [hc.2.2.1] at hc2
  rw [hc.2.2.2.1,zero_mul] at hbc1
  rw [hc.2.2.2.2] at hbc2
  have hA1 : shear A (-x) (-v) 2 a ≠ 0 := by
    rw [shear_two,ha2,zero_add]
    exact mul_ne_zero (neg_ne_zero.mpr hvn) ha.1.1
  have hB1 : B a 2≠0 := by rw [hba2]; exact mul_ne_zero hwn ha.1.2
  have hPA : shear A (-x) (-v) 2 a*shear A (-x) (-v) 1 f -
      shear A (-x) (-v) 2 f*shear A (-x) (-v) 1 a= -(v*A 0 a*A 1 f) := by
    simp [ha1,ha2,hf.1,hf.2.2.1] <;> ring
  have hPB : B a 2*B f 1-B f 2*B a 1= -(B f 2*y*B a 0) := by
    rw [hba1,hba2,hf.2.2.2.2.1,mul_zero,zero_sub]
    ring
  have hFA : detA3 (shear A (-x) (-v)) a f c= A 0 a*A 0 c*A 1 f*v := by
    rw [detA3_formula]
    simp [ha1,ha2,hc1,hc2,hf.1,hf.2.2.1] <;> ring
  have hFB : detB3 B a f c= y*B a 0*B c 0*B f 2 := by
    rw [detB3_formula,hba1,hba2,hbc1,hbc2,hf.2.2.2.1,hf.2.2.2.2.1]
    ring
  apply serial3_of_reached (shear A (-x) (-v)) B 2 1 a f c hA1 hB1
  · change shear A (-x) (-v) 2 a*shear A (-x) (-v) 1 f -
      shear A (-x) (-v) 2 f*shear A (-x) (-v) 1 a ≠ 0
    rw [hPA]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hvn ha.1.1) hf.2.1)
  · change B a 2*B f 1-B f 2*B a 1 ≠ 0
    rw [hPB]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hf.2.2.2.2.2 hyn) ha.1.2)
  · refine ⟨?_,?_⟩
    · rw [hFA]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha.1.1 hc.1.1) hf.2.1) hvn
    · rw [hFB]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hyn ha.1.2) hc.1.2) hf.2.2.2.2.2

theorem serial_shear (p q : K) (h2 : (2:K)≠0) : Serial3 (shear A p q) B := by
  obtain ⟨x,v,y,w,hxy,hvw,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩⟩ :=
    H.six_shapes h2
  by_cases hp : x+p≠0
  · exact H.flag_ACF x v y w p q hxy hvw ha hc hf hp
  by_cases hq : v+q≠0
  · exact H.flag_DBE x v y w p q hxy hvw hd hb he hq
  have hp' : p = -x := by push_neg at hp; linear_combination hp
  have hq' : q = -v := by push_neg at hq; linear_combination hq
  rw [hp',hq']
  exact H.flag_AFC x v y w hxy hvw ha hc hf

end ZeroStart

/-- Pure-column nilpotent shear theorem, in literal factor matrices.
The trace hypothesis is exactly that each donor has zero trace after
multiplying its column by the inverse shear. -/
theorem serial3_tracefree_shear (X : Matrix (Fin 3) J K) (Y : Matrix J (Fin 3) K)
    (p q : K) (hM : X*Y = shear (1 : Matrix (Fin 3) (Fin 3) K) p q)
    (hTrace : ∀ d, donorTrace (shear X (-p) (-q)) Y d=0)
    (hV : Viable3 X Y) (h2 : (2:K)≠0) : Serial3 X Y := by
  by_contra hNo
  let A := shear X (-p) (-q)
  have hIdent : A*Y=1 := by
    dsimp [A]
    rw [shear_mul,hM]
    simpa only [neg_neg] using (shear_cancel (1 : Matrix (Fin 3) (Fin 3) K) (-p) (-q))
  have H : ZeroStart A Y := by
    constructor
    · exact hIdent
    · exact hTrace
    · intro g hg
      have hX : X 0 g≠0 := by simpa [A] using hg.1
      obtain ⟨h,l,hC⟩ := hV g ⟨⟨0,hX⟩,⟨0,hg.2⟩⟩
      refine ⟨h,l,?_⟩
      change Compatible2 (pivotA (shear X (-p) (-q)) 0 g) (pivotB Y 0 g) h l
      rw [shear_pivot0 X (-p) (-q) g hX]
      exact compatible_pivot X Y hX hg.2 hC
    · intro g hg hS
      have hX : X 0 g≠0 := by simpa [A] using hg.1
      change Serial2 (pivotA (shear X (-p) (-q)) 0 g) (pivotB Y 0 g) at hS
      rw [shear_pivot0 X (-p) (-q) g hX] at hS
      exact hNo ⟨0,g,hX,hg.2,hS⟩
  have hS := H.serial_shear p q h2
  change Serial3 (shear (shear X (-p) (-q)) p q) Y at hS
  rw [shear_cancel] at hS
  exact hNo hS

end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.serial3_tracefree_shear
