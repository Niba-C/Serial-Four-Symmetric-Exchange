import SafeSerialFour.NonusableTwo
import SafeSerialFour.NoPure
import SafeSerialFour.TripleEndpoint

open Matrix
open scoped BigOperators Matrix
namespace SafeSerialFour.N2Final
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

structure Shape (g : J) (s t : K) : Prop where
  s_ne : s≠0
  t_ne : t≠0
  trace_ne : s+t≠0
  a0 : A 0 g=1
  a1 : A 1 g=1
  a2 : A 2 g=1
  a3 : A 3 g=0
  b0 : B g 0=s
  b1 : B g 1=t
  b2 : B g 2=0
  b3 : B g 3=1

structure Opp (p : J) : Prop where
  a0 : A 0 p=0
  a1 : A 1 p=0
  a2 : A 2 p=0
  a3 : A 3 p≠0
  b0 : B p 0=0
  b1 : B p 1=0
  b2 : B p 2≠0
  b3 : B p 3=0

def smallRow (i : Fin 2) : Fin 4 := ![0,1] i

def proA : Matrix (Fin 2) J K := fun i d=>A (smallRow i) d-A 2 d

def proB (s t : K) : Matrix J (Fin 2) K :=
  fun d i=>B d (smallRow i)-(![s,t] : Fin 2→K) i*B d 3

@[simp] theorem proA_zero (d : J) : proA A 0 d=A 0 d-A 2 d := rfl
@[simp] theorem proA_one (d : J) : proA A 1 d=A 1 d-A 2 d := rfl
@[simp] theorem proB_zero (s t : K) (d : J) : proB B s t d 0=B d 0-s*B d 3 := rfl
@[simp] theorem proB_one (s t : K) (d : J) : proB B s t d 1=B d 1-t*B d 3 := rfl

theorem pro_identity (hAB : A*B=1) (s t : K) : proA A*proB B s t=1 := by
  let U : Matrix (Fin 2) (Fin 4) K := !![1,0,-1,0;0,1,-1,0]
  let V : Matrix (Fin 4) (Fin 2) K := !![1,0;0,1;0,0;-s,-t]
  have hU : proA A=U*A := by
    ext i d
    fin_cases i <;> simp [U,Matrix.mul_apply,Fin.sum_univ_four] <;> ring
  have hV : proB B s t=B*V := by
    ext d i
    fin_cases i <;> simp [V,Matrix.mul_apply,Fin.sum_univ_four] <;> ring
  rw [hU,hV,show (U*A)*(B*V)=U*(A*B)*V by simp only [Matrix.mul_assoc],hAB,Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U,V,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]

/-- Compatibility in the explicitly constructed 2-dimensional factors
lifts to an actual full original endpoint with the selected g,p first.
The two separate square transforms need not be declared invertible;
their products have nonzero determinant directly. -/
theorem projected_pair_full {g p h d : J} {s t : K}
    (hg : Shape A B g s t) (hp : Opp A B p)
    (hc : Compatible2 (proA A) (proB B s t) h d) : PairedFull A B g p h d := by
  let U : Matrix (Fin 4) (Fin 4) K :=
    !![0,0,1,0;0,0,0,(A 3 p)⁻¹;1,0,-1,0;0,1,-1,0]
  let V : Matrix (Fin 4) (Fin 4) K :=
    !![0,0,1,0;0,0,0,1;0,(B p 2)⁻¹,0,0;1,0,-s,-t]
  let C : Matrix (Fin 4) (Fin 4) K := A.submatrix id ![g,p,h,d]
  let D : Matrix (Fin 4) (Fin 4) K := B.submatrix ![g,p,h,d] id
  let a : Fin 4→K := fun i=>(U*A) i h
  let b : Fin 4→K := fun i=>(U*A) i d
  let x : Fin 4→K := fun i=>(B*V) h i
  let y : Fin 4→K := fun i=>(B*V) d i
  have hC : U*C=fourCols (basisVec 0) (basisVec 1) a b := by
    ext i j
    fin_cases j
    · fin_cases i <;> simp [U,C,Matrix.mul_apply,Fin.sum_univ_four,basisVec,hg.a0,hg.a1,hg.a2,hg.a3]
    · fin_cases i <;> simp [U,C,Matrix.mul_apply,Fin.sum_univ_four,basisVec,hp.a0,hp.a1,hp.a2,hp.a3]
    · rfl
    · rfl
  have hD : (D*V).transpose=fourCols (basisVec 0) (basisVec 1) x y := by
    ext i j
    fin_cases j
    · change (D*V) 0 i=basisVec 0 i
      simp only [Matrix.mul_apply,Fin.sum_univ_four]
      fin_cases i <;> simp [V,D,Matrix.submatrix_apply,basisVec,hg.b0,hg.b1,hg.b2,hg.b3]
    · change (D*V) 1 i=basisVec 1 i
      simp only [Matrix.mul_apply,Fin.sum_univ_four]
      fin_cases i <;> simp [V,D,Matrix.submatrix_apply,basisVec,hp.b0,hp.b1,hp.b2,hp.b3]
    · rfl
    · rfl
  have hda : (U*C).det=detA2 (proA A) h d := by
    rw [hC,det_first_two]
    simp [a,b,U,Matrix.mul_apply,Fin.sum_univ_four,detA2]
    ring
  have hdb : (D*V).det=detB2 (proB B s t) h d := by
    rw [←Matrix.det_transpose (D*V),hD,det_first_two]
    simp [x,y,V,Matrix.mul_apply,Fin.sum_univ_four,detB2]
    ring
  rw [Matrix.det_mul] at hda hdb
  exact ⟨fun he=>hc.1 (by rw [←hda,he,mul_zero]),fun he=>hc.2 (by rw [←hdb,he,zero_mul])⟩

#print axioms pro_identity
#print axioms projected_pair_full
end
end SafeSerialFour.N2Final
