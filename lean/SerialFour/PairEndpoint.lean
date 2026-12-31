import SerialFour.ProjectionCharThree
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.DetTools
import SerialFour.ProjectionActual
import SerialFour.OppositePartner

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def emb4 {T : Type*} (a b c d : T) (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) : Fin 4 ↪ T :=
  ⟨![a,b,c,d], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hab,Ne.symm hac,Ne.symm had,
      Ne.symm hbc,Ne.symm hbd,Ne.symm hcd]⟩

theorem card_pair_finset {g h : J} (hne : g≠h) :
    ({g,h}:Finset J).card = 2 := by simp [hne]

theorem pair_principal_det {P : Matrix J J K} {g h : J} (hne : g≠h) :
    (principal P ({g,h}:Finset J)).det = pairTerm P g h := by
  let f : Fin 2 → ↥({g,h}:Finset J) :=
    fun i => ⟨emb2 g h hne i,by
      fin_cases i
      · change g ∈ ({g,h}:Finset J); simp
      · change h ∈ ({g,h}:Finset J); simp⟩
  have hf : Function.Injective f := by
    intro i j he
    exact (emb2 g h hne).injective (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro i
    rcases Finset.mem_insert.mp i.property with hi | hi
    · exact ⟨0,Subtype.ext hi.symm⟩
    · have hi' := Finset.mem_singleton.mp hi
      exact ⟨1,Subtype.ext hi'.symm⟩
  let e : Fin 2 ≃ ↥({g,h}:Finset J) := Equiv.ofBijective f ⟨hf,hs⟩
  rw [←Matrix.det_submatrix_equiv_self e,Matrix.det_fin_two]
  rfl

structure PairEndpoint (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g h : J) where
  f : Fin 4 ↪ J
  first : f 0 = g
  second : f 1 = h
  detA : (A.submatrix id f).det ≠ 0
  detB : (B.submatrix f id).det ≠ 0

/-- A nonzero Gram pair lies in a full endpoint, with the prescribed two
donors first in the ordering. -/
theorem pairEndpoint_exists [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    {g h : J} (hT : pairTerm (B*A) g h ≠ 0) :
    Nonempty (PairEndpoint A B g h) := by
  classical
  have hne : g≠h := by
    intro he
    subst h
    exact hT (by simp [pairTerm])
  let S : Finset J := {g,h}
  have hS : S.card=2 := card_pair_finset hne
  have hSdet : (principal (B*A) S).det≠0 := by
    rw [show S={g,h} from rfl,pair_principal_det hne]
    exact hT
  obtain ⟨T,hST,hTcard,hTdet⟩ := gram_principal_extend_charThree A B hAB S hSdet (by omega)
  have hCcard : (T\S).card = 2 := by
    have hh := Finset.card_sdiff_add_card_eq_card hST
    omega
  obtain ⟨x,y,hxy,hC⟩ := Finset.card_eq_two.mp hCcard
  have hx : x∈T\S := by rw [hC]; simp
  have hy : y∈T\S := by rw [hC]; simp
  have hxN := (Finset.mem_sdiff.mp hx).2
  have hyN := (Finset.mem_sdiff.mp hy).2
  have hgx : g≠x := by intro he; exact hxN (he ▸ (by simp [S]))
  have hgy : g≠y := by intro he; exact hyN (he ▸ (by simp [S]))
  have hhx : h≠x := by intro he; exact hxN (he ▸ (by simp [S]))
  have hhy : h≠y := by intro he; exact hyN (he ▸ (by simp [S]))
  let f := emb4 g h x y hne hgx hgy hhx hhy hxy
  have hfT : ∀ i, f i∈T := by
    intro i
    fin_cases i
    · exact hST (by change g∈({g,h}:Finset J); simp)
    · exact hST (by change h∈({g,h}:Finset J); simp)
    · exact (Finset.mem_sdiff.mp hx).1
    · exact (Finset.mem_sdiff.mp hy).1
  let f' : Fin 4 → ↥T := fun i => ⟨f i,hfT i⟩
  have hf' : Function.Injective f' := fun i j he => f.injective (congrArg Subtype.val he)
  have hf'S : Function.Surjective f' := by
    intro j
    by_cases hj : j.val ∈ S
    · rcases Finset.mem_insert.mp hj with hh | hh
      · exact ⟨0,Subtype.ext hh.symm⟩
      · exact ⟨1,Subtype.ext ((Finset.mem_singleton.mp hh).symm)⟩
    · have hh : j.val ∈ T\S := Finset.mem_sdiff.mpr ⟨j.property,hj⟩
      rw [hC] at hh
      rcases Finset.mem_insert.mp hh with hh | hh
      · exact ⟨2,Subtype.ext hh.symm⟩
      · exact ⟨3,Subtype.ext ((Finset.mem_singleton.mp hh).symm)⟩
  let e : Fin 4 ≃ ↥T := Equiv.ofBijective f' ⟨hf',hf'S⟩
  have hdet : (((B*A).submatrix f f)).det ≠ 0 := by
    have he := Matrix.det_submatrix_equiv_self e (principal (B*A) T)
    exact he.symm ▸ hTdet
  have heq : (B*A).submatrix f f = (B.submatrix f id)*(A.submatrix id f) := by
    ext i j
    rfl
  rw [heq,Matrix.det_mul] at hdet
  exact ⟨⟨f,rfl,rfl,(mul_ne_zero_iff.mp hdet).2,(mul_ne_zero_iff.mp hdet).1⟩⟩

namespace PairEndpoint
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h : J}
variable (E : PairEndpoint A B g h)

def leftInv : Matrix (Fin 4) (Fin 4) K := (A.submatrix id E.f)⁻¹
def rightInv : Matrix (Fin 4) (Fin 4) K := (B.submatrix E.f id)⁻¹

def tail4 (i : Fin 2) : Fin 4 := i.succ.succ

def U : Matrix (Fin 2) (Fin 4) K := E.leftInv.submatrix tail4 id
def V : Matrix (Fin 4) (Fin 2) K := E.rightInv.submatrix id tail4
def Ar : Matrix (Fin 2) J K := E.U*A
def Br : Matrix J (Fin 2) K := B*E.V

theorem left_inv : E.leftInv * A.submatrix id E.f = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr E.detA)
theorem right_inv : B.submatrix E.f id * E.rightInv = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr E.detB)
theorem inv_left : A.submatrix id E.f * E.leftInv = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr E.detA)
theorem inv_right : E.rightInv * B.submatrix E.f id = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr E.detB)

theorem left_on (i : Fin 4) : E.leftInv.mulVec (fun k => A k (E.f i)) = basisVec i := by
  funext k
  have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M k i) E.left_inv
  simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,basisVec,Matrix.one_apply] using hh

theorem right_on (i : Fin 4) : Matrix.vecMul (fun k => B (E.f i) k) E.rightInv = basisVec i := by
  funext k
  have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M i k) E.right_inv
  simpa [Matrix.mul_apply,Matrix.vecMul,dotProduct,basisVec,Matrix.one_apply,eq_comm] using hh

theorem Ar_on (i : Fin 4) (k : Fin 2) : E.Ar k (E.f i) = basisVec i (tail4 k) := by
  exact congrFun (E.left_on i) (tail4 k)

theorem Br_on (i : Fin 4) (k : Fin 2) : E.Br (E.f i) k = basisVec i (tail4 k) := by
  exact congrFun (E.right_on i) (tail4 k)

theorem normalized : NormalizedPair E.Ar E.Br (E.f 2) (E.f 3) := by
  constructor
  · simp [Diag00,E.Ar_on,E.Br_on,basisVec,tail4]
  · simp [Diag11,E.Ar_on,E.Br_on,basisVec,tail4]

theorem atom_sum (hAB : A*B=1) : E.Ar*E.Br = E.U*E.V := by
  calc
    _ = E.U * (A*B) * E.V := by simp only [Ar,Br,Matrix.mul_assoc]
    _ = _ := by rw [hAB,Matrix.mul_one]

theorem kernel : (framePair A B g h).Kernel E.U E.V := by
  constructor
  · funext i
    change E.Ar i g = 0
    calc
      _ = E.Ar i (E.f 0) := congrArg (fun j => E.Ar i j) E.first.symm
      _ = basisVec 0 (tail4 i) := E.Ar_on 0 i
      _ = 0 := by fin_cases i <;> simp [basisVec,tail4]
  constructor
  · funext i
    change E.Ar i h = 0
    calc
      _ = E.Ar i (E.f 1) := congrArg (fun j => E.Ar i j) E.second.symm
      _ = basisVec 1 (tail4 i) := E.Ar_on 1 i
      _ = 0 := by fin_cases i <;> simp [basisVec,tail4]
  constructor
  · funext i
    change E.Br g i = 0
    calc
      _ = E.Br (E.f 0) i := congrArg (fun j => E.Br j i) E.first.symm
      _ = basisVec 0 (tail4 i) := E.Br_on 0 i
      _ = 0 := by fin_cases i <;> simp [basisVec,tail4]
  · funext i
    change E.Br h i = 0
    calc
      _ = E.Br (E.f 1) i := congrArg (fun j => E.Br j i) E.second.symm
      _ = basisVec 1 (tail4 i) := E.Br_on 1 i
      _ = 0 := by fin_cases i <;> simp [basisVec,tail4]

end PairEndpoint
end
end SerialFour

#print axioms SerialFour.pairEndpoint_exists
#print axioms SerialFour.PairEndpoint.kernel
