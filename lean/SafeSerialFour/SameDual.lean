import SafeSerialFour.SafeCharFour
import SafeSerialFour.SameContribMix

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def swap12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
@[simp] theorem swap12_0 : swap12 0=0 := by decide
@[simp] theorem swap12_1 : swap12 1=2 := by decide
@[simp] theorem swap12_2 : swap12 2=1 := by decide
@[simp] theorem swap12_3 : swap12 3=3 := by decide

def sameDualA (B : Matrix J (Fin 4) K) : Matrix (Fin 4) J K :=
  fun i g=>B g (swap12 i)
def sameDualB (A : Matrix (Fin 4) J K) : Matrix J (Fin 4) K :=
  fun g i=>A (swap12 i) g
@[simp] theorem sameDualA_apply (B : Matrix J (Fin 4) K) (i : Fin 4) (g : J) :
    sameDualA B i g = B g (swap12 i) := rfl
@[simp] theorem sameDualB_apply (A : Matrix (Fin 4) J K) (g : J) (i : Fin 4) :
    sameDualB A g i = A (swap12 i) g := rfl

theorem sameDual_gram (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g h : J) :
    (sameDualB A*sameDualA B) g h = (B*A) h g := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  calc
    _=∑ i : Fin 4,B h (swap12 i)*A (swap12 i) g := by
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    _=_:=Equiv.sum_comp swap12 (fun i=>B h i*A i g)

theorem sameDual_full [SafeCharFour K] {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {g h d e : J} (hf : PairedFull A B g h d e) :
    PairedFull (sameDualA B) (sameDualB A) g h d e := by
  let labels : Fin 4→J:=![g,h,d,e]
  have ha : (sameDualA B).submatrix id labels=
      ((B.submatrix labels id).transpose).submatrix swap12 id := by ext i j; rfl
  have hb : (sameDualB A).submatrix labels id=
      ((A.submatrix id labels).transpose).submatrix id swap12 := by ext i j; rfl
  constructor
  · change ((sameDualA B).submatrix id labels).det≠0
    rw [ha,row_perm_det_ne_zero,Matrix.det_transpose]
    exact hf.2
  · change ((sameDualB A).submatrix labels id).det≠0
    rw [hb,col_perm_det_ne_zero,Matrix.det_transpose]
    exact hf.1

theorem same_chart_min (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hM : MinimumFailure A B) (e : Equiv.Perm (Fin 4)) :
    MinimumFailure (chartA A e (fun _=>1)) (chartB B e (fun _=>1)) := by
  have hw : ∀ i : Fin 4,(fun _ : Fin 4=>(1:K)) i≠0 := fun i=>one_ne_zero
  refine ⟨chart_identity A B hM.1 e _ hw,?_,hM.2.2⟩
  intro hf
  exact minimum_noFlag A B hM (chartFlag_lifts A B e _ ((serialFlag_iff_serial4 _ _).mpr hf))

def TestScale.dual (w : TestScale J K) : TestScale J K :=
  ⟨w.b,w.a,w.bn,w.an⟩

theorem scaled_dual_A (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (w : TestScale J K) :
    testA w.dual (chartA B.transpose swap12 (fun _=>1))=sameDualA (testB w B) := by
  ext i g
  simp [TestScale.dual,mul_comm]
theorem scaled_dual_B (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (w : TestScale J K) :
    testB w.dual (chartB A.transpose swap12 (fun _=>1))=sameDualB (testA w A) := by
  ext g i
  simp [TestScale.dual,mul_comm]

theorem scaled_dualTests [SafeCharFour K] (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hM : MinimumFailure A B) (w : TestScale J K) :
    SameTests (sameDualA (testB w B)) (sameDualB (testA w A)) ∧
    NoSecondPure (sameDualA (testB w B)) (sameDualB (testA w A)) := by
  let A' := chartA B.transpose swap12 (fun _=>1)
  let B' := chartB A.transpose swap12 (fun _=>1)
  have hm' : MinimumFailure A' B' := same_chart_min B.transpose A.transpose
    (minimum_transpose A B hM) swap12
  have ha : testA w.dual A'=sameDualA (testB w B) := scaled_dual_A A B w
  have hb : testB w.dual B'=sameDualB (testA w A) := scaled_dual_B A B w
  have T:=scaled_sameTests A' B' hm' w.dual
  have P:=scaled_noSecondPure A' B' hm' w.dual
  rw [ha,hb] at T P
  exact ⟨T,P⟩

namespace SameFrame
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h d : J}
variable (C : SameFrame A B g h d)
def dual : SameFrame (sameDualA B) (sameDualB A) g h d := by
  refine ⟨C.y,C.y',C.x,C.x',C.v,C.v',C.u,C.u',C.b,C.a,C.yd,C.xd,C.bn,C.an,?_,?_,?_,?_,?_,?_⟩
  all_goals intro i; fin_cases i <;> simp [C.Ag,C.Ah,C.Ad,C.Bg,C.Bh,C.Bd]
end SameFrame

namespace PureSame
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h d : J}
variable (C : PureSame A B g h d)
def dual : PureSame (sameDualA B) (sameDualB A) g h d := by
  refine ⟨C.y,C.y',C.x,C.x',C.b,C.a,C.yd,C.xd,C.bn,C.an,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [mul_comm] using C.xy
  · simpa [mul_comm] using C.xy'
  all_goals intro i; fin_cases i <;> simp [C.Ag,C.Ah,C.Ad,C.Bg,C.Bh,C.Bd]

theorem dual_kap : C.dual.kap=C.kap := by simp [dual,kap,mul_comm]

theorem from_dual_N {p : J}
    (N : NAtI (sameDualA B) (sameDualB A) p C.dual.kap C.dual.a C.dual.b) :
    NAtJ A B p C.kap C.a C.b := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using N.B0
  · simpa using N.B2
  · simpa [dual] using N.B3
  · simpa using N.A0
  · simpa [C.dual_kap] using N.A1
  · simpa using N.A3
  · simpa using N.B1_ne
  · simpa using N.A2_ne

theorem from_dual_O {p : J}
    (N : OAtI (sameDualA B) (sameDualB A) p C.dual.b) :
    OAtJ A B p C.a := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa using N.A0
  · simpa using N.A2
  · simpa [dual] using N.A3
  · simpa [dual] using N.B3
  · simpa using N.B1_ne
  · simpa using N.A1_ne

theorem to_dual_Oj {f : J} (N : OAtI A B f C.b) :
    OAtJ (sameDualA B) (sameDualB A) f C.dual.a := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa using N.A0
  · simpa using N.A2
  · simpa [dual] using N.A3
  · simpa [dual] using N.B3
  · simpa using N.B1_ne
  · simpa using N.A1_ne

include C in theorem impossible [SafeCharFour K]
    (T : SameTests A B) (P : NoSecondPure A B)
    (T' : SameTests (sameDualA B) (sameDualB A))
    (P' : NoSecondPure (sameDualA B) (sameDualB A)) : False := by
  obtain ⟨f,hf⟩:=T.hasActive 1
  obtain ⟨p,hp⟩:=T.hasActive 2
  have hp' : sameDualA B 1 p*sameDualB A p 1≠0 := by simpa [mul_comm] using hp
  by_cases htf : (B*A) f f=0
  · have O:=C.o_at_i T hf htf
    by_cases htp : (B*A) p p=0
    · have htp' : (sameDualB A*sameDualA B) p p=0 := by rw [sameDual_gram,htp]
      have O' := C.dual.o_at_i T' hp' htp'
      exact C.coexist_OO T O (C.from_dual_O O') htf htp
    · have htp' : (sameDualB A*sameDualA B) p p≠0 := by rwa [sameDual_gram]
      have N' := C.dual.n_at_i T' P' hp' htp'
      have htf' : (sameDualB A*sameDualA B) f f=0 := by rw [sameDual_gram,htf]
      exact C.dual.coexist_NO T' N' (C.to_dual_Oj O) htf'
  · have N:=C.n_at_i T P hf htf
    by_cases htp : (B*A) p p=0
    · have htp' : (sameDualB A*sameDualA B) p p=0 := by rw [sameDual_gram,htp]
      have O' := C.dual.o_at_i T' hp' htp'
      exact C.coexist_NO T N (C.from_dual_O O') htp
    · have htp' : (sameDualB A*sameDualA B) p p≠0 := by rwa [sameDual_gram]
      have N' := C.dual.n_at_i T' P' hp' htp'
      exact C.coexist_NN T N (C.from_dual_N N')
end PureSame

namespace SameFrame
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h d e : J}
variable (C : SameFrame A B g h d)
include C in theorem triple_zero [SafeCharFour K] (hf : PairedFull A B g h d e)
    (T : SameTests A B) (P : NoSecondPure A B)
    (T' : SameTests (sameDualA B) (sameDualB A))
    (P' : NoSecondPure (sameDualA B) (sameDualB A)) :
    tripleTerm (B*A) g h d=0 := by
  obtain ⟨hu,hv⟩:=C.equal_extra T hf
  by_cases ht : 1+C.u*C.v=0
  · exact C.zero_trace_case hu hv ht
  · by_cases huv : C.u*C.v=0
    · have hd : C.u=0∧C.v=0 := by
        rcases mul_eq_zero.mp huv with h|h
        · have h' : C.dual.u=0 := C.dual.pureN_extra_zero T'
            (sameDual_full hf) hv h (show C.dual.v'=0 from hu.symm.trans h)
          exact ⟨h,h'⟩
        · exact ⟨C.pureN_extra_zero T hf hu h (hv ▸ h),h⟩
      let D:=C.toPure T hd.1 (hu ▸ hd.1) hd.2 (hv ▸ hd.2)
      exact False.elim (D.impossible T P T' P')
    · exact False.elim (C.n2_case T hu hv (mul_ne_zero_iff.mp huv).1
        (mul_ne_zero_iff.mp huv).2 ht)
end SameFrame
end
end SafeSerialFour

#print axioms SafeSerialFour.scaled_dualTests
#print axioms SafeSerialFour.PureSame.impossible
#print axioms SafeSerialFour.SameFrame.triple_zero
