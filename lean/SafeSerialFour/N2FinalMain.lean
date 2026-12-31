import SafeSerialFour.SafeCharFour
import SafeSerialFour.N2FinalChain

open Matrix
namespace SafeSerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- Actual arbitrary multiply-active traced donor exclusion once there
are no active trace-zero donors. Coordinate normalization is an
invertible chart preserving AB, BA, minimum failure and activity. -/
theorem minimum_no_N2_of_no_O [SafeCharFour K] (hMin : MinimumFailure A B)
    (hNoO : ∀ d,IsActive A B d→(B*A) d d≠0)
    (g : J) {r s : Fin 4} (hrs : r≠s)
    (hr : A r g*B g r≠0) (hs : A s g*B g s≠0) : False := by
  have ht := hNoO g ⟨r,(mul_ne_zero_iff.mp hr).1,(mul_ne_zero_iff.mp hr).2⟩
  obtain ⟨p,_,hp,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin g ht hrs hr hs
  obtain ⟨k,l,hkl,hkr,hks,hlr,hls,hkA,hkB,hlA,hlB,_,_,_,_,_⟩ := hp.witness
  obtain ⟨e,he0,he1,he2,he3⟩ := PairData.exists_perm_four r s k l hrs hkr.symm hlr.symm hks.symm hls.symm hkl
  have hrA := (mul_ne_zero_iff.mp hr).1
  have hsA := (mul_ne_zero_iff.mp hs).1
  have hrB := (mul_ne_zero_iff.mp hr).2
  have hsB := (mul_ne_zero_iff.mp hs).2
  let w : Fin 4→K := ![(A r g)⁻¹,(A s g)⁻¹,(A k g)⁻¹,B g l]
  have hw : ∀ i,w i≠0 := by intro i; fin_cases i <;> simp [w,hrA,hsA,hkA,hlB]
  let A' := chartA A e w
  let B' := chartB B e w
  have hAB' : A'*B'=1 := chart_identity A B hMin.1 e w hw
  have hGram : B'*A'=B*A := chart_gram A B e w hw
  have hMin' : MinimumFailure A' B' := by
    refine ⟨hAB',?_,hMin.2.2⟩
    intro hFlag
    apply minimum_noFlag A B hMin
    exact chartFlag_lifts A B e w ((serialFlag_iff_serial4 A' B').mpr hFlag)
  let u := A r g*B g r
  let v := A s g*B g s
  have u_ne : u≠0 := hr
  have v_ne : v≠0 := hs
  have ha0 : A' 0 g=1 := by simp [A',w,he0,hrA]
  have ha1 : A' 1 g=1 := by simp [A',w,he1,hsA]
  have ha2 : A' 2 g=1 := by simp [A',w,he2,hkA]
  have ha3 : A' 3 g=0 := by simp [A',w,he3,hlA]
  have hb0 : B' g 0=u := by simp [B',w,he0,u,mul_comm]
  have hb1 : B' g 1=v := by simp [B',w,he1,v,mul_comm]
  have hb2 : B' g 2=0 := by simp [B',w,he2,hkB]
  have hb3 : B' g 3=1 := by simp [B',w,he3,hlB]
  have hT' : (B'*A') g g≠0 := by rwa [hGram]
  have huv : u+v≠0 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_four,ha0,ha1,ha2,ha3,hb0,hb1,hb2,hb3] using hT'
  have hShape : N2Final.Shape A' B' g u v := ⟨u_ne,v_ne,huv,ha0,ha1,ha2,ha3,hb0,hb1,hb2,hb3⟩
  have hNoO' : ∀ d,IsActive A' B' d→(B'*A') d d≠0 := by
    intro d hd
    obtain ⟨i,hi,hj⟩ := hd
    have he := (chart_active_at_iff A B e w hw i d).mp (mul_ne_zero hi hj)
    rw [hGram]
    exact hNoO d ⟨e i,(mul_ne_zero_iff.mp he).1,(mul_ne_zero_iff.mp he).2⟩
  exact N2Final.minimum_shape_N2_impossible A' B' hMin' hNoO' hShape

namespace FinalRanks
def Centered (d : J) (i : Fin 4) : Prop :=
  A i d*B d i≠0 ∧ ∀ j,A j d*B d j≠0→j=i

def N1Frame : Prop := ∀ d,IsActive A B d→∃ i,Centered A B d i

theorem minimum_N1_of_no_O [SafeCharFour K] (hMin : MinimumFailure A B)
    (hNoO : ∀ d,IsActive A B d→(B*A) d d≠0) :
    N1Frame A B := by
  intro d hd
  obtain ⟨i,hiA,hiB⟩ := hd
  refine ⟨i,mul_ne_zero hiA hiB,?_⟩
  intro j hj
  by_contra hn
  exact minimum_no_N2_of_no_O A B hMin hNoO d (Ne.symm hn) (mul_ne_zero hiA hiB) hj

theorem centered_exists (hAB : A*B=1) (hN1 : N1Frame A B) (i : Fin 4) :
    ∃ d,Centered A B d i := by
  obtain ⟨d,hd⟩ := N2Final.active_at_exists A B hAB i
  obtain ⟨j,hj⟩ := hN1 d ⟨i,(mul_ne_zero_iff.mp hd).1,(mul_ne_zero_iff.mp hd).2⟩
  exact ⟨d,(hj.2 i hd).symm ▸ hj⟩

theorem centered_trace {d : J} {i : Fin 4} (h : Centered A B d i) :
    (B*A) d d=A i d*B d i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · ring
  · intro j _ hj
    by_contra hn
    exact hj (h.2 j (by rwa [mul_comm] at hn))
  · simp

theorem centered_trace_ne {d : J} {i : Fin 4} (h : Centered A B d i) :
    (B*A) d d≠0 := by rw [centered_trace A B h]; exact h.1

end FinalRanks
#print axioms minimum_no_N2_of_no_O
#print axioms FinalRanks.minimum_N1_of_no_O
end SafeSerialFour
