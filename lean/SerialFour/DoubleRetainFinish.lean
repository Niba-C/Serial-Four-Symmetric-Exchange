import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.DoubleRetain
open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem double_retain_at_first [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {r s k l : Fin 4} {o g d q : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hTriple : PairedTriple A B r s k o g d) (hFull : PairedFull A B o g d q)
    (hor : A r o*B o r≠0) (hos : A s o*B o s≠0)
    (hg : A r g*B g r≠0) (hgs : A s g*B g s=0)
    (hd : A l d*B d l≠0)
    (hdo : A r d*B d r=0∧A s d*B d s=0∧A k d*B d k=0)
    (ho : A k o=0∧B o k=0) : False := by
  have hNo := ordered_noLocalReach A B hMin hrs hrk hrl hsk hsl hkl hTriple hFull
  have he : (A r o*A s g-A r g*A s o)*(B o r*B g s-B o s*B g r)=0 :=
    ordered_minor_product_zero hNo 0 1 0 1 hor
  rcases mul_eq_zero.mp he with ha|hb
  · exact double_retain_fixed A B hMin hrs hrk hrl hsk hsl hkl hTriple hFull hor hos hg hgs hd hdo ho
      (sub_eq_zero.mp ha)
  · let A' := B.transpose
    let B' := A.transpose
    have hMin' := minimum_transpose A B hMin
    have hTriple' : PairedTriple A' B' r s k o g d := pairedTriple_transpose hTriple
    have hFull' : PairedFull A' B' o g d q := pairedFull_transpose hFull
    exact double_retain_fixed A' B' hMin' hrs hrk hrl hsk hsl hkl hTriple' hFull'
      (by simpa [A',B',mul_comm] using hor) (by simpa [A',B',mul_comm] using hos)
      (by simpa [A',B',mul_comm] using hg) (by simpa [A',B',mul_comm] using hgs)
      (by simpa [A',B',mul_comm] using hd) (by simpa [A',B',mul_comm] using hdo)
      ⟨ho.2,ho.1⟩ (by change B o r*B g s=B g r*B o s; linear_combination hb)

theorem minimum_double_retain_impossible [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {r s k l : Fin 4} {o g d q : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hTriple : PairedTriple A B r s k o g d) (hFull : PairedFull A B o g d q)
    (hor : A r o*B o r≠0) (hos : A s o*B o s≠0)
    (hg : A r g*B g r≠0∨A s g*B g s≠0∨A k g*B g k≠0)
    (hd : A l d*B d l≠0)
    (hdo : A r d*B d r=0∧A s d*B d s=0∧A k d*B d k=0) : False := by
  have ho := retaining_double_zero_third A B hMin hrs hrk hrl hsk hsl hkl hTriple hFull hor hos
  have hNo := ordered_noLocalReach A B hMin hrs hrk hrl hsk hsl hkl hTriple hFull
  have hThird : A k g*B g k=0 := by
    by_contra hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    have he : (A r o*A k g-A r g*A k o)*(B o r*B g k-B o k*B g r)=0 :=
      ordered_minor_product_zero hNo 0 2 0 1 hor
    rw [ho.1,ho.2,mul_zero,sub_zero,zero_mul,sub_zero] at he
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero_iff.mp hor).1 ha)
      (mul_ne_zero (mul_ne_zero_iff.mp hor).2 hb) he
  have hBoth : ¬(A r g*B g r≠0∧A s g*B g s≠0) := by
    rintro ⟨hr,hs⟩
    have hG := retaining_double_zero_third A B hMin hrs hrk hrl hsk hsl hkl
      (pairedTriple_label_swap hTriple) (pairedFull_label_swap hFull) hr hs
    have hA : A r o*A s g-A r g*A s o≠0 := by
      intro hz
      apply hTriple.1
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,ho.1,hG.1]
      linear_combination A k d*hz
    have hB : B o r*B g s-B o s*B g r≠0 := by
      intro hz
      apply hTriple.2
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,ho.2,hG.2]
      linear_combination B d k*hz
    exact mul_ne_zero hA hB (ordered_minor_product_zero hNo 0 1 0 1 hor)
  rcases hg with hr|hs|hk
  · have hz : A s g*B g s=0 := by by_contra hn; exact hBoth ⟨hr,hn⟩
    exact double_retain_at_first A B hMin hrs hrk hrl hsk hsl hkl hTriple hFull hor hos hr hz hd hdo ho
  · have hz : A r g*B g r=0 := by by_contra hn; exact hBoth ⟨hn,hs⟩
    exact double_retain_at_first A B hMin (Ne.symm hrs) hsk hsl hrk hrl hkl
      (pairedTriple_row_swap hTriple) hFull hos hor hs hz hd ⟨hdo.2.1,hdo.1,hdo.2.2⟩ ho
  · exact hk hThird

end
end SerialFour

#print axioms SerialFour.minimum_double_retain_impossible
