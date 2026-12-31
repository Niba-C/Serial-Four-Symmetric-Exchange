import SafeSerialFour.SafeCharFour
import SafeSerialFour.NoPure
import SafeSerialFour.SchurLift

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type} [Field K]

def minorA3 (A : Matrix (Fin 3) (Fin 3) K) (i j g h : Fin 3) : K :=
  A i g*A j h-A i h*A j g
def minorB3 (B : Matrix (Fin 3) (Fin 3) K) (i j g h : Fin 3) : K :=
  B g i*B h j-B g j*B h i

def LocalReach3 (A B : Matrix (Fin 3) (Fin 3) K) (i j g h : Fin 3) : Prop :=
  minorA3 A i j g h ≠ 0 ∧ minorB3 B i j g h ≠ 0 ∧
    (A i g*B g i≠0∨A i h*B h i≠0∨A j g*B g j≠0∨A j h*B h j≠0)

theorem localReach3_ne {A B : Matrix (Fin 3) (Fin 3) K} {i j g h : Fin 3}
    (hr : LocalReach3 A B i j g h) : i≠j ∧ g≠h := by
  constructor
  · intro h
    subst j
    exact hr.1 (by unfold minorA3; ring)
  · intro h
    subst h
    exact hr.1 (by simp [minorA3])

theorem exists_differing_pair {T : Type*} (a b : T→K)
    (ha : ∃ i j,a i≠a j) (hb : ∃ i j,b i≠b j) :
    ∃ i j,a i≠a j ∧ b i≠b j := by
  obtain ⟨i,j,hij⟩ := ha
  by_cases hh : b i≠b j
  · exact ⟨i,j,hij,hh⟩
  · push_neg at hh
    obtain ⟨u,v,huv⟩ := hb
    obtain ⟨k,hk⟩ : ∃ k,b i≠b k := by
      by_cases h : b i≠b u
      · exact ⟨u,h⟩
      · push_neg at h
        exact ⟨v,fun h' => huv (h.symm.trans h')⟩
    by_cases ha' : a i≠a k
    · exact ⟨i,k,ha',hk⟩
    · push_neg at ha'
      exact ⟨j,k,fun h => hij (ha'.trans h.symm),fun h => hk (hh.trans h)⟩

theorem det_zero_of_proportional {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    {g h : Fin n} (hne : h≠g) (c : K) (hc : ∀ i,A i h=c*A i g) : A.det=0 := by
  have he := Matrix.det_updateCol_add_smul_self A hne (-c)
  have hz : (A.updateCol h (fun i => A i h + (-c) • A i g)).det=0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero h
    intro i
    simp [Matrix.updateCol_self,hc]
  exact he ▸ hz

theorem ratio_nonconstant {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (hdet : A.det≠0) {g h : Fin (n+1)} (hne : h≠g) (hg : ∀ i,A i g≠0) :
    ∃ i j,A i h/A i g ≠ A j h/A j g := by
  by_contra hn
  push_neg at hn
  apply hdet
  apply det_zero_of_proportional A hne (A 0 h/A 0 g)
  intro i
  rw [←hn i 0]
  exact (div_mul_cancel₀ _ (hg i)).symm

theorem minorA3_ne_of_ratio_ne {A : Matrix (Fin 3) (Fin 3) K} {i j g h}
    (hi : A i g≠0) (hj : A j g≠0) (hr : A i h/A i g ≠ A j h/A j g) :
    minorA3 A i j g h ≠ 0 := by
  intro he
  apply hr
  unfold minorA3 at he
  apply (div_eq_div_iff hi hj).mpr
  linear_combination -he

theorem dense_local3_reach_all (A B : Matrix (Fin 3) (Fin 3) K)
    (hA : A.det≠0) (hB : B.det≠0) {g : Fin 3}
    (hg : ∀ i,A i g*B g i≠0) :
    ∃ i j h, LocalReach3 A B i j g h := by
  obtain ⟨h,hne⟩ : ∃ h : Fin 3, h≠g := by
    fin_cases g
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
    · exact ⟨0,by decide⟩
  have ha : ∀ i,A i g≠0 := fun i => (mul_ne_zero_iff.mp (hg i)).1
  have hb : ∀ i,B g i≠0 := fun i => (mul_ne_zero_iff.mp (hg i)).2
  have hra := ratio_nonconstant A hA hne ha
  have hrb := ratio_nonconstant B.transpose (by simpa using hB) hne (fun i=>hb i)
  obtain ⟨i,j,hra',hrb'⟩ := exists_differing_pair (fun i=>A i h/A i g) (fun i=>B h i/B g i) hra hrb
  exact ⟨i,j,h,minorA3_ne_of_ratio_ne (ha i) (ha j) hra',
    (by simpa [minorA3,minorB3,mul_comm] using
      minorA3_ne_of_ratio_ne (A:=B.transpose) (hb i) (hb j) hrb'),Or.inl (hg i)⟩

theorem exists_perm_three (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ∃ e : Equiv.Perm (Fin 3), e 0=i ∧ e 1=j ∧ e 2=k := by
  let f := emb3 i j k hij hik hjk
  exact ⟨Equiv.ofBijective f ⟨f.injective,Finite.injective_iff_surjective.mp f.injective⟩,rfl,rfl,rfl⟩

theorem exists_other_labels3 (g : Fin 3) : ∃ h l : Fin 3,g≠h ∧ g≠l ∧ h≠l := by
  fin_cases g
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

theorem det_reorder3_ne [SafeCharFour K] (M : Matrix (Fin 3) (Fin 3) K)
    (hM : M.det≠0) {i j k g h l : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (hgh : g≠h) (hgl : g≠l) (hhl : h≠l) :
    (M.submatrix ![i,j,k] ![g,h,l]).det≠0 := by
  obtain ⟨e,he0,he1,he2⟩ := exists_perm_three i j k hij hik hjk
  obtain ⟨f,hf0,hf1,hf2⟩ := exists_perm_three g h l hgh hgl hhl
  have hh := (col_perm_det_ne_zero _ f).mpr ((row_perm_det_ne_zero M e).mpr hM)
  have he : (M.submatrix e id).submatrix id f = M.submatrix ![i,j,k] ![g,h,l] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.submatrix_apply,he0,he1,he2,hf0,hf1,hf2]
  exact he ▸ hh

/-- The three-row determinant gives the determinant of the two paired
minor vectors after a first pivot, up to the nonzero pivot factor. -/
theorem det_minorA3 (A : Matrix (Fin 3) (Fin 3) K) (i j k g h l : Fin 3) :
    minorA3 A i j g h * minorA3 A i k g l -
      minorA3 A i j g l * minorA3 A i k g h =
      A i g * (A.submatrix ![i,j,k] ![g,h,l]).det := by
  rw [Matrix.det_fin_three]
  simp [minorA3,Matrix.submatrix_apply]
  ring

theorem det_minorB3 (B : Matrix (Fin 3) (Fin 3) K) (i j k g h l : Fin 3) :
    minorB3 B i j g h * minorB3 B i k g l -
      minorB3 B i j g l * minorB3 B i k g h =
      B g i * (B.submatrix ![g,h,l] ![i,j,k]).det := by
  rw [Matrix.det_fin_three]
  simp [minorB3,Matrix.submatrix_apply]
  ring

theorem minorA3_border_relation (A : Matrix (Fin 3) (Fin 3) K) (i j k g h : Fin 3) :
    A i g * minorA3 A j k g h =
      A j g * minorA3 A i k g h - A k g * minorA3 A i j g h := by
  unfold minorA3
  ring

theorem minorB3_border_relation (B : Matrix (Fin 3) (Fin 3) K) (i j k g h : Fin 3) :
    B g i * minorB3 B j k g h =
      B g j * minorB3 B i k g h - B g k * minorB3 B i j g h := by
  unfold minorB3
  ring

/-- A dense-local triple with two active positions and one nonzero extra
factor also reaches a pair. No identity-product condition is imposed. -/
theorem dense_local3_reach_two [SafeCharFour K] (A B : Matrix (Fin 3) (Fin 3) K)
    (hA : A.det≠0) (hB : B.det≠0) {i j k g : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : A i g*B g i≠0) (hj : A j g*B g j≠0) (hk : A k g≠0∨B g k≠0) :
    ∃ i j h, LocalReach3 A B i j g h := by
  classical
  by_contra hn
  push_neg at hn
  obtain ⟨h,l,hgh,hgl,hhl⟩ := exists_other_labels3 g
  let ar : Matrix (Fin 2) (Fin 2) K := fun a b =>
    minorA3 A i (![j,k] a) g (![h,l] b)
  let br : Matrix (Fin 2) (Fin 2) K := fun a b =>
    minorB3 B i (![j,k] b) g (![h,l] a)
  have hAr : ar.det≠0 := by
    rw [Matrix.det_fin_two]
    change minorA3 A i j g h*minorA3 A i k g l -
      minorA3 A i j g l*minorA3 A i k g h≠0
    rw [det_minorA3]
    exact mul_ne_zero (mul_ne_zero_iff.mp hi).1 (det_reorder3_ne A hA hij hik hjk hgh hgl hhl)
  have hBr : br.det≠0 := by
    rw [Matrix.det_fin_two]
    change minorB3 B i j g h*minorB3 B i k g l -
      minorB3 B i k g h*minorB3 B i j g l≠0
    rw [mul_comm (minorB3 B i k g h),det_minorB3]
    exact mul_ne_zero (mul_ne_zero_iff.mp hi).2 (det_reorder3_ne B hB hgh hgl hhl hij hik hjk)
  have hinactive : ∀ d : Fin 2, ¬IsActive ar br d := by
    intro d hh
    obtain ⟨a,ha,hb⟩ := hh
    exact hn i (![j,k] a) (![h,l] d) ⟨ha,hb,Or.inl hi⟩
  have hc : Compatible2 ar br 0 1 := by
    constructor
    · simpa [detA2,Matrix.det_fin_two] using hAr
    · simpa [detB2,Matrix.det_fin_two] using hBr
  have hno2 : ¬Serial2 ar br := by rintro ⟨d,e,_,ha⟩; exact hinactive d ha
  obtain ⟨d,e,hd,he⟩ := offdiag_pair_of_noSerial2 hno2 hc
  rcases hk with hk | hk
  · let u : Fin 3 := ![h,l] d
    have hdA1 : minorA3 A i j g u≠0 := hd.1
    have hdA2 : minorA3 A i k g u=0 := hd.2.1
    have hdB1 : minorB3 B i j g u=0 := hd.2.2.1
    have hdB2 : minorB3 B i k g u≠0 := hd.2.2.2
    have hAz : minorA3 A j k g u≠0 := by
      intro hz
      have hh := minorA3_border_relation A i j k g u
      simp only [hz,hdA2,mul_zero,zero_sub] at hh
      exact mul_ne_zero hk hdA1 (neg_eq_zero.mp hh.symm)
    have hBz : minorB3 B j k g u≠0 := by
      intro hz
      have hh := minorB3_border_relation B i j k g u
      simp only [hz,hdB1,mul_zero,sub_zero] at hh
      exact mul_ne_zero (mul_ne_zero_iff.mp hj).2 hdB2 hh.symm
    exact hn j k u ⟨hAz,hBz,Or.inl hj⟩
  · let u : Fin 3 := ![h,l] e
    have hdA1 : minorA3 A i j g u=0 := he.1
    have hdA2 : minorA3 A i k g u≠0 := he.2.1
    have hdB1 : minorB3 B i j g u≠0 := he.2.2.1
    have hdB2 : minorB3 B i k g u=0 := he.2.2.2
    have hAz : minorA3 A j k g u≠0 := by
      intro hz
      have hh := minorA3_border_relation A i j k g u
      simp only [hz,hdA1,mul_zero,sub_zero] at hh
      exact mul_ne_zero (mul_ne_zero_iff.mp hj).1 hdA2 hh.symm
    have hBz : minorB3 B j k g u≠0 := by
      intro hz
      have hh := minorB3_border_relation B i j k g u
      simp only [hz,hdB2,mul_zero,zero_sub] at hh
      exact mul_ne_zero hk hdB1 (neg_eq_zero.mp hh.symm)
    exact hn j k u ⟨hAz,hBz,Or.inl hj⟩

end
end SafeSerialFour

#print axioms SafeSerialFour.dense_local3_reach_all
#print axioms SafeSerialFour.dense_local3_reach_two
