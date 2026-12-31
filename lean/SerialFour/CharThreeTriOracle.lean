import SerialFour.CharThreeTriFrame

open Matrix
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K]

/-- Exact consequences of rank-two purity on two paired vectors.
Zero factors are allowed. -/
structure TwoShape (a b c d : K) : Prop where
  col_dense : a≠0 → b≠0 → c=0 ∧ d=0
  row_dense : c≠0 → d≠0 → a=0 ∧ b=0
  active0 : a≠0 → c≠0 → b=0 ∧ d=0
  active1 : b≠0 → d≠0 → a=0 ∧ c=0

theorem scaled_two_shape (U : Matrix (Fin 2) J K) (V : Matrix J (Fin 2) K)
    (hNo : ¬Serial2 U V) (hC : ∃ g h,Compatible2 U V g h)
    (e : J) (a b c d α β : K) (ha : α≠0) (hb : β≠0)
    (hu0 : U 0 e=a*α) (hu1 : U 1 e=b*α)
    (hv0 : V e 0=c*β) (hv1 : V e 1=d*β) : TwoShape a b c d := by
  have hU0 : U 0 e≠0 ↔ a≠0 := by rw [hu0,mul_ne_zero_iff]; simp [ha]
  have hU1 : U 1 e≠0 ↔ b≠0 := by rw [hu1,mul_ne_zero_iff]; simp [ha]
  have hV0 : V e 0≠0 ↔ c≠0 := by rw [hv0,mul_ne_zero_iff]; simp [hb]
  have hV1 : V e 1≠0 ↔ d≠0 := by rw [hv1,mul_ne_zero_iff]; simp [hb]
  constructor
  · intro han hbn
    constructor
    · by_contra hcn
      have hp := pure2_of_noSerial2 hNo hC
        (show IsBilateral U V e from ⟨⟨0,hU0.mpr han⟩,⟨0,hV0.mpr hcn⟩⟩)
      exact hp.1.elim (hU0.mpr han) (hU1.mpr hbn)
    · by_contra hdn
      have hp := pure2_of_noSerial2 hNo hC
        (show IsBilateral U V e from ⟨⟨0,hU0.mpr han⟩,⟨1,hV1.mpr hdn⟩⟩)
      exact hp.1.elim (hU0.mpr han) (hU1.mpr hbn)
  · intro hcn hdn
    constructor
    · by_contra han
      have hp := pure2_of_noSerial2 hNo hC
        (show IsBilateral U V e from ⟨⟨0,hU0.mpr han⟩,⟨0,hV0.mpr hcn⟩⟩)
      exact hp.2.elim (hV0.mpr hcn) (hV1.mpr hdn)
    · by_contra hbn
      have hp := pure2_of_noSerial2 hNo hC
        (show IsBilateral U V e from ⟨⟨1,hU1.mpr hbn⟩,⟨0,hV0.mpr hcn⟩⟩)
      exact hp.2.elim (hV0.mpr hcn) (hV1.mpr hdn)
  · intro han hcn
    have hp := pure2_of_noSerial2 hNo hC
      (show IsBilateral U V e from ⟨⟨0,hU0.mpr han⟩,⟨0,hV0.mpr hcn⟩⟩)
    constructor
    · by_contra hbn
      exact (hU1.mpr hbn) (hp.1.resolve_left (hU0.mpr han))
    · by_contra hdn
      exact (hV1.mpr hdn) (hp.2.resolve_left (hV0.mpr hcn))
  · intro hbn hdn
    have hp := pure2_of_noSerial2 hNo hC
      (show IsBilateral U V e from ⟨⟨1,hU1.mpr hbn⟩,⟨1,hV1.mpr hdn⟩⟩)
    constructor
    · by_contra han
      exact (hU0.mpr han) (hp.1.resolve_right (hU1.mpr hbn))
    · by_contra hcn
      exact (hV0.mpr hcn) (hp.2.resolve_right (hV1.mpr hdn))

/-- All cross-pivot equations expressed in the eight normalized ratios:
x,y,u,v for the last-active donor and x',y',u',v' for the
reverse-transpose first-active donor. -/
structure CrossOracle (lam x y u v x' y' u' v' : K) : Prop where
  lastShape : TwoShape (1-u'*x) (v'-u'*y) (1-x'*u) (y'-x'*v)
  firstShape : TwoShape (y-x*v') (1-x*u') (v-u*y') (1-u*x')
  lastComp0 : 1+(y-1)*v≠0 → (1-u'*x)*(1-x'*u)=0

variable [Fintype J]
namespace TriFrame
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K} {lam : K}
variable (T : TriFrame A B lam)
include T

theorem last_project {g e : J} (hg : lastActive A B g) (he : firstActive A B e) :
    pivotA A 2 g 0 e=(1-fu A e*lx A g)*A 0 e ∧
    pivotA A 2 g 1 e=(fv A e-fu A e*ly A g)*A 0 e ∧
    pivotB B 2 g e 0=(1-fx B e*lu B g)*B e 0 ∧
    pivotB B 2 g e 1=(fy B e-fx B e*lv B g)*B e 0 := by
  obtain ⟨hb2,hb1,ha2,ha1⟩ := T.first_entries he
  constructor
  · change A 0 e-lx A g*A 2 e=_
    rw [ha2]
    ring
  · constructor
    · change A 1 e-ly A g*A 2 e=_
      rw [ha1,ha2]
      ring
    · constructor
      · change B e 0-B e 2*lu B g=_
        rw [hb2]
        ring
      · change B e 1-B e 2*lv B g=_
        rw [hb1,hb2]
        ring

theorem first_project {g e : J} (hg : lastActive A B g) (he : firstActive A B e) :
    pivotA A 0 e 0 g=(ly A g-lx A g*fv A e)*A 2 g ∧
    pivotA A 0 e 1 g=(1-lx A g*fu A e)*A 2 g ∧
    pivotB B 0 e g 0=(lv B g-lu B g*fy B e)*B g 2 ∧
    pivotB B 0 e g 1=(1-lu B g*fx B e)*B g 2 := by
  obtain ⟨ha0,ha1,hb0,hb1⟩ := T.last_entries hg
  constructor
  · change A 1 g-fv A e*A 0 g=_
    rw [ha1,ha0]
    ring
  · constructor
    · change A 2 g-fu A e*A 0 g=_
      rw [ha0]
      ring
    · constructor
      · change B g 1-B g 0*fy B e=_
        rw [hb1,hb0]
        ring
      · change B g 2-B g 0*fx B e=_
        rw [hb0]
        ring

theorem cross_oracle {g e : J} (hg : lastActive A B g) (he : firstActive A B e) :
    CrossOracle lam (lx A g) (ly A g) (lu B g) (lv B g)
      (fx B e) (fy B e) (fu A e) (fv A e) := by
  obtain ⟨ha0,ha1,hb0,hb1⟩ := T.last_project hg he
  obtain ⟨hc0,hc1,hd0,hd1⟩ := T.first_project hg he
  constructor
  · exact scaled_two_shape _ _ (no_pivot_serial2 T.noSerial hg.1 hg.2) (T.last_pair hg)
      e _ _ _ _ _ _ he.1 he.2 ha0 ha1 hb0 hb1
  · exact scaled_two_shape _ _ (no_pivot_serial2 T.noSerial he.1 he.2) (T.first_pair he)
      g _ _ _ _ _ _ hg.1 hg.2 hc0 hc1 hd0 hd1
  · intro hn
    have hdiag : (pivotA A 2 g*pivotB B 2 g) 1 1≠0 := by rwa [T.diag_last1]
    have hz := residual_inactive_at_comp (no_pivot_serial2 T.noSerial hg.1 hg.2)
      (T.last_pair hg) (by decide : (0:Fin 2)≠1) hdiag e
    rw [ha0,hb0] at hz
    by_contra hne
    obtain ⟨hnA,hnB⟩ := mul_ne_zero_iff.mp hne
    exact mul_ne_zero (mul_ne_zero hnA he.1) (mul_ne_zero hnB he.2) hz

end TriFrame
end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.TriFrame.cross_oracle
