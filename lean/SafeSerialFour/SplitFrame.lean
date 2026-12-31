import SafeSerialFour.NormalizedLowB
import SafeSerialFour.DoubleDoubleMain
open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

structure SplitFrame (P : NormalizedPlane A B) (r s k l : Fin 4) (a b : K) : Prop where
  hrs : r≠s
  hrk : r≠k
  hrl : r≠l
  hsk : s≠k
  hsl : s≠l
  hkl : k≠l
  zr : P.z r=0
  zs : P.z s=0
  zk : P.z k=a
  zl : P.z l=b
  an : a≠0
  bn : b≠0
  ab : a≠b

structure SplitArc (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (r s k l : Fin 4) (a b : K) (g : J) where
  scale : K
  scale_ne : scale≠0
  Ar : A r g= -a*scale
  As : A s g= -a*scale
  Ak : A k g=0
  Al : A l g=(b-a)*scale
  Br : B g r≠0
  Bs : B g s=0
  Bk : B g k= -B g r
  Bl : B g l=0

namespace SplitFrame
variable {P : NormalizedPlane A B} {r s k l : Fin 4} {a b : K}
variable (S : SplitFrame P r s k l a b)
include S

theorem mirror : SplitFrame P s r l k b a :=
  ⟨Ne.symm S.hrs,S.hsl,S.hsk,S.hrl,S.hrk,Ne.symm S.hkl,S.zs,S.zr,S.zl,S.zk,S.bn,S.an,Ne.symm S.ab⟩

theorem singletonK {i : Fin 4} (he : P.z i=P.z k) : i=k := by
  rcases four_exhaust S.hrs (Ne.symm S.hrk) (Ne.symm S.hsk) (Ne.symm S.hrl) (Ne.symm S.hsl) S.hkl i with h|h|h|h
  · exact False.elim (S.an (by rw [h,S.zr,S.zk] at he; exact he.symm))
  · exact False.elim (S.an (by rw [h,S.zs,S.zk] at he; exact he.symm))
  · exact h
  · exact False.elim (S.ab (by rw [h,S.zl,S.zk] at he; exact he.symm))

theorem splitArc {g : J} (hg : Centered A B g r)
    (hAg : ∃ c : K,c≠0∧∀i,A i g=c*(P.z i-P.z k)) :
    Nonempty (SplitArc A B r s k l a b g) := by
  obtain ⟨c,hc,he⟩ := hAg
  have hrs' : P.z s≠P.z k := by rw [S.zs,S.zk]; exact Ne.symm S.an
  have hrl' : P.z l≠P.z k := by rw [S.zl,S.zk]; exact Ne.symm S.ab
  have hBs := NormalizedPlane.row_support A B P hg hc he s (Ne.symm S.hrs) hrs'
  have hBl := NormalizedPlane.row_support A B P hg hc he l (Ne.symm S.hrl) hrl'
  have hSum := P.row_sum g (hg.active A B)
  rw [sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,hBs,hBl,add_zero,add_zero] at hSum
  exact ⟨⟨c,hc,by rw [he,S.zr,S.zk]; ring,by rw [he,S.zs,S.zk]; ring,
    by rw [he,sub_self,mul_zero],by rw [he,S.zl,S.zk]; ring,
    (mul_ne_zero_iff.mp hg.1).2,hBs,by linear_combination hSum,hBl⟩⟩

/-- Singleton-centered label with zero on the double class. -/
structure Mix (P : NormalizedPlane A B) (r s k l : Fin 4) (a b : K) (d : J) where
  scale : K
  scale_ne : scale≠0
  Ar : A r d=0
  As : A s d=0
  Ak : A k d=a*scale
  Al : A l d=b*scale
  Bk : B d k≠0
  Bl : B d l=0
  Bsum : B d r+B d s+B d k=0

theorem mix_of_double {d : J} (hd : Centered A B d k)
    (hAd : ∃ c : K,c≠0∧∀i,A i d=c*(P.z i)) :
    Nonempty (Mix P r s k l a b d) := by
  obtain ⟨c,hc,he⟩ := hAd
  have hAl : A l d≠0 := by rw [he,S.zl]; exact mul_ne_zero hc S.bn
  have hBl : B d l=0 := by
    by_contra hn
    exact S.hkl (hd.2 l (mul_ne_zero hAl hn)).symm
  have hS := P.row_sum d (hd.active A B)
  rw [sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,hBl,add_zero] at hS
  exact ⟨⟨c,hc,by rw [he,S.zr,mul_zero],by rw [he,S.zs,mul_zero],
    by rw [he,S.zk,mul_comm],by rw [he,S.zl,mul_comm],(mul_ne_zero_iff.mp hd.1).2,hBl,hS⟩⟩

end SplitFrame

namespace SplitArc
variable {r s k l : Fin 4} {a b : K} {g : J}
variable (G : SplitArc A B r s k l a b g)
include G

theorem factor_active (ha : a≠0) : A r g*B g r≠0 := by
  rw [G.Ar]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) G.scale_ne) G.Br

theorem active (ha : a≠0) : IsActive A B g :=
  ⟨r,(mul_ne_zero_iff.mp (G.factor_active ha)).1,G.Br⟩

theorem cross_row (hrs : r≠s) (hrk : r≠k) (hrl : r≠l)
    (hsk : s≠k) (hsl : s≠l) (hkl : k≠l) (d : J) :
    (B*A) g d=B g r*(A r d-A k d) := by
  rw [Matrix.mul_apply,sum_four_distinct _ hrs hrk hrl hsk hsl hkl,G.Bs,G.Bk,G.Bl]
  ring

theorem cross_col (hrs : r≠s) (hrk : r≠k) (hrl : r≠l)
    (hsk : s≠k) (hsl : s≠l) (hkl : k≠l) (d : J) :
    (B*A) d g=G.scale*(-a*(B d r+B d s)+(b-a)*B d l) := by
  rw [Matrix.mul_apply,sum_four_distinct _ hrs hrk hrl hsk hsl hkl,G.Ar,G.As,G.Ak,G.Al]
  ring

end SplitArc
end
end SafeSerialFour.FinalRanks

#print axioms SafeSerialFour.FinalRanks.SplitFrame.splitArc
