import SafeSerialFour.SafeCharFour
import SafeSerialFour.NormalizedDoubleBlock
open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

namespace NormalizedPlane
variable (P : NormalizedPlane A B)
include P

theorem reciprocal_row_prop {g p : J} {r s k l : Fin 4}
    (G : BlockDonor A B g r s k l) (H : BlockDonor A B p k l r s)
    (hG : B g l=0) (hH : B p s=0)
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l) :
    ∃ c : K,∀i,B p i=c*B g i := by
  have Gk : B g k= -B g r := by linear_combination G.Bsum-hG
  have Hr : B p r= -B p k := by linear_combination H.Bsum-hH
  refine ⟨-B p k/B g r,fun i=>?_⟩
  rcases four_exhaust hrs (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl) (Ne.symm hsl) hkl i with he|he|he|he
  · rw [he,Hr,div_mul_cancel₀ _ G.Bi]
  · rw [he,hH,G.Bip,mul_zero]
  · rw [he,Gk]; field_simp [G.Bi]
  · rw [he,H.Bip,hG,mul_zero]

theorem reciprocal_rank_impossible [SafeCharFour K] {g h p q : J} {r s k l : Fin 4}
    (G : BlockDonor A B g r s k l) (H : BlockDonor A B h s r l k)
    (R : BlockDonor A B p k l r s) (S : BlockDonor A B q l k s r)
    (Bg : B g l=0) (Bh : B h k=0) (Bp : B p s=0) (Bq : B q r=0)
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hAll : ∀d,IsActive A B d→d=g∨d=h∨d=p∨d=q) : False := by
  obtain ⟨a,ha⟩ := P.reciprocal_row_prop G R Bg Bp hrs hrk hrl hsk hsl hkl
  obtain ⟨b,hb⟩ := P.reciprocal_row_prop H S Bh Bq (Ne.symm hrs) hsl hsk hrl hrk (Ne.symm hkl)
  have hle : rowSpace A B≤pairPlane (fun i=>B g i) (fun i=>B h i) := by
    unfold rowSpace
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨d,hd⟩,rfl⟩
    have hAct := (mem_activeSet A B d).mp hd
    rcases hAll d hAct with he|he|he|he
    · subst d
      exact pairPlane_left _ _
    · subst d
      exact pairPlane_right _ _
    · subst d
      apply (pairPlane_mem_iff _ _ _).mpr
      exact ⟨a,0,fun i=>by simpa [rowBlock] using ha i⟩
    · subst d
      apply (pairPlane_mem_iff _ _ _).mpr
      exact ⟨0,b,fun i=>by simpa [rowBlock] using hb i⟩
  have hind : ¬∃ c : K,∀i,B h i=c*B g i := by
    rintro ⟨c,hc⟩
    exact H.Bi (by rw [hc s,G.Bip,mul_zero])
  have hgNe : (fun i=>B g i)≠0 := fun he=>G.Bi (congrFun he r)
  have he := Submodule.finrank_mono hle
  rw [P.rankB,pairPlane_finrank _ _ hgNe hind] at he
  omega

/-- Both double classes impossible once the first center has its target
in the chosen opposite position. -/
theorem double_double_oriented [SafeCharFour K] (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    {r s k l : Fin 4} {g : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hzP : P.z r=P.z s) (hzQ : P.z k=P.z l) (hzPQ : P.z r≠P.z k)
    (G : BlockDonor A B g r s k l) (Bg : B g l=0) : False := by
  have hTrace := P.n1.noO A B
  obtain ⟨h,hh⟩ := centered_exists A B hMin.1 P.n1 s
  obtain ⟨p,hp⟩ := centered_exists A B hMin.1 P.n1 k
  obtain ⟨q,hq⟩ := centered_exists A B hMin.1 P.n1 l
  have hsK : P.z s≠P.z l := by rw [←hzP,←hzQ]; exact hzPQ
  have hRk : P.z k≠P.z r := Ne.symm hzPQ
  have hRl : P.z l≠P.z s := Ne.symm hsK
  have H0 := P.block_of_center (Ne.symm hrs) hsk hsl hrk hrl hkl hzP.symm hzQ
    (by rw [←hzP]; exact hzPQ) hh
  have Bh : B h k=0 := by
    rcases P.block_target hMin hTriple (Ne.symm hrs) hsk hsl hrk hrl hkl hzP.symm hzQ
      (by rw [←hzP]; exact hzPQ) hh with he|he
    · exact he
    · exact False.elim (G.same_target_impossible hMin hTrace H0 Bg he hrs hrk hrl hsk hsl hkl)
  have H := H0.swapOpp
  have R0 := P.block_of_center hkl (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl) (Ne.symm hsl) hrs
    hzQ hzP hRk hp
  have S0 := P.block_of_center (Ne.symm hkl) (Ne.symm hrl) (Ne.symm hsl) (Ne.symm hrk) (Ne.symm hsk)
    hrs hzQ.symm hzP (by rw [←hzQ]; exact hRk) hq
  have U_g (d : J) : Centered A B d r → d=g := P.target_unique hMin hTriple hrs hrk hrl hsk hsl hkl hzP hzQ hzPQ G H Bg Bh
  have U_h (d : J) : Centered A B d s → d=h := P.target_unique hMin hTriple (Ne.symm hrs) hsl hsk hrl hrk (Ne.symm hkl)
    hzP.symm hzQ.symm hsK H G Bh Bg
  by_cases Bp : B p r=0
  · have Bq : B q s=0 := by
      rcases P.block_target hMin hTriple (Ne.symm hkl) (Ne.symm hrl) (Ne.symm hsl) (Ne.symm hrk)
        (Ne.symm hsk) hrs hzQ.symm hzP (by rw [←hzQ]; exact hRk) hq with he|he
      · exact False.elim (R0.swapOpp.same_target_impossible hMin hTrace S0.swapOpp Bp he
          hkl (Ne.symm hsk) (Ne.symm hrk) (Ne.symm hsl) (Ne.symm hrl) (Ne.symm hrs))
      · exact he
    have U_p (d : J) : Centered A B d k → d=p := P.target_unique hMin hTriple hkl (Ne.symm hsk) (Ne.symm hrk) (Ne.symm hsl)
      (Ne.symm hrl) (Ne.symm hrs) hzQ hzP.symm (by rw [←hzP]; exact hRk)
      R0.swapOpp S0 Bp Bq
    have U_q (d : J) : Centered A B d l → d=q := P.target_unique hMin hTriple (Ne.symm hkl) (Ne.symm hrl) (Ne.symm hsl)
      (Ne.symm hrk) (Ne.symm hsk) hrs hzQ.symm hzP (by rw [←hzQ]; exact hRk)
      S0 R0.swapOpp Bq Bp
    have hAll (d : J) (hd : IsActive A B d) : d=g∨d=h∨d=p∨d=q := by
      obtain ⟨i,hi⟩ := P.n1 d hd
      rcases four_exhaust hrs (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl) (Ne.symm hsl) hkl i with he|he|he|he
      · exact Or.inl (U_g d (he ▸ hi))
      · exact Or.inr (Or.inl (U_h d (he ▸ hi)))
      · exact Or.inr (Or.inr (Or.inl (U_p d (he ▸ hi))))
      · exact Or.inr (Or.inr (Or.inr (U_q d (he ▸ hi))))
    let C : CycleBlockData A B r s k l g h p q := ⟨hrs,hrk,hrl,hsk,hsl,hkl,G,H,R0.swapOpp,S0,Bg,Bh,Bp,Bq⟩
    exact C.impossible hMin hTrace hAll
      (P.centered_coefficient_one hMin U_g) (P.centered_coefficient_one hMin U_h)
      (P.centered_coefficient_one hMin U_p) (P.centered_coefficient_one hMin U_q)
  · have Bp' : B p s=0 := by
      rcases P.block_target hMin hTriple hkl (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl)
        (Ne.symm hsl) hrs hzQ hzP hRk hp with he|he
      · contradiction
      · exact he
    have Bq : B q r=0 := by
      rcases P.block_target hMin hTriple (Ne.symm hkl) (Ne.symm hrl) (Ne.symm hsl) (Ne.symm hrk)
        (Ne.symm hsk) hrs hzQ.symm hzP (by rw [←hzQ]; exact hRk) hq with he|he
      · exact he
      · exact False.elim (R0.same_target_impossible hMin hTrace S0 Bp' he hkl
          (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl) (Ne.symm hsl) hrs)
    have U_p (d : J) : Centered A B d k → d=p := P.target_unique hMin hTriple hkl (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl)
      (Ne.symm hsl) hrs hzQ hzP hRk R0 S0.swapOpp Bp' Bq
    have U_q (d : J) : Centered A B d l → d=q := P.target_unique hMin hTriple (Ne.symm hkl) (Ne.symm hsl) (Ne.symm hrl)
      (Ne.symm hsk) (Ne.symm hrk) (Ne.symm hrs) hzQ.symm hzP.symm hRl S0.swapOpp R0 Bq Bp'
    have hAll (d : J) (hd : IsActive A B d) : d=g∨d=h∨d=p∨d=q := by
      obtain ⟨i,hi⟩ := P.n1 d hd
      rcases four_exhaust hrs (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl) (Ne.symm hsl) hkl i with he|he|he|he
      · exact Or.inl (U_g d (he ▸ hi))
      · exact Or.inr (Or.inl (U_h d (he ▸ hi)))
      · exact Or.inr (Or.inr (Or.inl (U_p d (he ▸ hi))))
      · exact Or.inr (Or.inr (Or.inr (U_q d (he ▸ hi))))
    exact P.reciprocal_rank_impossible G H R0 S0.swapOpp Bg Bh Bp' Bq hrs hrk hrl hsk hsl hkl hAll

theorem no_double_double_rank3 [SafeCharFour K] (hMin : MinimumFailure A B)
    (hTriple : AllActiveTripleZero A B) (hz0 : P.z 0=0) (hz1 : P.z 1=0)
    (hz2 : P.z 2=1) (hz3 : P.z 3=1) : False := by
  obtain ⟨g,hg⟩ := centered_exists A B hMin.1 P.n1 0
  have hZP : P.z 0=P.z 1 := hz0.trans hz1.symm
  have hZQ : P.z 2=P.z 3 := hz2.trans hz3.symm
  have hZ : P.z 0≠P.z 2 := by rw [hz0,hz2]; exact zero_ne_one
  have G := P.block_of_center (i:=0) (ip:=1) (j:=2) (jp:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hZP hZQ hZ hg
  rcases P.block_target hMin hTriple (i:=0) (ip:=1) (j:=2) (jp:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hZP hZQ hZ hg with he|he
  · exact P.double_double_oriented hMin hTriple (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hZP hZQ.symm (by rw [hz0,hz3]; exact zero_ne_one) G.swapOpp he
  · exact P.double_double_oriented hMin hTriple (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hZP hZQ hZ G he

end NormalizedPlane
end
end SafeSerialFour.FinalRanks

#print axioms SafeSerialFour.FinalRanks.NormalizedPlane.no_double_double_rank3
