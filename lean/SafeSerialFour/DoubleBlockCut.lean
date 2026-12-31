import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoubleBlocksBasic
open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

namespace BlockDonor
variable {g h : J} {i ip j jp : Fin 4}
variable (G : BlockDonor A B g i ip j jp) (H : BlockDonor A B h j jp i ip)
include G H

theorem pair_independent (hBgjp : B g jp≠0) :
    (¬∃ c : K,∀ t,A t h=c*A t g)∧(¬∃ c : K,∀ t,B h t=c*B g t) := by
  constructor
  · rintro ⟨c,hc⟩
    exact H.Ai (by rw [hc j,G.Aj,mul_zero])
  · rintro ⟨c,hc⟩
    have hc0 : c=0 := by
      have he := hc jp
      rw [H.Bip] at he
      exact (mul_eq_zero.mp he.symm).resolve_right hBgjp
    exact H.Bi (by rw [hc j,hc0,zero_mul])

theorem pair_absent [SafeCharFour K] (hMin : MinimumFailure A B)
    (hii : i≠ip) (hij : i≠j) (hij' : i≠jp) (hipj : ip≠j) (hipj' : ip≠jp) (hjj : j≠jp)
    (hBgJ : B g j≠0) (hBgJp : B g jp≠0) (hBhIp : B h ip≠0) : ¬PairViable A B g h := by
  intro hv
  have hne : g≠h := by
    intro he; exact H.Ai (he ▸ G.Aj)
  obtain ⟨E⟩ := pairEndpoint_of_viable hne hv
  have hR2 : (framePair A B g h).Reach ip j := by
    refine ⟨?_,Or.inr (Or.inr (mul_ne_zero H.Ai H.Bi))⟩
    change (A ip g*A j h-A ip h*A j g)*(B g ip*B h j-B g j*B h ip)≠0
    rw [G.Aip,G.Aj,G.Bip,zero_mul,mul_zero,sub_zero,zero_sub]
    exact mul_ne_zero (mul_ne_zero G.Ai H.Ai) (neg_ne_zero.mpr (mul_ne_zero hBgJ hBhIp))
  by_cases hBhI : B h i=0
  · have hR1 : (framePair A B g h).Reach i j := by
      refine ⟨?_,Or.inl (Or.inl (mul_ne_zero G.Ai G.Bi))⟩
      change (A i g*A j h-A i h*A j g)*(B g i*B h j-B g j*B h i)≠0
      rw [G.Aj,hBhI,mul_zero,mul_zero,sub_zero,sub_zero]
      exact mul_ne_zero (mul_ne_zero G.Ai H.Ai) (mul_ne_zero G.Bi H.Bi)
    have hm : (framePair A B g h).minorB j jp≠0 := by
      change B g j*B h jp-B g jp*B h j≠0
      rw [H.Bip,mul_zero,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hBgJp H.Bi)
    exact no_star_minorB E (minimum_noFlag A B hMin) (Ne.symm hij) (Ne.symm hipj) hjj
      hii hij' hipj' (PairData.reach_symm.mp hR1) (PairData.reach_symm.mp hR2) hm
  · have hR1 : (framePair A B g h).Reach i jp := by
      refine ⟨?_,Or.inl (Or.inl (mul_ne_zero G.Ai G.Bi))⟩
      change (A i g*A jp h-A i h*A jp g)*(B g i*B h jp-B g jp*B h i)≠0
      rw [G.Ajp,H.Aip,H.Bip,mul_zero,mul_zero,sub_zero,zero_sub]
      exact mul_ne_zero (mul_ne_zero G.Ai H.Ai) (neg_ne_zero.mpr (mul_ne_zero hBgJp hBhI))
    exact no_disjoint_reach_B A B hMin E hipj (Ne.symm hii) hipj'
      (Ne.symm hij) hjj hij' G.Bip hBgJ G.Bi hBgJp hR2 hR1

theorem colpair_equalities {v : Fin 4→K}
    (hv : v∈pairPlane (fun t=>A t g) (fun t=>A t h)) : v i=v ip∧v j=v jp := by
  obtain ⟨a,b,he⟩ := (pairPlane_mem_iff _ _ _).mp hv
  constructor
  · rw [he i,he ip,G.Aip,H.Aj,H.Ajp]
  · rw [he j,he jp,G.Aj,G.Ajp,H.Aip]

theorem colpair_contains (hii : i≠ip) (hij : i≠j) (hij' : i≠jp)
    (hipj : ip≠j) (hipj' : ip≠jp) (hjj : j≠jp)
    {v : Fin 4→K} (hp : v i=v ip) (hq : v j=v jp) :
    v∈pairPlane (fun t=>A t g) (fun t=>A t h) := by
  apply (pairPlane_mem_iff _ _ _).mpr
  refine ⟨v i/A i g,v j/A j h,fun t=>?_⟩
  rcases four_exhaust hii (Ne.symm hij) (Ne.symm hipj) (Ne.symm hij') (Ne.symm hipj') hjj t with he|he|he|he
  · rw [he,H.Aj,mul_zero,add_zero,div_mul_cancel₀ _ G.Ai]
  · rw [he,G.Aip,H.Ajp,mul_zero,add_zero,div_mul_cancel₀ _ G.Ai,←hp]
  · rw [he,G.Aj,mul_zero,zero_add,div_mul_cancel₀ _ H.Ai]
  · rw [he,G.Ajp,H.Aip,mul_zero,zero_add,div_mul_cancel₀ _ H.Ai,←hq]

theorem noPure_colpair (hii : i≠ip) (hij : i≠j) (hij' : i≠jp)
    (hipj : ip≠j) (hipj' : ip≠jp) (hjj : j≠jp) :
    NoPurePlane (pairPlane (fun t=>A t g) (fun t=>A t h)) := by
  intro v hv t ht
  obtain ⟨hp,hq⟩ := G.colpair_equalities H hv
  rcases four_exhaust hii (Ne.symm hij) (Ne.symm hipj) (Ne.symm hij') (Ne.symm hipj') hjj t with he|he|he|he
  · exact ⟨ip,he.symm ▸ Ne.symm hii,by simpa [he,←hp] using ht⟩
  · exact ⟨i,he.symm ▸ hii,by simpa [he,hp] using ht⟩
  · exact ⟨jp,he.symm ▸ Ne.symm hjj,by simpa [he,←hq] using ht⟩
  · exact ⟨j,he.symm ▸ hjj,by simpa [he,hq] using ht⟩

/-- The active-block cut yields an inactive contributor whose row belongs
to the two chosen active rows and whose pairing with every active column
is nonzero. The explicit radical has vanishing sum on each of the blocks. -/
theorem block_cut_contributor [SafeCharFour K] (hMin : MinimumFailure A B)
    (hTrace : AllActiveTraced A B) (hTriple : AllActiveTripleZero A B)
    (hEq : ∀ n,IsActive A B n→ A i n=A ip n∧A j n=A jp n)
    (hii : i≠ip) (hij : i≠j) (hij' : i≠jp)
    (hipj : ip≠j) (hipj' : ip≠jp) (hjj : j≠jp)
    (hBgJ : B g j≠0) (hBgJp : B g jp≠0) (hBhIp : B h ip≠0) :
    ∃ d,¬IsActive A B d ∧ (∃ a b : K,∀ t,B d t=a*B g t+b*B h t) ∧
      (∀n,IsActive A B n→(B*A) d n≠0) ∧
      evalRow A.transpose d (fun t=>B h j*B g t+B g i*B h t)≠0 := by
  let phi : Fin 4→K := fun t=>B h j*B g t+B g i*B h t
  have hpNe : phi≠0 := by
    intro he
    have hz := congrFun he jp
    change B h j*B g jp+B g i*B h jp=0 at hz
    rw [H.Bip,mul_zero,add_zero] at hz
    exact mul_ne_zero H.Bi hBgJp hz
  have hpMem : phi∈pairPlane (fun t=>B g t) (fun t=>B h t) :=
    (pairPlane_mem_iff _ _ _).mpr ⟨B h j,B g i,fun _=>rfl⟩
  have hpOrth (n : J) (hn : IsActive A B n) : evalRow A.transpose n phi=0 := by
    obtain ⟨he1,he2⟩ := hEq n hn
    rw [evalRow,sum_four_distinct _ hii hij hij' hipj hipj' hjj]
    simp only [Matrix.transpose_apply,phi,G.Bip,H.Bip,he1,he2]
    linear_combination B h j*A jp n*G.Bsum+B g i*A ip n*H.Bsum
  obtain ⟨d,hd⟩ : ∃d,evalRow A.transpose d phi≠0 := by
    by_contra hn
    push_neg at hn
    apply hpNe
    have he : B.transpose*A.transpose=1 := by rw [←Matrix.transpose_mul,hMin.1,Matrix.transpose_one]
    rw [identity_reconstruct B.transpose A.transpose he phi]
    simp [hn]
  obtain ⟨hIndA,hIndB⟩ := G.pair_independent H hBgJp
  have hAbsent := G.pair_absent H hMin hii hij hij' hipj hipj' hjj hBgJ hBgJp hBhIp
  obtain ⟨hdW,hdIn,hdN⟩ := lowB_cut A B hMin hTrace hTriple G.active H.active hIndA hIndB
    (fun n hn=>G.colpair_contains H hii hij hij' hipj hipj' hjj (hEq n hn).1 (hEq n hn).2)
    (G.noPure_colpair H hii hij hij' hipj hipj' hjj) hAbsent phi hpNe hpMem hpOrth d hd
  exact ⟨d,hdIn,(pairPlane_mem_iff _ _ _).mp hdW,hdN,hd⟩

end BlockDonor
end
end SafeSerialFour

#print axioms SafeSerialFour.BlockDonor.pair_absent
#print axioms SafeSerialFour.BlockDonor.block_cut_contributor
