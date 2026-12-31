import SafeSerialFour.SingletonChart

open scoped BigOperators Matrix
open SafeSerialFour.FinalRanks
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem plane_arrow_at
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    (P : NormalizedPlane A B) (zd : Function.Injective P.z)
    {d : J} (hd : IsActive A B d) :
    ∃ i j : Fin 4,i≠j ∧ Centered A B d i ∧ HasRep A B d (Arrow P.z i j) := by
  obtain ⟨i,j,c,center,zne,cn,hs⟩ := P.column_shape d hd
  have ij : i≠j := fun h=>zne (congrArg P.z h)
  have bz (k : Fin 4) (ki : k≠i) (kj : k≠j) : B d k=0 :=
    P.row_support A B center cn hs k ki (fun h=>kj (zd h))
  obtain ⟨k,ki,kj⟩ := (show ∀i j:Fin 4,∃k,k≠i∧k≠j by decide) i j
  obtain ⟨l,il,jl,kl⟩ := PairData.exists_fourth i j k ij ki.symm kj.symm
  have total := P.row_sum d hd
  rw [sum4_order (B d) ij ki.symm il kj.symm jl kl,bz k ki kj,bz l il.symm jl.symm,add_zero,add_zero] at total
  have bj : B d j= -B d i := by linear_combination total
  refine ⟨i,j,ij,center,⟨c,B d i,cn,(mul_ne_zero_iff.mp center.1).2,hs,?_⟩⟩
  intro r
  rw [two_vec (B d) i j ij bz r,bj]
  change B d i*e i r+(-B d i)*e j r=B d i*(e i r-e j r)
  ring

theorem plane_all_arrows {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    (P : NormalizedPlane A B) (zd : Function.Injective P.z) : AllArrows A B P.z := by
  intro d hd
  obtain ⟨i,j,ij,_,H⟩ := plane_arrow_at P zd hd
  exact ⟨i,j,ij,H⟩

theorem plane_chosen {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    (P : NormalizedPlane A B) (zd : Function.Injective P.z) (hAB : A*B=1) :
    ∃ f : Fin 4→Fin 4,∃ n : Fin 4→J,Chosen A B P.z f n := by
  classical
  have ex (i : Fin 4) : ∃ d : J,∃ j : Fin 4,j≠i ∧ HasRep A B d (Arrow P.z i j) := by
    obtain ⟨d,hi⟩ := centered_exists A B hAB P.n1 i
    obtain ⟨r,j,rj,hr,H⟩ := plane_arrow_at P zd (hi.active A B)
    have eq := hi.2 r hr.1
    exact ⟨d,j,by rw [←eq]; exact rj.symm,eq ▸ H⟩
  choose n f hfl hrep using ex
  exact ⟨f,n,zd,hfl,hrep⟩

def PairMix (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) : Prop :=
  ∀ i j : Fin 4,i≠j→∃ d : J,IsActive A B d∧B d i+B d j≠0

theorem PairMix.relabel {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    (mix : PairMix A B) (p : Equiv.Perm (Fin 4)) :
    PairMix (chartA A p (fun _=>1)) (chartB B p (fun _=>1)) := by
  intro i j ij
  obtain ⟨d,⟨r,ar,br⟩,h⟩ := mix (p i) (p j) (p.injective.ne ij)
  exact ⟨d,⟨p.symm r,by simpa using ar,by simpa using br⟩,by simpa using h⟩

theorem plane_pair_mix {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    (P : NormalizedPlane A B) : PairMix A B := by
  intro i j ij
  by_contra hn
  push_neg at hn
  obtain ⟨k,ki,kj⟩ := (show ∀i j:Fin 4,∃k,k≠i∧k≠j by decide) i j
  obtain ⟨l,il,jl,kl⟩ := PairData.exists_fourth i j k ij ki.symm kj.symm
  let M : Matrix (Fin 4) (Fin 2) K := fun r s=>
    if s=0 then e i r-e j r else e k r-e l r
  have sub : rowSpace A B≤LinearMap.range M.mulVecLin := by
    unfold rowSpace
    apply Submodule.span_le.mpr
    rintro _ ⟨d,rfl⟩
    have hd := (mem_activeSet A B d.val).mp d.property
    have h1 := hn d.val hd
    have h2 := P.row_sum d.val hd
    rw [sum4_order (B d.val) ij ki.symm il kj.symm jl kl,h1,zero_add] at h2
    have jval : B d.val j= -B d.val i := by linear_combination h1
    have lval : B d.val l= -B d.val k := by linear_combination h2
    refine ⟨![B d.val i,B d.val k],?_⟩
    funext r
    change (∑ t:Fin 2,M r t*(![B d.val i,B d.val k] : Fin 2→K) t)=B d.val r
    rw [Fin.sum_univ_two]
    rcases four_exhaust (r:=i) (s:=j) (i:=k) (j:=l) ij ki kj il.symm jl.symm kl r with h|h|h|h
    · simp [h,M,e,ij,ij.symm,ki,ki.symm,il,il.symm]
    · simp [h,M,e,ij,ij.symm,kj,kj.symm,jl,jl.symm,jval]
    · simp [h,M,e,ki,ki.symm,kj,kj.symm,kl,kl.symm]
    · simp [h,M,e,il,il.symm,jl,jl.symm,kl,kl.symm,lval]
  have lo := Submodule.finrank_mono sub
  change Module.finrank K (rowSpace A B)≤M.rank at lo
  rw [P.rankB] at lo
  have hi := Matrix.rank_le_card_width M
  rw [Fintype.card_fin] at hi
  omega

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.plane_all_arrows
#print axioms SafeSerialFour.FinalCert.plane_chosen
#print axioms SafeSerialFour.FinalCert.plane_pair_mix
