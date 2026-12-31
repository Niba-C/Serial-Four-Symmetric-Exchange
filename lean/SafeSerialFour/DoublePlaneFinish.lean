import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoublePlanePartner

open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks
noncomputable section
open Classical
variable {K J:Type} [Field K] [Fintype J] [DecidableEq J]
namespace DoubleGrid
variable {A:Matrix (Fin 4) J K} {B:Matrix J (Fin 4) K} (D:DoubleGrid A B)
include D

theorem serial_of_grid [SafeCharFour K] (hMin:MinimumFailure A B) (hN1:N1Frame A B) :
    SerialFlag A B := by
  obtain ⟨x,xA,xB⟩:=D.partner_at_j hMin hN1
  obtain ⟨y,yA',yB'⟩:=D.reverse.partner_at_j hMin hN1
  have yA:PureSupport (fun r=>A r y) D.i:=yA'
  have yB:PureSupport (fun r=>B y r) D.l:=yB'
  have gAk:=D.gA.zero D.k D.ik.symm D.jk.symm
  have gAl:=D.gA.zero D.l D.il.symm D.jl.symm
  have qAi:=D.qA.zero D.i D.il D.ik
  have qAj:=D.qA.zero D.j D.jl D.jk
  have gBj:=D.gB.zero D.j D.ij.symm D.jk
  have gBl:=D.gB.zero D.l D.il.symm D.kl.symm
  have qBi:=D.qB.zero D.i D.il D.ij
  have qBk:=D.qB.zero D.k D.kl D.jk.symm
  have xAi:=xA.zero D.i D.il
  have xAk:=xA.zero D.k D.kl
  have xAj:=xA.zero D.j D.jl
  have xBl:=xB.zero D.l D.il.symm
  have xBk:=xB.zero D.k D.ik.symm
  have xBj:=xB.zero D.j D.ij.symm
  have yAl:=yA.zero D.l D.il.symm
  have yAk:=yA.zero D.k D.ik.symm
  have yAj:=yA.zero D.j D.ij.symm
  have yBi:=yB.zero D.i D.il
  have yBk:=yB.zero D.k D.kl
  have yBj:=yB.zero D.j D.jl
  have h2:(framePair A B D.g D.q).pairWeight D.i D.l≠0:=by
    simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,qAi,gAl,qBi,gBl,
      D.gA.nzI,D.qA.nzI,D.gB.nzI,D.qB.nzI,mul_ne_zero_iff]
  have h3:PairedTriple A B D.i D.l D.k D.g D.q x:=by
    constructor
    · have he:(A.submatrix (![D.i,D.l,D.k]:Fin 3→Fin 4) ![D.g,D.q,x]).det=
        -(A D.i D.g*A D.l x*A D.k D.q):=by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,gAk,gAl,qAi,xAi,xAk] <;> ring
      rw [he]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero D.gA.nzI xA.nz) D.qA.nzJ)
    · have he:(B.submatrix (![D.g,D.q,x]:Fin 3→J) ![D.i,D.l,D.k]).det=
        -(B D.g D.k*B D.q D.l*B x D.i):=by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,gBl,qBi,qBk,xBl,xBk] <;> ring
      rw [he]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero D.gB.nzJ D.qB.nzI) xB.nz)
  have h4:PairedFull A B D.g D.q x y:=by
    obtain ⟨e,he0,he1,he2,he3⟩:=PairData.exists_perm_four D.i D.l D.k D.j D.il D.ik D.ij D.kl.symm D.jl.symm D.jk.symm
    have heA:((A.submatrix id (![D.g,D.q,x,y]:Fin 4→J)).submatrix e id).det=
        A D.i y*A D.l x*A D.k D.q*A D.j D.g := by
      rw [det_four]
      simp [Matrix.submatrix_apply,he0,he1,he2,he3,gAk,gAl,qAi,qAj,xAi,xAk,xAj,yAl,yAk,yAj] <;> ring
    have heB:((B.submatrix (![D.g,D.q,x,y]:Fin 4→J) id).submatrix id e).det=
        B D.g D.k*B D.q D.j*B x D.i*B y D.l := by
      change (B.submatrix (![D.g,D.q,x,y]:Fin 4→J) e).det =
        B D.g D.k*B D.q D.j*B x D.i*B y D.l
      rw [det_four]
      simp [Matrix.submatrix_apply,he0,he1,he2,he3,gBj,gBl,qBi,qBk,xBl,xBk,xBj,yBi,yBk,yBj] <;> ring
    constructor
    · apply (row_perm_det_ne_zero _ e).mp
      rw [heA]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero yA.nz xA.nz) D.qA.nzJ) D.gA.nzJ
    · apply (col_perm_det_ne_zero _ e).mp
      rw [heB]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero D.gB.nzJ D.qB.nzJ) xB.nz) yB.nz
  exact serialFlag_of_chain4 D.il D.ik D.ij D.kl.symm D.jl.symm D.jk.symm D.gi.1 h2 h3 h4

end DoubleGrid

/-- The simultaneous active factor rank-two branch cannot occur in an
actual minimum failure. Everything is constructed from actual centered
atoms and their nonzero Gram partners, not a normalized abstract model. -/
theorem rank22_impossible [SafeCharFour K]
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B) (hN1:N1Frame A B)
    (hTriple:AllActiveTripleZero A B)
    (hRankA:Module.finrank K (colSpace A B)=2)
    (hRankB:Module.finrank K (rowSpace A B)=2) : False := by
  obtain ⟨g,h,hg,hh,P,_,_⟩:=exists_col_basis A B hMin hN1 hRankA
  have hA':Module.finrank K (colSpace B.transpose A.transpose)=2:=by rwa [colSpace_transpose]
  have hB':Module.finrank K (rowSpace B.transpose A.transpose)=2:=by rwa [rowSpace_transpose]
  have hMin':=minimum_transpose A B hMin
  have hN1':=N1Frame_transpose A B hN1
  have hQ:Nonempty (PlaneBasis (rowSpace A B)):=by
    rw [←colSpace_transpose A B]
    obtain ⟨g,h,hg,hh,Q,_,_⟩:=exists_col_basis B.transpose A.transpose hMin' hN1' hA'
    exact ⟨Q⟩
  obtain ⟨Q⟩:=hQ
  rcases either_double_planes P Q (actual_planeCover A B hMin hN1) with Hp|Hq
  · obtain ⟨i,j,k,l,H⟩:=Hp
    obtain ⟨D⟩:=double_grid_exists A B hMin hN1 hTriple hRankA hRankB P H
    exact minimum_noFlag A B hMin (D.serial_of_grid hMin hN1)
  · have H:∃ Q:PlaneBasis (colSpace B.transpose A.transpose),HasDoublePairs Q:=by
      rw [colSpace_transpose]
      exact ⟨Q,Hq⟩
    obtain ⟨Q,i,j,k,l,H⟩:=H
    obtain ⟨D⟩:=double_grid_exists B.transpose A.transpose hMin' hN1' (activeTriple_transpose A B hTriple) hA' hB' Q H
    exact minimum_noFlag B.transpose A.transpose hMin' (D.serial_of_grid hMin' hN1')

end
end SafeSerialFour.FinalRanks

#print axioms SafeSerialFour.FinalRanks.rank22_impossible
