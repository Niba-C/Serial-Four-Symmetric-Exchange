import SerialFour.ActiveFourMasksTwo
import SerialFour.ActiveFourPrefix

open Matrix SerialFour.ActiveFourCert SerialFour.ActiveFourShape SerialFour.ActiveFourMasks SerialFour.ActiveFourPrefix
open scoped BigOperators
namespace SerialFour
noncomputable section
open Classical
variable {K J:Type} [Field K]  [Fintype J] [DecidableEq J]

/-- Support of one actual vector, and paired activity. -/
def supp4 (x:Fin 4 → K) : Finset (Fin 4) := Finset.univ.filter (fun i=>x i≠0)
def act4 (x y:Fin 4 → K) : Finset (Fin 4) := Finset.univ.filter (fun i=>x i*y i≠0)

theorem supp_ge_two (x:Fin 4 → K) {i j:Fin 4} (hne:i≠j)
    (hi:x i≠0) (hj:x j≠0) : 2≤(supp4 x).card := by
  have hs:({i,j}:Finset (Fin 4))⊆supp4 x := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · simp [supp4,hi]
    · simp [supp4,hj]
  have h:=Finset.card_le_card hs
  simpa [hne] using h

theorem supp_le_three (x:Fin 4 → K) (h:∃ i,x i=0) : (supp4 x).card≤3 := by
  obtain ⟨i,hi⟩:=h
  have hs:supp4 x⊆Finset.univ.erase i := by
    intro j hj
    have hne:x j≠0:=by simpa [supp4] using hj
    exact Finset.mem_erase.mpr ⟨fun eq=>hne (eq.symm ▸ hi),Finset.mem_univ _⟩
  have bd:=Finset.card_le_card hs
  simpa using bd

theorem supp_ge_three (x:Fin 4 → K) {i j k:Fin 4} (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (hi:x i≠0) (hj:x j≠0) (hk:x k≠0) : 3≤(supp4 x).card := by
  have hs:({i,j,k}:Finset (Fin 4))⊆supp4 x := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · simp [supp4,hi]
    · simp [supp4,hj]
    · simp [supp4,hk]
  have h:=Finset.card_le_card hs
  simpa [hij,hik,hjk] using h

theorem act_single (x y:Fin 4 → K) (i:Fin 4) (ha:x i*y i≠0)
    (hall:∀ j,x j*y j≠0 → j=i) : (act4 x y).card=1 := by
  have he:act4 x y={i}:=by
    ext j
    simp only [act4,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨hall j,fun h=>h.symm ▸ ha⟩
  rw [he,Finset.card_singleton]

theorem act_pair (x y:Fin 4 → K) (i j:Fin 4) (hne:i≠j)
    (hi:x i*y i≠0) (hj:x j*y j≠0)
    (hall:∀ k,x k*y k≠0 → k=i∨k=j) : (act4 x y).card=2 := by
  have he:act4 x y={i,j}:=by
    ext k
    simp only [act4,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨hall k,fun h=>h.elim (fun e=>e.symm ▸ hi) (fun e=>e.symm ▸ hj)⟩
  rw [he]
  simp [hne]

end
end SerialFour
