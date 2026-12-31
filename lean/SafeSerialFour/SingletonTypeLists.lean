import SafeSerialFour.SingletonTypes
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
open Matrix

@[simp] theorem exists_forced_one (P : K→Prop) :
    (∃ rho : K,rho≠0 ∧ rho=1 ∧ P rho) ↔ P 1 := by
  constructor
  · rintro ⟨rho,_,rfl,h⟩
    exact h
  · intro h
    exact ⟨1,one_ne_zero,rfl,h⟩

theorem types1200_0 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1200 0 2 3 d ↔
    (HasRep A B d (A1 f1200 0 2) ∨
     HasRep A B d (Ctype (zxy x y) f1200 0 2 3)) := by
  simp [PartnerTypes,f1200]

theorem types1200_1 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1200 1 0 3 d ↔
    (HasRep A B d (A1 f1200 1 0) ∨
     (∃ rho : K,rho≠0 ∧ HasRep A B d (Btype f1200 1 3 0 rho)) ∨
     HasRep A B d (Ctype (zxy x y) f1200 1 0 3)) := by
  simp [PartnerTypes,f1200]

theorem types1200_2 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1200 2 1 3 d ↔
    (HasRep A B d (A1 f1200 2 1) ∨
     HasRep A B d (Btype f1200 2 3 1 1) ∨
     HasRep A B d (Ctype (zxy x y) f1200 2 1 3)) := by
  simp [PartnerTypes,f1200]

theorem types1200_3 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1200 3 1 2 d ↔
    (HasRep A B d (A1 f1200 3 1) ∨
     HasRep A B d (Ctype (zxy x y) f1200 3 1 2)) := by
  simp [PartnerTypes,f1200]

theorem types1001_0 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1001 0 2 3 d ↔
    (HasRep A B d (Ctype (zxy x y) f1001 0 2 3) ∨
     HasRep A B d (Ctype (zxy x y) f1001 0 3 2)) := by
  simp [PartnerTypes,f1001]

theorem types1001_1 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1001 1 2 3 d ↔
    (HasRep A B d (Ctype (zxy x y) f1001 1 2 3) ∨
     HasRep A B d (Ctype (zxy x y) f1001 1 3 2)) := by
  simp [PartnerTypes,f1001]

theorem types1001_2 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1001 2 1 3 d ↔
    (HasRep A B d (Ctype (zxy x y) f1001 2 1 3)) := by
  simp [PartnerTypes,f1001]

theorem types1001_3 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1001 3 0 2 d ↔
    (HasRep A B d (Ctype (zxy x y) f1001 3 0 2)) := by
  simp [PartnerTypes,f1001]

theorem types1002_0 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1002 0 2 3 d ↔
    (HasRep A B d (A2 (zxy x y) f1002 0 2 3) ∨
     HasRep A B d (Ctype (zxy x y) f1002 0 2 3) ∨
     HasRep A B d (Ctype (zxy x y) f1002 0 3 2)) := by
  simp [PartnerTypes,f1002]

theorem types1002_1 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1002 1 2 3 d ↔
    (HasRep A B d (Ctype (zxy x y) f1002 1 2 3) ∨
     HasRep A B d (Ctype (zxy x y) f1002 1 3 2)) := by
  simp [PartnerTypes,f1002]

theorem types1002_2 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1002 2 1 3 d ↔
    (HasRep A B d (Btype f1002 2 1 3 1) ∨
     HasRep A B d (Ctype (zxy x y) f1002 2 1 3)) := by
  simp [PartnerTypes,f1002]

theorem types1002_3 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1002 3 0 1 d ↔
    (HasRep A B d (A1 f1002 3 0) ∨
     HasRep A B d (Ctype (zxy x y) f1002 3 0 1)) := by
  simp [PartnerTypes,f1002]

theorem types1230_0 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1230 0 2 3 d ↔
    (HasRep A B d (A1 f1230 0 2) ∨
     HasRep A B d (Btype f1230 0 2 3 1) ∨
     HasRep A B d (Ctype (zxy x y) f1230 0 2 3)) := by
  simp [PartnerTypes,f1230]

theorem types1230_1 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1230 1 0 3 d ↔
    (HasRep A B d (A1 f1230 1 3) ∨
     HasRep A B d (Btype f1230 1 3 0 1) ∨
     HasRep A B d (Ctype (zxy x y) f1230 1 3 0)) := by
  simp [PartnerTypes,f1230]

theorem types1230_2 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1230 2 0 1 d ↔
    (HasRep A B d (A1 f1230 2 0) ∨
     HasRep A B d (Btype f1230 2 0 1 1) ∨
     HasRep A B d (Ctype (zxy x y) f1230 2 0 1)) := by
  simp [PartnerTypes,f1230]

theorem types1230_3 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1230 3 1 2 d ↔
    (HasRep A B d (A1 f1230 3 1) ∨
     HasRep A B d (Btype f1230 3 1 2 1) ∨
     HasRep A B d (Ctype (zxy x y) f1230 3 1 2)) := by
  simp [PartnerTypes,f1230]

theorem types1000_0 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1000 0 2 3 d ↔
    (HasRep A B d (A2 (zxy x y) f1000 0 2 3) ∨
     HasRep A B d (Ctype (zxy x y) f1000 0 2 3) ∨
     HasRep A B d (Ctype (zxy x y) f1000 0 3 2)) := by
  simp [PartnerTypes,f1000]

theorem types1000_1 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1000 1 2 3 d ↔
    (HasRep A B d (Ctype (zxy x y) f1000 1 2 3) ∨
     HasRep A B d (Ctype (zxy x y) f1000 1 3 2)) := by
  simp [PartnerTypes,f1000]

theorem types1000_2 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1000 2 1 3 d ↔
    (HasRep A B d (Ctype (zxy x y) f1000 2 1 3)) := by
  simp [PartnerTypes,f1000]

theorem types1000_3 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1000 3 1 2 d ↔
    (HasRep A B d (Ctype (zxy x y) f1000 3 1 2)) := by
  simp [PartnerTypes,f1000]

theorem types1032_0 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1032 0 2 3 d ↔
    (HasRep A B d (A2 (zxy x y) f1032 0 2 3) ∨
     HasRep A B d (Ctype (zxy x y) f1032 0 2 3) ∨
     HasRep A B d (Ctype (zxy x y) f1032 0 3 2)) := by
  simp [PartnerTypes,f1032]

theorem types1032_1 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1032 1 2 3 d ↔
    (HasRep A B d (A2 (zxy x y) f1032 1 2 3) ∨
     HasRep A B d (Ctype (zxy x y) f1032 1 2 3) ∨
     HasRep A B d (Ctype (zxy x y) f1032 1 3 2)) := by
  simp [PartnerTypes,f1032]

theorem types1032_2 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1032 2 0 1 d ↔
    (HasRep A B d (A2 (zxy x y) f1032 2 0 1) ∨
     HasRep A B d (Ctype (zxy x y) f1032 2 0 1) ∨
     HasRep A B d (Ctype (zxy x y) f1032 2 1 0)) := by
  simp [PartnerTypes,f1032]

theorem types1032_3 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (x y : K) (d : J) :
    PartnerTypes A B (zxy x y) f1032 3 0 1 d ↔
    (HasRep A B d (A2 (zxy x y) f1032 3 0 1) ∨
     HasRep A B d (Ctype (zxy x y) f1032 3 0 1) ∨
     HasRep A B d (Ctype (zxy x y) f1032 3 1 0)) := by
  simp [PartnerTypes,f1032]

end
end SafeSerialFour.FinalCert
