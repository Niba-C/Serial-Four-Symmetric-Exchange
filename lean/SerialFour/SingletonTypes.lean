import SerialFour.SingletonSupport

namespace SerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Exact necessary partner types at the chosen center, with an ordered
pair k,l of the two remaining sites. This is a disjunction of actual
representations, not a search over coefficient values. -/
def PartnerTypes (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (z : Fin 4→K) (f : Fin 4→Fin 4) (i k l : Fin 4) (d : J) : Prop :=
    (f (f i)=k ∧ f k≠f i ∧ HasRep A B d (A1 f i k)) ∨
    (f (f i)=l ∧ f l≠f i ∧ HasRep A B d (A1 f i l)) ∨
    (f (f i)=i ∧ f k≠f i ∧ f l≠f i ∧ HasRep A B d (A2 z f i k l)) ∨
    (f l=i ∧ (f (f i)=k∨f (f i)=l) ∧ (f k=f i∨f k=l) ∧
      ∃ rho : K,rho≠0 ∧ ((f (f i)=k∨f k=f i) → rho=1) ∧
      HasRep A B d (Btype f i k l rho)) ∨
    (f k=i ∧ (f (f i)=l∨f (f i)=k) ∧ (f l=f i∨f l=k) ∧
      ∃ rho : K,rho≠0 ∧ ((f (f i)=l∨f l=f i) → rho=1) ∧
      HasRep A B d (Btype f i l k rho)) ∨
    ((f (f i)=i∨f (f i)=k) ∧ HasRep A B d (Ctype z f i k l)) ∨
    ((f (f i)=i∨f (f i)=l) ∧ HasRep A B d (Ctype z f i l k))

end
end SerialFour.FinalCert
