import SafeSerialFour.SafeCharFour
import SafeSerialFour.SingletonA
import SafeSerialFour.SingletonB
import SafeSerialFour.SingletonC
namespace SafeSerialFour.FinalCert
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

theorem Chosen.partner_types [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (hMin : MinimumFailure A B) (i k l : Fin 4) (d : J)
    (ik : i≠k) (il : i≠l) (jk : f i≠k) (jl : f i≠l) (kl : k≠l)
    (inactive : ∀ t,A t d*B d t=0) (mixed : pairTerm (B*A) (n i) d≠0) :
    PartnerTypes A B z f i k l d := by
  by_cases bi : B d i=0
  · by_cases ak : A k d=0
    · by_cases al : A l d=0
      · rcases C.pure_column_type hMin i k l d ik il jk jl kl inactive mixed bi ak al with T|T|T
        · exact Or.inl T
        · exact Or.inr (Or.inl T)
        · exact Or.inr (Or.inr (Or.inl T))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (C.two_column_type hMin i l k d il ik jl jk kl.symm inactive mixed bi al)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (C.two_column_type hMin i k l d ik il jk jl kl inactive mixed bi ak))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (C.reachable_type hMin i k l d ik il jk jl kl inactive mixed bi)))))

theorem Chosen.exists_type [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (hMin : MinimumFailure A B) (i k l : Fin 4)
    (ik : i≠k) (il : i≠l) (jk : f i≠k) (jl : f i≠l) (kl : k≠l) :
    ∃ d : J,PartnerTypes A B z f i k l d := by
  obtain ⟨d,mixed,inactive⟩ := C.exists_partner hMin i
  exact ⟨d,C.partner_types hMin i k l d ik il jk jl kl inactive mixed⟩

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.Chosen.partner_types
