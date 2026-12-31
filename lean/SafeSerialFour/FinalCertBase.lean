import SafeSerialFour.DetFour

open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- A column and row direction for one actual donor. Nonzero scalings
need not preserve the global identity, only the tested determinants. -/
structure AtomRep (K : Type) where
  a : Fin 4→K
  b : Fin 4→K

def HasRep (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (g : J) (v : AtomRep K) : Prop :=
  ∃ a b : K,a≠0∧b≠0∧(∀i,A i g=a*v.a i)∧(∀i,B g i=b*v.b i)

def normA (v : Fin 4→AtomRep K) : Matrix (Fin 4) (Fin 4) K := fun i j=>(v j).a i
def normB (v : Fin 4→AtomRep K) : Matrix (Fin 4) (Fin 4) K := fun i j=>(v i).b j

/-- Lift a symbolic normalized certificate to the actual donor family.
The four labels need not be assumed distinct: nonsingularity of the
actual full determinant proves that automatically. -/
theorem normalized_serial_lift
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (v : Fin 4→AtomRep K) (d : Fin 4→J) (rep : ∀ t,HasRep A B (d t) (v t))
    (cert : SerialFlag (normA v) (normB v)) : SerialFlag A B := by
  classical
  choose sa sb san sbn ae be using rep
  have detA {R : Type} [Fintype R] [DecidableEq R] (r : R→Fin 4) (e : R→Fin 4)
      (h : ((normA v).submatrix r e).det≠0) :
      (A.submatrix r (d∘e)).det≠0 := by
    have eq : A.submatrix r (d∘e)=((normA v).submatrix r e)*
        Matrix.diagonal (fun i=>sa (e i)) := by
      ext i j
      rw [Matrix.mul_diagonal]
      change A (r i) (d (e j))=(v (e j)).a (r i)*sa (e j)
      rw [ae (e j) (r i),mul_comm]
    rw [eq,Matrix.det_mul,Matrix.det_diagonal]
    exact mul_ne_zero h (Finset.prod_ne_zero_iff.mpr (fun i _=>san (e i)))
  have detB {R : Type} [Fintype R] [DecidableEq R] (r : R→Fin 4) (e : R→Fin 4)
      (h : ((normB v).submatrix e r).det≠0) :
      (B.submatrix (d∘e) r).det≠0 := by
    have eq : B.submatrix (d∘e) r=Matrix.diagonal (fun i=>sb (e i))*
        ((normB v).submatrix e r) := by
      ext i j
      rw [Matrix.diagonal_mul]
      exact be (e i) (r j)
    rw [eq,Matrix.det_mul,Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>sbn (e i))) h
  obtain ⟨r,e,h⟩ := cert
  have full : (A.submatrix r (d∘e)).det≠0 := detA r e (h 4 (by decide)).1
  have di : Function.Injective (d∘e) := by
    intro i j he
    by_contra ne
    exact full (Matrix.det_zero_of_column_eq (M:=A.submatrix r (d∘e)) ne
      (fun t=>congrArg (A (r t)) he))
  let D : Fin 4 ↪ J := ⟨d∘e,di⟩
  refine ⟨r,D,?_⟩
  intro n hn
  exact ⟨detA (takeEmbedding r.toEmbedding n hn) (takeEmbedding e n hn) (h n hn).1,
    detB (takeEmbedding r.toEmbedding n hn) (takeEmbedding e n hn) (h n hn).2⟩

/-- Arrays of literal normalized atom vectors. The two indexed arguments
of a representative are column and row, not interchangeable. -/
def mkRep (a b : Fin 4→K) : AtomRep K := ⟨a,b⟩

@[simp] theorem normA_mk (v : Fin 4→AtomRep K) (i j : Fin 4) :
    normA v i j=(v j).a i := rfl
@[simp] theorem normB_mk (v : Fin 4→AtomRep K) (i j : Fin 4) :
    normB v i j=(v i).b j := rfl

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.normalized_serial_lift
