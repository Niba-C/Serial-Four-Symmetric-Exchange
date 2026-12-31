import SafeSerialFour.SafeCharFour
import SafeSerialFour.ProjectionPair
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace

open scoped BigOperators Matrix

namespace SafeSerialFour
variable {K R S T : Type} [Field K]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T]

/-- In an identity decomposition into two paired factor blocks, a tight
rank cut identifies the image of the first column block with the kernel
of the second row block. -/
theorem tight_range_eq_kernel (A₁ : Matrix R S K) (B₁ : Matrix S R K)
    (A₂ : Matrix R T K) (B₂ : Matrix T R K)
    (hSum : A₁ * B₁ + A₂ * B₂ = 1)
    (hRank : A₁.rank + B₂.rank = Fintype.card R) :
    LinearMap.range A₁.mulVecLin = LinearMap.ker B₂.mulVecLin := by
  let U := LinearMap.range A₁.mulVecLin
  let W := LinearMap.ker B₂.mulVecLin
  have hle : W ≤ U := by
    intro x hx
    have hx0 : B₂.mulVecLin x = 0 := LinearMap.mem_ker.mp hx
    refine ⟨B₁.mulVecLin x,?_⟩
    have he := congrArg (fun M : Matrix R R K => M.mulVecLin x) hSum
    rw [Matrix.mulVecLin_add,Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,
      Matrix.mulVecLin_one] at he
    change A₁.mulVecLin (B₁.mulVecLin x) + A₂.mulVecLin (B₂.mulVecLin x) = x at he
    simpa [hx0] using he
  have hdim : Module.finrank K W = Module.finrank K U := by
    have hh := B₂.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at hh
    change B₂.rank + Module.finrank K W = Fintype.card R at hh
    change Module.finrank K W = A₁.rank
    omega
  exact (Submodule.eq_of_le_of_finrank_le hle (by rw [hdim])).symm

theorem tight_cross_zero (A₁ : Matrix R S K) (B₁ : Matrix S R K)
    (A₂ : Matrix R T K) (B₂ : Matrix T R K)
    (hSum : A₁ * B₁ + A₂ * B₂ = 1)
    (hRank : A₁.rank + B₂.rank = Fintype.card R) :
    B₂ * A₁ = 0 := by
  have he := tight_range_eq_kernel A₁ B₁ A₂ B₂ hSum hRank
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply',Matrix.toLin'_apply',Matrix.mulVecLin_mul,
    Matrix.mulVecLin_zero]
  apply LinearMap.ext
  intro x
  funext j
  have hx : A₁.mulVecLin x ∈ LinearMap.ker B₂.mulVecLin := by
    rw [← he]
    exact ⟨x,rfl⟩
  exact congrFun (LinearMap.mem_ker.mp hx) j

theorem tight_partial_left (A₁ : Matrix R S K) (B₁ : Matrix S R K)
    (A₂ : Matrix R T K) (B₂ : Matrix T R K)
    (hSum : A₁ * B₁ + A₂ * B₂ = 1)
    (hRank : A₁.rank + B₂.rank = Fintype.card R) :
    (A₁ * B₁) * A₁ = A₁ := by
  have hz := tight_cross_zero A₁ B₁ A₂ B₂ hSum hRank
  have hh := congrArg (fun M : Matrix R R K => M * A₁) hSum
  rw [Matrix.add_mul,Matrix.one_mul, Matrix.mul_assoc A₂ B₂ A₁,
    hz,Matrix.mul_zero,add_zero] at hh
  exact hh

theorem tight_partial_right (A₁ : Matrix R S K) (B₁ : Matrix S R K)
    (A₂ : Matrix R T K) (B₂ : Matrix T R K)
    (hSum : A₁ * B₁ + A₂ * B₂ = 1)
    (hRank : A₁.rank + B₂.rank = Fintype.card R) :
    B₂ * (A₂ * B₂) = B₂ := by
  have hz := tight_cross_zero A₁ B₁ A₂ B₂ hSum hRank
  have hh := congrArg (fun M : Matrix R R K => B₂ * M) hSum
  rw [Matrix.mul_add,Matrix.mul_one, ← Matrix.mul_assoc B₂ A₁ B₁,
    hz,Matrix.zero_mul,zero_add] at hh
  exact hh

/-- The trace of the first partial product equals the exact rank of its
column block. This is the projection step in the global tight-cut argument. -/
theorem tight_partial_trace (A₁ : Matrix R S K) (B₁ : Matrix S R K)
    (A₂ : Matrix R T K) (B₂ : Matrix T R K)
    (hSum : A₁ * B₁ + A₂ * B₂ = 1)
    (hRank : A₁.rank + B₂.rank = Fintype.card R) :
    (A₁ * B₁).trace = (A₁.rank : K) := by
  have hh := tight_partial_left A₁ B₁ A₂ B₂ hSum hRank
  have hp : LinearMap.IsProj (LinearMap.range A₁.mulVecLin)
      (A₁ * B₁).mulVecLin := by
    constructor
    · intro x
      refine ⟨B₁.mulVecLin x,?_⟩
      rw [Matrix.mulVecLin_mul]
      rfl
    · intro x hx
      obtain ⟨y,rfl⟩ := hx
      have he := congrArg (fun M : Matrix R S K => M.mulVecLin y) hh
      rw [Matrix.mulVecLin_mul] at he
      exact he
  have ht := LinearMap.IsProj.trace hp
  rw [← Matrix.toLin'_apply',Matrix.trace_toLin'_eq] at ht
  exact ht

/-- A tight cut whose first partial trace is either zero or the ambient
dimension must have a zero-rank side in characteristic zero. -/
theorem tight_zero_rank_side [SafeCharFour K]
    (A₁ : Matrix R S K) (B₁ : Matrix S R K)
    (A₂ : Matrix R T K) (B₂ : Matrix T R K)
    (hSum : A₁ * B₁ + A₂ * B₂ = 1)
    (hRank : A₁.rank + B₂.rank = Fintype.card R)
    (hSmall : Fintype.card R ≤ 4)
    (hTrace : (A₁ * B₁).trace = 0 ∨
      (A₁ * B₁).trace = (Fintype.card R : K)) :
    A₁.rank = 0 ∨ B₂.rank = 0 := by
  rw [tight_partial_trace A₁ B₁ A₂ B₂ hSum hRank] at hTrace
  have ha : A₁.rank ≤ 4 := by omega
  rcases hTrace with h | h
  · left
    exact (SafeCharFour.natCast_inj_le_four (K:=K) (a:=A₁.rank) (b:=0)
      ha (by decide)).mp (by simpa using h)
  · right
    have he : A₁.rank = Fintype.card R :=
      (SafeCharFour.natCast_inj_le_four (K:=K) ha hSmall).mp h
    omega

#print axioms tight_range_eq_kernel
#print axioms tight_cross_zero
#print axioms tight_partial_left
#print axioms tight_partial_right
#print axioms tight_partial_trace
#print axioms tight_zero_rank_side

end SafeSerialFour
