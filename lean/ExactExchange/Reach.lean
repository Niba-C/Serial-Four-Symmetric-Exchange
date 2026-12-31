import Mathlib.Data.Nat.Find
import Mathlib.Data.Fin.Basic

namespace MatroidGap

variable {R : Type*}

/-- Reach within at most n directed edges, starting anywhere in src. -/
def Reaches (edge : R → R → Prop) (src : R → Prop) : ℕ → R → Prop
  | 0, v => src v
  | n + 1, v => Reaches edge src n v ∨
      ∃ u, Reaches edge src n u ∧ edge u v

def Reach (edge : R → R → Prop) (src : R → Prop) (v : R) : Prop :=
  ∃ n, Reaches edge src n v

theorem reach_of_src {edge : R → R → Prop} {src : R → Prop} {v : R}
    (h : src v) : Reach edge src v := ⟨0, h⟩

theorem reach_step {edge : R → R → Prop} {src : R → Prop} {u v : R}
    (hu : Reach edge src u) (he : edge u v) : Reach edge src v := by
  obtain ⟨n, hn⟩ := hu
  exact ⟨n + 1, Or.inr ⟨u, hn, he⟩⟩

def ExactLevel (edge : R → R → Prop) (src : R → Prop) (n : ℕ) (v : R) :
    Prop := Reaches edge src n v ∧ ∀ m < n, ¬ Reaches edge src m v

/-- An indexed path whose vertices realize their exact least source distances. -/
structure LevelPath (edge : R → R → Prop) (src : R → Prop)
    (n : ℕ) (v : R) where
  vertex : Fin (n + 1) → R
  last_eq : vertex (Fin.last n) = v
  level : ∀ i, ExactLevel edge src i.val (vertex i)
  step : ∀ i j : Fin (n + 1), j.val = i.val + 1 → edge (vertex i) (vertex j)

theorem levelPath_exists (edge : R → R → Prop) (src : R → Prop)
    (n : ℕ) (v : R) (hv : ExactLevel edge src n v) :
    Nonempty (LevelPath edge src n v) := by
  induction n generalizing v with
  | zero =>
      refine ⟨{
        vertex := fun _ => v
        last_eq := rfl
        level := ?_
        step := ?_ }⟩
      · intro i
        have hi : i.val = 0 := by omega
        simpa only [hi] using hv
      · intro i j hij
        omega
  | succ n ih =>
      rcases hv.1 with hprev | ⟨u, hu, he⟩
      · exact False.elim (hv.2 n (by omega) hprev)
      have hulevel : ExactLevel edge src n u := by
        refine ⟨hu, ?_⟩
        intro m hm hmu
        apply hv.2 (m + 1) (by omega)
        exact Or.inr ⟨u, hmu, he⟩
      obtain ⟨p⟩ := ih u hulevel
      let f : Fin (n + 1 + 1) → R := fun i =>
        if hi : i.val < n + 1 then p.vertex ⟨i.val, hi⟩ else v
      refine ⟨{
        vertex := f
        last_eq := ?_
        level := ?_
        step := ?_ }⟩
      · change f (Fin.last (n + 1)) = v
        simp [f]
      · intro i
        by_cases hi : i.val < n + 1
        · have hf : f i = p.vertex ⟨i.val, hi⟩ := by simp [f, hi]
          rw [hf]
          exact p.level ⟨i.val, hi⟩
        · have hi' : i.val = n + 1 := by omega
          have hf : f i = v := by simp [f, hi]
          simpa only [hf, hi'] using hv
      · intro i j hij
        have hi : i.val < n + 1 := by omega
        have hfi : f i = p.vertex ⟨i.val, hi⟩ := by simp [f, hi]
        by_cases hj : j.val < n + 1
        · have hfj : f j = p.vertex ⟨j.val, hj⟩ := by simp [f, hj]
          rw [hfi, hfj]
          exact p.step ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
        · have hfj : f j = v := by simp [f, hj]
          have hip : (⟨i.val, hi⟩ : Fin (n + 1)) = Fin.last n := by
            apply Fin.ext
            change i.val = n
            omega
          rw [hfi, hfj, hip, p.last_eq]
          exact he

/-- A shortest source-to-target path, recorded in the properties needed
for the alternating-exchange argument. -/
structure ShortPath (edge : R → R → Prop) (src dst : R → Prop) where
  n : ℕ
  vertex : Fin (n + 1) → R
  source : src (vertex 0)
  target : dst (vertex (Fin.last n))
  injective : Function.Injective vertex
  step : ∀ i j : Fin (n + 1), j.val = i.val + 1 → edge (vertex i) (vertex j)
  noShortcut : ∀ i j : Fin (n + 1), i.val + 1 < j.val →
    ¬ edge (vertex i) (vertex j)
  noLaterSource : ∀ i : Fin (n + 1), 0 < i.val → ¬ src (vertex i)
  noEarlierTarget : ∀ i : Fin (n + 1), i.val < n → ¬ dst (vertex i)

theorem shortestPath_exists (edge : R → R → Prop) (src dst : R → Prop)
    (h : ∃ v, dst v ∧ Reach edge src v) :
    Nonempty (ShortPath edge src dst) := by
  classical
  have hex : ∃ n : ℕ, ∃ v : R, dst v ∧ Reaches edge src n v := by
    obtain ⟨v, hv, n, hn⟩ := h
    exact ⟨n, v, hv, hn⟩
  let n := Nat.find hex
  obtain ⟨v, hvdst, hvreach⟩ := Nat.find_spec hex
  have hmin : ∀ m < n, ¬ ∃ w : R, dst w ∧ Reaches edge src m w := by
    intro m hm h
    have hle : n ≤ m := Nat.find_min' hex h
    omega
  have hvlevel : ExactLevel edge src n v := by
    refine ⟨hvreach, ?_⟩
    intro m hm hmv
    exact hmin m hm ⟨v, hvdst, hmv⟩
  obtain ⟨p⟩ := levelPath_exists edge src n v hvlevel
  refine ⟨{
    n := n
    vertex := p.vertex
    source := ?_
    target := ?_
    injective := ?_
    step := p.step
    noShortcut := ?_
    noLaterSource := ?_
    noEarlierTarget := ?_ }⟩
  · exact (p.level (0 : Fin (n + 1))).1
  · rw [p.last_eq]
    exact hvdst
  · intro i j hij
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hii | hjj
    · exact (p.level j).2 i.val hii (by rw [← hij]; exact (p.level i).1)
    · exact (p.level i).2 j.val hjj (by rw [hij]; exact (p.level j).1)
  · intro i j hij he
    apply (p.level j).2 (i.val + 1) hij
    exact Or.inr ⟨p.vertex i, (p.level i).1, he⟩
  · intro i hi hs
    exact (p.level i).2 0 hi hs
  · intro i hi hd
    exact hmin i.val hi ⟨p.vertex i, hd, (p.level i).1⟩

#print axioms levelPath_exists
#print axioms shortestPath_exists

end MatroidGap
