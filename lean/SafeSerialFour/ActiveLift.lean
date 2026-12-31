import SafeSerialFour.ActiveCollapse

open Matrix
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

def collapsedLabel (n : J) : Option (OLabels A B)→J
  | none=>n
  | some d=>d.val

theorem collapsedLabel_injective {n : J} (hn : (B*A) n n≠0) :
    Function.Injective (collapsedLabel A B n) := by
  intro i j he
  cases i with
  | none=>
    cases j with
    | none=>rfl
    | some d=>
      change n=d.val at he
      exact False.elim (hn (he.symm ▸ d.property.1))
  | some d=>
    cases j with
    | none=>
      change d.val=n at he
      exact False.elim (hn (he ▸ d.property.1))
    | some e=>
      change d.val=e.val at he
      exact congrArg some (Subtype.ext he)

theorem collapsedLabel_active {n : J} (hn : (B*A) n n≠0) (i : Option (OLabels A B)) :
    IsActive A B (collapsedLabel A B n i) := by
  cases i with
  | none=>exact nonzero_trace_isActive A B hn
  | some d=>exact d.property.2

theorem collapsedLabel_edge {n : J} (hn : (B*A) n n≠0)
    {i j : Option (OLabels A B)}
    (hNotBoth : i≠none∨j≠none)
    (he : (B*A) (collapsedLabel A B n i) (collapsedLabel A B n j)≠0) :
    collapsedEdge A B i j := by
  cases i with
  | none=>
    cases j with
    | none=>exact False.elim (hNotBoth.elim (fun h=>h rfl) (fun h=>h rfl))
    | some e=>exact ⟨n,hn,he⟩
  | some d=>
    cases j with
    | none=>exact ⟨n,hn,he⟩
    | some e=>exact he

theorem collapsedLabel_O_edge {n : J} {i j : Option (OLabels A B)}
    (hi : i≠none) (hj : j≠none) (he : collapsedEdge A B i j) :
    (B*A) (collapsedLabel A B n i) (collapsedLabel A B n j)≠0 := by
  cases i with
  | none=>exact False.elim (hi rfl)
  | some d=>
    cases j with
    | none=>exact False.elim (hj rfl)
    | some e=>exact he

namespace PermSupport
variable (C : PermSupport (collapsedEdge A B))

def lift (n : J) : ↥C.S→J := fun i=>collapsedLabel A B n i.val

def liftEmb {n : J} (hn : (B*A) n n≠0) : ↥C.S ↪ J :=
  ⟨C.lift A B n,fun i j he=>Subtype.ext (collapsedLabel_injective A B hn he)⟩

theorem lift_active {n : J} (hn : (B*A) n n≠0) (i : ↥C.S) :
    IsActive A B (C.lift A B n i) := collapsedLabel_active A B hn i.val

theorem sigma_ne (i : ↥C.S) : C.σ i≠i := by
  intro he
  exact collapsed_loopless A B i.val ((C.edge_iff i i).mpr he)

theorem O_only_det {n : J} (hn : (B*A) n n≠0) (hO : none∉C.S) :
    ((B*A).submatrix (C.liftEmb A B hn) (C.liftEmb A B hn)).det≠0 := by
  let M := (B*A).submatrix (C.liftEmb A B hn) (C.liftEmb A B hn)
  have hne (i : ↥C.S) : i.val≠none := fun he=>hO (he ▸ i.property)
  apply permutation_support_det_nonzero M C.σ.symm
  · intro i
    change (B*A) (C.lift A B n (C.σ.symm i)) (C.lift A B n i)≠0
    exact collapsedLabel_O_edge A B (hne _) (hne _) ((C.edge_iff (C.σ.symm i) i).mpr (C.σ.apply_symm_apply i))
  · intro i j hij
    by_contra hne'
    have hh := (C.edge_iff i j).mp (collapsedLabel_edge A B hn (Or.inl (hne i)) hne')
    exact hij (C.σ.apply_eq_iff_eq_symm_apply.mp hh)

theorem exists_neighbor_labels (c : ↥C.S) (hc : c.val=none) :
    ∃ t s : OLabels A B, (C.σ.symm c).val=some t ∧ (C.σ c).val=some s := by
  have hs : (C.σ c).val≠none := fun he=>C.sigma_ne A B c (Subtype.ext (he.trans hc.symm))
  have ht : (C.σ.symm c).val≠none := by
    intro he
    have hh : C.σ.symm c=c := Subtype.ext (he.trans hc.symm)
    exact C.sigma_ne A B c (by simpa using congrArg C.σ hh.symm)
  cases h1 : (C.σ.symm c).val with
  | none=>exact False.elim (ht h1)
  | some t=>
    cases h2 : (C.σ c).val with
    | none=>exact False.elim (hs h2)
    | some s=>exact ⟨t,s,rfl,rfl⟩

theorem common_trace_det (c : ↥C.S) (hc : c.val=none)
    {t s : OLabels A B} (ht : (C.σ.symm c).val=some t) (hs : (C.σ c).val=some s)
    {n : J} (hn : (B*A) n n≠0)
    (hOut : (B*A) n s.val≠0) (hIn : (B*A) t.val n≠0) :
    ((B*A).submatrix (C.liftEmb A B hn) (C.liftEmb A B hn)).det≠0 := by
  let M := (B*A).submatrix (C.liftEmb A B hn) (C.liftEmb A B hn)
  have none_iff (i : ↥C.S) : i.val=none ↔ i=c :=
    ⟨fun he=>Subtype.ext (he.trans hc.symm),fun he=>he.symm ▸ hc⟩
  apply det_perm_with_one_extra M C.σ c (C.sigma_ne A B c)
  · intro i
    change (B*A) (C.lift A B n i) (C.lift A B n (C.σ i))≠0
    by_cases hi : i=c
    · subst i
      simp [lift,collapsedLabel,hc,hs,hOut]
    · by_cases hj : C.σ i=c
      · have he : i=C.σ.symm c := C.σ.apply_eq_iff_eq_symm_apply.mp hj
        rw [he,C.σ.apply_symm_apply]
        simp [lift,collapsedLabel,hc,ht,hIn]
      · exact collapsedLabel_O_edge A B (fun he=>hi ((none_iff i).mp he))
          (fun he=>hj ((none_iff (C.σ i)).mp he)) ((C.edge_iff i (C.σ i)).mpr rfl)
  · intro i j hij
    change (B*A) (C.lift A B n i) (C.lift A B n j)≠0 at hij
    by_cases hBoth : i=c∧j=c
    · exact Or.inr hBoth
    · push_neg at hBoth
      have hNotBoth : i.val≠none∨j.val≠none := by
        by_contra hn'
        push_neg at hn'
        exact hBoth ((none_iff i).mp hn'.1) ((none_iff j).mp hn'.2)
      exact Or.inl ((C.edge_iff i j).mp (collapsedLabel_edge A B hn hNotBoth hij))

end PermSupport

/-- Split one permutation vertex into two consecutive vertices:
the old predecessor goes to the new vertex, which goes to the old
vertex. All other edges of the permutation remain unchanged. -/
def splitPerm {R : Type} [DecidableEq R] (σ : Equiv.Perm R) (c : R) :
    Equiv.Perm (Option R) where
  toFun
    | none=>some c
    | some i=>if σ i=c then none else some (σ i)
  invFun
    | none=>some (σ.symm c)
    | some j=>if j=c then none else some (σ.symm j)
  left_inv := by
    intro i
    cases i with
    | none=>simp
    | some i=>
      by_cases he : σ i=c
      · simp [he,show σ.symm c=i from (σ.apply_eq_iff_eq_symm_apply.mp he).symm]
      · simp [he]
  right_inv := by
    intro i
    cases i with
    | none=>simp
    | some i=>
      by_cases he : i=c
      · simp [he]
      · simp [he]

@[simp] theorem splitPerm_none {R : Type} [DecidableEq R] (σ : Equiv.Perm R) (c : R) :
    splitPerm σ c none=some c := rfl

@[simp] theorem splitPerm_some {R : Type} [DecidableEq R] (σ : Equiv.Perm R) (c i : R) :
    splitPerm σ c (some i)=if σ i=c then none else some (σ i) := rfl

@[simp] theorem splitPerm_symm_none {R : Type} [DecidableEq R] (σ : Equiv.Perm R) (c : R) :
    (splitPerm σ c).symm none=some (σ.symm c) := rfl

#print axioms PermSupport.O_only_det
#print axioms PermSupport.common_trace_det
#print axioms splitPerm

end
end SafeSerialFour
