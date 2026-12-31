import SerialFour.SingletonTypeLists

open Matrix
namespace SerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem Chosen.xy_ne {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {x y : K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B (zxy x y) f n) :
    x≠0∧y≠0∧x-1≠0∧y-1≠0∧x-y≠0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro eq; exact (by decide : (2:Fin 4)≠0) (C.zd (show zxy x y 2=zxy x y 0 from eq))
  · intro eq; exact (by decide : (3:Fin 4)≠0) (C.zd (show zxy x y 3=zxy x y 0 from eq))
  · intro eq; exact (by decide : (2:Fin 4)≠1) (C.zd
      (show zxy x y 2=zxy x y 1 from sub_eq_zero.mp eq))
  · intro eq; exact (by decide : (3:Fin 4)≠1) (C.zd
      (show zxy x y 3=zxy x y 1 from sub_eq_zero.mp eq))
  · intro eq; exact (by decide : (2:Fin 4)≠3) (C.zd
      (show zxy x y 2=zxy x y 3 from sub_eq_zero.mp eq))

end
end SerialFour.FinalCert
