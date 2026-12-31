import SafeSerialFour.SafeCharFour
import SafeSerialFour.SingletonRep
namespace SafeSerialFour.FinalCert
open Matrix
noncomputable section
variable {K : Type} [Field K] [SafeCharFour K]

theorem cert1230_AA (x y : K) (hx : x≠0) (hy : y≠0) (hx1 : x-1≠0)
    (hy1 : y-1≠0) (hxy : x-y≠0) :
    SerialFlag (normA ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,A1 f1230 0 2,A1 f1230 1 3]) (normB ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,A1 f1230 0 2,A1 f1230 1 3]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  have hyrev : (1:K)-y≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy1))
  have hxyrev : y-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,A1 f1230 0 2,A1 f1230 1 3]
  apply certificate_of_tests v (r:=0) (s:=1) (t:=2) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 0 = (-1:K) by
      rw [oneA]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 0 = (1:K) by
      rw [oneB]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 0 1 = (x-1) by
      rw [twoA,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 0 1 = (1:K) by
      rw [twoB,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 0 1 2 = (-1:K)*x*(x-1) by
      rw [threeA,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 0 1 2 = (1:K) by
      rw [threeB,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 0 1 2 3 = y*(x-1) by
      rw [fourA,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 0 1 2 3 = (1:K) by
      rw [fourB,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

theorem cert1230_AB (x y : K) (hx : x≠0) (hy : y≠0) (hx1 : x-1≠0)
    (hy1 : y-1≠0) (hxy : x-y≠0) :
    SerialFlag (normA ![N (zxy x y) f1230 1,N (zxy x y) f1230 2,A1 f1230 0 2,Btype f1230 1 3 0 1]) (normB ![N (zxy x y) f1230 1,N (zxy x y) f1230 2,A1 f1230 0 2,Btype f1230 1 3 0 1]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  have hyrev : (1:K)-y≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy1))
  have hxyrev : y-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1230 1,N (zxy x y) f1230 2,A1 f1230 0 2,Btype f1230 1 3 0 1]
  apply certificate_of_tests v (r:=1) (s:=2) (t:=3) (u:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 1 = (-1:K)*(x-1) by
      rw [oneA]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 1 = (1:K) by
      rw [oneB]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 1 2 = (-1:K)*(x-1)*(x-y) by
      rw [twoA,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 1 2 = (1:K) by
      rw [twoB,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 1 2 3 = (x-y)^2 by
      rw [threeA,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 1 2 3 = (1:K) by
      rw [threeB,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 1 2 3 0 = (-1:K)*(x-y)^2 by
      rw [fourA,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 1 2 3 0 = (1:K) by
      rw [fourB,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

theorem cert1230_AC (x y : K) (hx : x≠0) (hy : y≠0) (hx1 : x-1≠0)
    (hy1 : y-1≠0) (hxy : x-y≠0) :
    SerialFlag (normA ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,A1 f1230 0 2,Ctype (zxy x y) f1230 1 3 0]) (normB ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,A1 f1230 0 2,Ctype (zxy x y) f1230 1 3 0]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  have hyrev : (1:K)-y≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy1))
  have hxyrev : y-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,A1 f1230 0 2,Ctype (zxy x y) f1230 1 3 0]
  apply certificate_of_tests v (r:=0) (s:=1) (t:=2) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 0 = (-1:K) by
      rw [oneA]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 0 = (1:K) by
      rw [oneB]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 0 1 = (x-1) by
      rw [twoA,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 0 1 = (1:K) by
      rw [twoB,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 0 1 2 = (-1:K)*x*(x-1) by
      rw [threeA,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 0 1 2 = (1:K) by
      rw [threeB,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 0 1 2 3 = y*(x-1) by
      rw [fourA,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 0 1 2 3 = (-1:K)*y*(x-1) by
      rw [fourB,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

theorem cert1230_CA (x y : K) (hx : x≠0) (hy : y≠0) (hx1 : x-1≠0)
    (hy1 : y-1≠0) (hxy : x-y≠0) :
    SerialFlag (normA ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,Ctype (zxy x y) f1230 0 2 3,A1 f1230 1 3]) (normB ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,Ctype (zxy x y) f1230 0 2 3,A1 f1230 1 3]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  have hyrev : (1:K)-y≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy1))
  have hxyrev : y-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,Ctype (zxy x y) f1230 0 2 3,A1 f1230 1 3]
  apply certificate_of_tests v (r:=0) (s:=1) (t:=2) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 0 = (-1:K) by
      rw [oneA]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 0 = (1:K) by
      rw [oneB]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 0 1 = (x-1) by
      rw [twoA,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 0 1 = (1:K) by
      rw [twoB,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 0 1 2 = (-1:K)*x*(x-1) by
      rw [threeA,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 0 1 2 = (-1:K)*x*(x-y) by
      rw [threeB,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 0 1 2 3 = y*(x-1) by
      rw [fourA,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 0 1 2 3 = (-1:K)*x*(x-y) by
      rw [fourB,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

theorem cert1230_CB (x y : K) (hx : x≠0) (hy : y≠0) (hx1 : x-1≠0)
    (hy1 : y-1≠0) (hxy : x-y≠0) :
    SerialFlag (normA ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,Ctype (zxy x y) f1230 0 2 3,Btype f1230 1 3 0 1]) (normB ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,Ctype (zxy x y) f1230 0 2 3,Btype f1230 1 3 0 1]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  have hyrev : (1:K)-y≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy1))
  have hxyrev : y-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,Ctype (zxy x y) f1230 0 2 3,Btype f1230 1 3 0 1]
  apply certificate_of_tests v (r:=0) (s:=1) (t:=2) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 0 = (-1:K) by
      rw [oneA]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 0 = (1:K) by
      rw [oneB]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 0 1 = (x-1) by
      rw [twoA,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 0 1 = (1:K) by
      rw [twoB,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 0 1 2 = (-1:K)*x*(x-1) by
      rw [threeA,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 0 1 2 = (-1:K)*x*(x-y) by
      rw [threeB,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 0 1 2 3 = (-1:K)*(x-1)*(x-y) by
      rw [fourA,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 0 1 2 3 = (-1:K)*x*(x-1) by
      rw [fourB,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

theorem cert1230_CC (x y : K) (hx : x≠0) (hy : y≠0) (hx1 : x-1≠0)
    (hy1 : y-1≠0) (hxy : x-y≠0) :
    SerialFlag (normA ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,Ctype (zxy x y) f1230 0 2 3,Ctype (zxy x y) f1230 1 3 0]) (normB ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,Ctype (zxy x y) f1230 0 2 3,Ctype (zxy x y) f1230 1 3 0]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  have hyrev : (1:K)-y≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy1))
  have hxyrev : y-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1230 0,N (zxy x y) f1230 1,Ctype (zxy x y) f1230 0 2 3,Ctype (zxy x y) f1230 1 3 0]
  apply certificate_of_tests v (r:=0) (s:=1) (t:=2) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 0 = (-1:K) by
      rw [oneA]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 0 = (1:K) by
      rw [oneB]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 0 1 = (x-1) by
      rw [twoA,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 0 1 = (1:K) by
      rw [twoB,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 0 1 2 = (-1:K)*x*(x-1) by
      rw [threeA,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 0 1 2 = (-1:K)*x*(x-y) by
      rw [threeB,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 0 1 2 3 = y*(x-1) by
      rw [fourA,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 0 1 2 3 = x*(x-1)*(y-1)*(x-y) by
      rw [fourB,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1230, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

end
end SafeSerialFour.FinalCert
