import SafeSerialFour.SafeCharFour
import SafeSerialFour.Cert1200Sample
namespace SafeSerialFour.FinalCert
open Matrix
noncomputable section
variable {K : Type} [Field K] [SafeCharFour K]

theorem cert1200_2 (x y : K) (hx : x≠0) (hy : y≠0) (hx1 : x-1≠0)
    (hy1 : y-1≠0) (hxy : x-y≠0) :
    SerialFlag (normA ![N (zxy x y) f1200 0,N (zxy x y) f1200 1,Ctype (zxy x y) f1200 0 2 3,A1 f1200 3 1]) (normB ![N (zxy x y) f1200 0,N (zxy x y) f1200 1,Ctype (zxy x y) f1200 0 2 3,A1 f1200 3 1]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  have hyrev : (1:K)-y≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy1))
  have hxyrev : y-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1200 0,N (zxy x y) f1200 1,Ctype (zxy x y) f1200 0 2 3,A1 f1200 3 1]
  apply certificate_of_tests v (r:=0) (s:=1) (t:=2) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 0 = (-1:K) by
      rw [oneA]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 0 = (1:K) by
      rw [oneB]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 0 1 = (x-1) by
      rw [twoA,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 0 1 = (1:K) by
      rw [twoB,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 0 1 2 = (-1:K)*x*(x-1) by
      rw [threeA,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 0 1 2 = (-1:K)*x*(x-y) by
      rw [threeB,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 0 1 2 3 = (x-1)*(x-y) by
      rw [fourA,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 0 1 2 3 = (-1:K)*x*(x-1) by
      rw [fourB,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

theorem cert1200_3 (x y : K) (hx : x≠0) (hy : y≠0) (hx1 : x-1≠0)
    (hy1 : y-1≠0) (hxy : x-y≠0) :
    SerialFlag (normA ![N (zxy x y) f1200 0,N (zxy x y) f1200 3,Ctype (zxy x y) f1200 0 2 3,Ctype (zxy x y) f1200 3 1 2]) (normB ![N (zxy x y) f1200 0,N (zxy x y) f1200 3,Ctype (zxy x y) f1200 0 2 3,Ctype (zxy x y) f1200 3 1 2]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  have hyrev : (1:K)-y≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy1))
  have hxyrev : y-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1200 0,N (zxy x y) f1200 3,Ctype (zxy x y) f1200 0 2 3,Ctype (zxy x y) f1200 3 1 2]
  apply certificate_of_tests v (r:=0) (s:=1) (t:=2) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 0 = (-1:K) by
      rw [oneA]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 0 = (1:K) by
      rw [oneB]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 0 1 = (-1:K) by
      rw [twoA,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 0 1 = (-1:K) by
      rw [twoB,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 0 1 2 = x by
      rw [threeA,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 0 1 2 = (x-y) by
      rw [threeB,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 0 1 2 3 = (-1:K)*(x-y) by
      rw [fourA,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 0 1 2 3 = (-1:K)*x*(x-1)*(y-1) by
      rw [fourB,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

theorem cert1200_4 (x y : K) (hx : x≠0) (hy : y≠0) (hx1 : x-1≠0)
    (hy1 : y-1≠0) (hxy : x-y≠0) :
    SerialFlag (normA ![N (zxy x y) f1200 0,N (zxy x y) f1200 3,A1 f1200 0 2,A1 f1200 1 0]) (normB ![N (zxy x y) f1200 0,N (zxy x y) f1200 3,A1 f1200 0 2,A1 f1200 1 0]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  have hyrev : (1:K)-y≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy1))
  have hxyrev : y-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1200 0,N (zxy x y) f1200 3,A1 f1200 0 2,A1 f1200 1 0]
  apply certificate_of_tests v (r:=0) (s:=1) (t:=2) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 0 = (-1:K) by
      rw [oneA]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 0 = (1:K) by
      rw [oneB]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 0 1 = (-1:K) by
      rw [twoA,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 0 1 = (-1:K) by
      rw [twoB,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 0 1 2 = x by
      rw [threeA,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 0 1 2 = (-1:K) by
      rw [threeB,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 0 1 2 3 = (-1:K)*y by
      rw [fourA,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 0 1 2 3 = (-1:K) by
      rw [fourB,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

theorem cert1200_5 (x y : K) (hx : x≠0) (hy : y≠0) (hx1 : x-1≠0)
    (hy1 : y-1≠0) (hxy : x-y≠0) :
    SerialFlag (normA ![N (zxy x y) f1200 0,N (zxy x y) f1200 1,A1 f1200 0 2,Ctype (zxy x y) f1200 1 0 3]) (normB ![N (zxy x y) f1200 0,N (zxy x y) f1200 1,A1 f1200 0 2,Ctype (zxy x y) f1200 1 0 3]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  have hyrev : (1:K)-y≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy1))
  have hxyrev : y-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1200 0,N (zxy x y) f1200 1,A1 f1200 0 2,Ctype (zxy x y) f1200 1 0 3]
  apply certificate_of_tests v (r:=0) (s:=1) (t:=2) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 0 = (-1:K) by
      rw [oneA]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 0 = (1:K) by
      rw [oneB]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 0 1 = (x-1) by
      rw [twoA,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 0 1 = (1:K) by
      rw [twoB,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 0 1 2 = (-1:K)*x*(x-1) by
      rw [threeA,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 0 1 2 = (1:K) by
      rw [threeB,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 0 1 2 3 = y*(x-1) by
      rw [fourA,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 0 1 2 3 = x by
      rw [fourB,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

theorem cert1200_6 (x y : K) (hx : x≠0) (hy : y≠0) (hx1 : x-1≠0)
    (hy1 : y-1≠0) (hxy : x-y≠0) :
    SerialFlag (normA ![N (zxy x y) f1200 0,N (zxy x y) f1200 1,A1 f1200 0 2,Ctype (zxy x y) f1200 2 1 3]) (normB ![N (zxy x y) f1200 0,N (zxy x y) f1200 1,A1 f1200 0 2,Ctype (zxy x y) f1200 2 1 3]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  have hyrev : (1:K)-y≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy1))
  have hxyrev : y-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1200 0,N (zxy x y) f1200 1,A1 f1200 0 2,Ctype (zxy x y) f1200 2 1 3]
  apply certificate_of_tests v (r:=0) (s:=1) (t:=2) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 0 = (-1:K) by
      rw [oneA]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 0 = (1:K) by
      rw [oneB]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 0 1 = (x-1) by
      rw [twoA,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 0 1 = (1:K) by
      rw [twoB,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 0 1 2 = (-1:K)*x*(x-1) by
      rw [threeA,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 0 1 2 = (1:K) by
      rw [threeB,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 0 1 2 3 = (x-1)*(x-y) by
      rw [fourA,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 0 1 2 3 = (-1:K)*(x-1) by
      rw [fourB,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

theorem cert1200_7 (x y : K) (hx : x≠0) (hy : y≠0) (hx1 : x-1≠0)
    (hy1 : y-1≠0) (hxy : x-y≠0) :
    SerialFlag (normA ![N (zxy x y) f1200 0,N (zxy x y) f1200 3,A1 f1200 0 2,A1 f1200 2 1]) (normB ![N (zxy x y) f1200 0,N (zxy x y) f1200 3,A1 f1200 0 2,A1 f1200 2 1]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  have hyrev : (1:K)-y≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy1))
  have hxyrev : y-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1200 0,N (zxy x y) f1200 3,A1 f1200 0 2,A1 f1200 2 1]
  apply certificate_of_tests v (r:=0) (s:=1) (t:=2) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 0 = (-1:K) by
      rw [oneA]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 0 = (1:K) by
      rw [oneB]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 0 1 = (-1:K) by
      rw [twoA,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 0 1 = (-1:K) by
      rw [twoB,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 0 1 2 = x by
      rw [threeA,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 0 1 2 = (-1:K) by
      rw [threeB,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 0 1 2 3 = (-1:K)*(x-y) by
      rw [fourA,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 0 1 2 3 = (-1:K) by
      rw [fourB,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

theorem cert1200_8 (x y : K) (hx : x≠0) (hy : y≠0) (hx1 : x-1≠0)
    (hy1 : y-1≠0) (hxy : x-y≠0) :
    SerialFlag (normA ![N (zxy x y) f1200 0,N (zxy x y) f1200 3,A1 f1200 0 2,Btype f1200 2 3 1 1]) (normB ![N (zxy x y) f1200 0,N (zxy x y) f1200 3,A1 f1200 0 2,Btype f1200 2 3 1 1]) := by
  have hxrev : (1:K)-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx1))
  have hyrev : (1:K)-y≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy1))
  have hxyrev : y-x≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  let v : Fin 4→AtomRep K := ![N (zxy x y) f1200 0,N (zxy x y) f1200 3,A1 f1200 0 2,Btype f1200 2 3 1 1]
  apply certificate_of_tests v (r:=0) (s:=1) (t:=2) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show oneA v 0 = (-1:K) by
      rw [oneA]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show oneB v 0 = (1:K) by
      rw [oneB]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoA v 0 1 = (-1:K) by
      rw [twoA,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show twoB v 0 1 = (-1:K) by
      rw [twoB,Matrix.det_fin_two]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeA v 0 1 2 = x by
      rw [threeA,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show threeB v 0 1 2 = (-1:K) by
      rw [threeB,Matrix.det_fin_three]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourA v 0 1 2 3 = y by
      rw [fourA,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num
  · rw [show fourB v 0 1 2 3 = (-1:K) by
      rw [fourB,det_four]
      norm_num [v, normA, normB, N, A1, A2, Btype, Ctype, e, zxy, f1200, Matrix.submatrix_apply] <;> ring] <;>
      simp [hx,hy,hx1,hy1,hxy,hxrev,hyrev,hxyrev,mul_ne_zero_iff,SafeCharFour.two_ne,SafeCharFour.three_ne,SafeCharFour.four_ne,SafeCharFour.six_ne] <;> norm_num

end
end SafeSerialFour.FinalCert
