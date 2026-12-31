import SerialFour.SafeCharFour
import SerialFour.FinalCertBase
namespace SerialFour.FinalCert
open Matrix
noncomputable section
variable {K : Type} [Field K]

def e (i : Fin 4) (r : Fin 4) : K := if r=i then 1 else 0

def N (z : Fin 4→K) (f : Fin 4→Fin 4) (i : Fin 4) : AtomRep K :=
  ⟨fun r=>z r-z (f i),fun r=>e i r-e (f i) r⟩
def A1 (f : Fin 4→Fin 4) (i k : Fin 4) : AtomRep K := ⟨e (f i), e k⟩
def A2 (z : Fin 4→K) (f : Fin 4→Fin 4) (i k l : Fin 4) : AtomRep K :=
  ⟨e (f i),fun r=>(z l-z i)*e k r+(z i-z k)*e l r⟩
def Btype (f : Fin 4→Fin 4) (i k l : Fin 4) (rho : K) : AtomRep K :=
  ⟨fun r=>e (f i) r+rho*e k r,e l⟩
def Ctype (z : Fin 4→K) (f : Fin 4→Fin 4) (i v w : Fin 4) : AtomRep K :=
  let j := f i
  let q := f j
  ⟨e j,fun r=>(z v-z j)*(z w-z q)*e i r -
    (z i-z j)*(z w-z q)*e v r -
    ((z v-z j)*(z i-z q)-(z i-z j)*(z v-z q))*e w r⟩

def zxy (x y : K) : Fin 4→K := ![0,1,x,y]
def f1230 : Fin 4→Fin 4 := ![1,2,3,0]
def f1200 : Fin 4→Fin 4 := ![1,2,0,0]
def f1001 : Fin 4→Fin 4 := ![1,0,0,1]
def f1002 : Fin 4→Fin 4 := ![1,0,0,2]
def f1000 : Fin 4→Fin 4 := ![1,0,0,0]
def f1032 : Fin 4→Fin 4 := ![1,0,3,2]

def oneA (v : Fin 4→AtomRep K) (r : Fin 4) : K := normA v r 0
def oneB (v : Fin 4→AtomRep K) (r : Fin 4) : K := normB v 0 r
def twoA (v : Fin 4→AtomRep K) (r s : Fin 4) : K :=
  ((normA v).submatrix (![r,s]:Fin 2→Fin 4) ![0,1]).det
def twoB (v : Fin 4→AtomRep K) (r s : Fin 4) : K :=
  ((normB v).submatrix (![0,1]:Fin 2→Fin 4) ![r,s]).det
def threeA (v : Fin 4→AtomRep K) (r s t : Fin 4) : K :=
  ((normA v).submatrix (![r,s,t]:Fin 3→Fin 4) ![0,1,2]).det
def threeB (v : Fin 4→AtomRep K) (r s t : Fin 4) : K :=
  ((normB v).submatrix (![0,1,2]:Fin 3→Fin 4) ![r,s,t]).det
def fourA (v : Fin 4→AtomRep K) (r s t u : Fin 4) : K :=
  ((normA v).submatrix (![r,s,t,u]:Fin 4→Fin 4) id).det
def fourB (v : Fin 4→AtomRep K) (r s t u : Fin 4) : K :=
  ((normB v).submatrix id (![r,s,t,u]:Fin 4→Fin 4)).det

end
end SerialFour.FinalCert
