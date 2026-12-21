import BoardInterior

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open Sign (Joins Good Inside Outside)
variable {p q : Word} {m w i j a b c d k t n : ℕ}

def shrinkPair (a b x : ℕ) := if x<min a b then x else x-2
def twice (a b c d : ℕ) (u : Word) :=
  (u.map (shrinkPair b c)).map (shrinkPair (shrinkPair b c a) (shrinkPair b c d))

theorem two_edges (v : IsPetalWord (a::b::c::d::p))
    (f : b+1=c ∨ c+1=b) (g : a+1=d ∨ d+1=a) :
    Iso (diagram (a::b::c::d::p)) (diagram (twice a b c d p)) := by
  have h := v.nodup
  simp only [List.nodup_cons,List.mem_cons,not_or] at h
  let L := shrinkPair b c
  have l : L a+1=L d ∨ L d+1=L a := by
    unfold L shrinkPair; split_ifs <;> omega
  have u : CyclicEq (a::b::c::d::p) (b::c::d::(p++[a])) := Chords.swapCut [a] (b::c::d::p)
  have z := cut_valid v u
  have y : TMinusAtHead (b::c::d::(p++[a])) ((d::(p++[a])).map L) := ⟨b,c,_,rfl,f,rfl⟩
  have k := (StepM.tMinus y).preserves_isPetalWord z
  have r : CyclicEq ((d::(p++[a])).map L) (L a::L d::p.map L) := by
    simpa using Chords.swapCut (L d::p.map L) [L a]
  exact (recut v u).trans ((deletion z y).trans ((recut k r).trans
    (deletion (cut_valid k r) ⟨L a,L d,_,rfl,l,rfl⟩)))

theorem twice_same (p : Word) (a b c d : ℕ) : twice a b c d p=twice d c b a p := by
  have s (i j : ℕ) : shrinkPair i j=shrinkPair j i := by
    funext x;rw [shrinkPair,shrinkPair,min_comm]
  rw [twice,twice,s c b,s (shrinkPair b c d) (shrinkPair b c a)]

theorem corner (v : IsPetalWord (a::b::c::d::p))
    (h : IsPetalWord (d::c::b::a::p)) (f : b+1=c ∨ c+1=b) (g : a+1=d ∨ d+1=a) :
    Iso (diagram (a::b::c::d::p)) (diagram (d::c::b::a::p)) := by
  have r := two_edges v f g
  rw [twice_same] at r
  exact r.trans (two_edges h f.symm g.symm).symm

theorem split4 (h : i+3<p.length) :
    ∃ t, CyclicEq p (p[i]!::p[i+1]!::p[i+2]!::p[i+3]!::t) := by
  have u : ∀ k, k<p.length → p.drop k=p[k]!::p.drop (k+1) := by
    intro k l
    rw [getElem!_pos p _ l,List.drop_eq_getElem_cons l]
  have r : p.drop i=p[i]!::p[i+1]!::p[i+2]!::p[i+3]!::p.drop (i+4) := by
    rw [u i (by omega),u (i+1) (by omega),u (i+2) (by omega),u (i+3) h]
  refine ⟨p.drop (i+4)++p.take i, i,?_⟩
  rw [rotPos,ite_eq_right (by omega),Nat.mod_eq_of_lt (by omega : i<p.length),r];rfl

end
end HardPetal.Board
