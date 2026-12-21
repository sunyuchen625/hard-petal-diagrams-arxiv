import BoardInsert

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open Sign (Joins Good)

def Spot (p : Word) (i : ℕ) := i+1<p.length ∧ i%2=1

structure Positions (p : Word) (m w i j : ℕ) : Prop where
  valid : IsPetalWord p
  gap : m+2≤w
  lim : w+1<p.length
  left : Spot p i
  right : Spot p j
  outer : Joins p[i]! p[i+1]! m (w+1)
  inner : Joins p[j]! p[j+1]! (m+1) w
  all : ∀ k, Spot p k → Good m w p[k]! p[k+1]!

variable {p q : Word} {m w i j a b k t : ℕ}

theorem in_slot (e : Spot p i) :
    (p[i]!,p[i+1]!)∈pairsAtZero p := by
  have h (l : Word) (k : ℕ) (u : k+1<l.length) (v : k%2=0) :
      (l[k]!,l[k+1]!)∈pairsAdj l := by
    induction k using Nat.strong_induction_on generalizing l with
    | ind k ih =>
      match l with
      | [] | [_] => simp at u
      | x::y::s =>
        rw [pairsAdj,List.mem_cons]
        match k with
        | 0 => left;rfl
        | 1 => contradiction
        | k+2 =>
          exact .inr (ih k (by omega) s (by simp at u;omega) (by omega))
  obtain ⟨a,b⟩ := e
  cases p with
  | nil => simp at a
  | cons z u =>
    cases i with
    | zero => contradiction
    | succ i => exact h u i (by simp at a;omega) (by omega)

theorem locate (g : ∃ e∈pairsAtZero p, samePair e.1 e.2 a b=true) :
    ∃ i, Spot p i ∧ Joins p[i]! p[i+1]! a b := by
  obtain ⟨⟨x,y⟩,m,s⟩ := g
  have t : Referee.has p a b := by
    change samePair x y a b=true at s
    rcases Sign.joins.mp s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl m
    exact .inr m
  obtain ⟨i,l,k,d⟩ := Referee.slot t
  exact ⟨i,⟨l,k⟩,by unfold Joins;grind⟩

theorem positions (hp : IsPetalWord p) (e : XMoveAtZero p q) :
    ∃ m w i j, q=p.map (swapMW m w) ∧ Positions p m w i j := by
  obtain ⟨_,_,m,w,g,v,l,r,h,rfl⟩ := e
  obtain ⟨i,c,o⟩ := locate l
  obtain ⟨j,d,f⟩ := locate r
  refine ⟨m,w,i,j,rfl,hp,g,v,c,d,o,f,?_⟩
  cases p with
  | nil => simp at v
  | cons z p =>
    have a := Sign.regular g (List.nodup_cons.mp hp.nodup).2
      (Sign.edge.mp l) (Sign.edge.mp r) h
    exact fun k s => a _ _ (in_slot s)

theorem Positions.ne (e : Positions p m w i j) : i≠j := by
  intro k;subst j
  have o := e.outer
  have f := e.inner
  have := e.gap
  unfold Joins at o f;omega

theorem mapped {f : ℕ→ℕ} (l : i<p.length) : (p.map f)[i]! = f p[i]! := by
  rw [getElem!_pos (p.map f) _ (by simpa),getElem!_pos p _ l,List.getElem_map]

end
end HardPetal.Board
