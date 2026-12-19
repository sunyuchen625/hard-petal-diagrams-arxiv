import BlockAdj

/-! Normalize the substituted strand to the first entry, at height zero.
The block p has heights below p.length. The exterior q already uses the
heights in the substituted word. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

theorem index_edge (h : 2 ≤ p.length) (i : Nat) (hi : i < p.length) :
    edge p p[i]! p[(i+1)%p.length]! := by
  have f : 0 < (rotPos i p).length := by simp; omega
  have g : 1 < (rotPos i p).length := by simp; omega
  have e := rotPos_getElem (show 0<p.length by omega) i 0 f
  have t := rotPos_getElem (show 0<p.length by omega) i 1 g
  simp only [Nat.zero_add,Nat.mod_eq_of_lt hi] at e
  simp only [Nat.add_comm 1 i] at t
  rw [getElem!_pos p i hi,getElem!_pos p _ (Nat.mod_lt _ (show 0 < p.length by omega)),← e,← t]
  refine ⟨(rotPos i p).drop 2,i,?_⟩
  have eq (l : Word) (f : 0 < l.length) (g : 1 < l.length) :
      l=l[0]'f::l[1]'g::l.drop 2 := by
    match l with
    | [] => contradiction
    | [_] => contradiction
    | _::_::_ => rfl
  exact eq _ f g

theorem Free.undeletable (hp : IsPetalWord p) (len : 3 ≤ p.length) (h : Free p)
    (r : Recut p u) (e : TMinusAtHead u v) : False := by
  obtain ⟨i,hi,a⟩ := (orbit_admits_deletion_iff hp len).mp
    ⟨u,v,(recut_iff_orbit hp).mp r,e⟩
  exact h _ _ (.inl (index_edge (by omega) i hi)) a

def crush (n x : Nat) := x+1-n
def host (n : Nat) (l : Word) := 0::l.map (crush n)

structure Setup (p q : Word) : Prop where
  inner : IsPetalWord p
  n : 3 ≤ p.length
  exterior : 4 ≤ q.length
  high : ∀ j ∈ q, p.length≤j
  whole : IsPetalWord (p++q)
  small : IsPetalWord (host p.length q)
  minimal : Safe p
  rigid : Rigid (host p.length q)

variable (s : Setup p q)
include s

theorem Setup.free : Free p := s.minimal.free s.inner

theorem Setup.external : Free (host p.length q) := rigid_free s.small s.rigid

theorem Setup.neighbors (e : near (p++q) x y) :
    (near p x y ∧ x<p.length ∧ y<p.length) ∨
    (near (host p.length q) (crush p.length x) (crush p.length y) ∧
       p.length≤x ∧ p.length≤y) ∨
    (endPt p x ∧ endPt q y) ∨ (endPt q x ∧ endPt p y) := by
  have n := s.n
  have k := s.exterior
  rcases near.split (by omega) (by omega) e with (h|h)|(h|h)|g
  · exact .inl ⟨.inl h.edge,s.inner.mem_lt h.mem.1,s.inner.mem_lt h.mem.2⟩
  · exact .inl ⟨.inr h.edge,s.inner.mem_lt h.mem.2,s.inner.mem_lt h.mem.1⟩
  · exact .inr (.inl ⟨.inl ((h.map _).prepend [0]).edge,s.high _ h.mem.1,s.high _ h.mem.2⟩)
  · exact .inr (.inl ⟨.inr ((h.map _).prepend [0]).edge,s.high _ h.mem.2,s.high _ h.mem.1⟩)
  · exact .inr (.inr g)

theorem Setup.inside (e : near (p++q) x y) (hx : x<p.length) (hy : y<p.length) :
    near p x y := by
  rcases s.neighbors e with h|⟨_,h,_⟩|⟨_,h⟩|⟨h,_⟩
  · exact h.1
  · omega
  · have := s.high _ h.mem; omega
  · have := s.high _ h.mem; omega

theorem Setup.across (e : near (p++q) x y) (hx : x<p.length) (hy : p.length≤y) :
    endPt p x ∧ endPt q y := by
  rcases s.neighbors e with ⟨_,_,h⟩|⟨_,h,_⟩|h|⟨h,_⟩
  · omega
  · omega
  · exact h
  · have := s.high _ h.mem; omega

theorem Setup.corner (e : endPt q y) (hx : x<p.length)
    (h : adj (p++q).length x y) : False := by
  have high := s.high _ e.mem
  have a : near (host p.length q) 0 (crush p.length y) := by
    rcases e with ⟨l,hl⟩|⟨l,hl⟩
    · rw [host,hl,List.map_cons]
      exact .inl ⟨_,cyclicEq_refl _⟩
    · rw [host,hl,List.map_append]
      exact .inr (seam ⟨_,rfl⟩ ⟨0::l.map (crush p.length),rfl⟩ (by unfold crush; omega))
  apply s.external _ _ a
  have l : (host p.length q).length=q.length+1 := by simp [host]
  simp only [adj,Suc,crush,List.length_append,l] at h ⊢
  rcases h with (h|h)|(h|h)
  · left; left; omega
  · omega
  · omega
  · right; right; exact ⟨by omega,trivial⟩

theorem Setup.no_common : Free (p++q) := by
  intro i j h a
  have k := s.exterior
  rcases s.neighbors h with ⟨u,x,y⟩|⟨u,x,y⟩|⟨u,v⟩|⟨u,v⟩
  · apply s.free _ _ u
    simp only [adj,Suc,List.length_append] at a ⊢
    omega
  · apply s.external _ _ u
    have n := s.n
    simp only [adj,Suc,List.length_append,host,List.length_cons,List.length_map,crush] at a ⊢
    omega
  · exact s.corner v (s.inner.mem_lt u.mem) a
  · exact s.corner u (s.inner.mem_lt v.mem) a.symm

end HardPetal.Block
#print axioms HardPetal.Block.Setup.no_common
