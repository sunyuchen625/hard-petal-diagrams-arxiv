import OutsideTurns

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

def back (n i : ℕ) := 2*n-i
def rewind (n : ℕ) (h : Labels) (i : ℕ) := h (2*n+1-i)
theorem index (n i : ℕ) : back n i<2*n+1 := by unfold back;omega
theorem twice (a : i<2*n+1) : back n (back n i)=i := by unfold back;omega
theorem next_back (a : i<2*n+1) :
    (back n ((i+1)%(2*n+1))+1)%(2*n+1)=back n i := by
  unfold back
  rcases (show i+1≤2*n+1 by omega).eq_or_lt with e|e
  · rw [e,Nat.mod_self,Nat.sub_zero,Nat.mod_self];omega
  rw [Nat.mod_eq_of_lt e,Nat.mod_eq_of_lt (by omega : 2*n-(i+1)+1<2*n+1)];omega

theorem distinct_next (a : i<2*n+1) (b : j<2*n+1) (g : i≠j) :
    (i+1)%(2*n+1)≠(j+1)%(2*n+1) := by
  rcases (show i+1≤2*n+1 by omega).eq_or_lt with c|c <;>
    rcases (show j+1≤2*n+1 by omega).eq_or_lt with d|d
  · omega
  · rw [c,Nat.mod_self,Nat.mod_eq_of_lt d];omega
  · rw [d,Nat.mod_self,Nat.mod_eq_of_lt c];omega
  rw [Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d];omega

theorem distinct_back (a : i<2*n+1) (b : j<2*n+1) (h : i≠j) : back n i≠back n j :=
  fun e => h ((twice a).symm.trans ((congrArg (back n) e).trans (twice b)))

theorem rewound (h : Row (2*n+1) d) : Row (2*n+1) (rewind n d) := by
  constructor
  · simp [rewind,h.seam]
  have g (i : ℕ) (a : i<2*n+1) : rewind n d i=d ((back n i+1)%(2*n+1)) := by
    rw [rewind,back,show 2*n+1-i=2*n-i+1 by omega]
    rcases (show 2*n-i+1≤2*n+1 by omega).eq_or_lt with u|u
    · rw [u,Nat.mod_self,h.seam]
    rw [Nat.mod_eq_of_lt u]
  intro i j a b e
  rw [g i a,g j b] at e
  exact by_contra fun l => distinct_next (index ..) (index ..) (distinct_back a b l)
    (h.uniq (advance (index ..)) (advance (index ..)) e)

theorem reverse_chain (v : Plain A B U) : Plain B A U := by
  induction v with
  | edge A B e =>
    rw [show arc A B=arc B A from segment_symm ..]
    exact .edge _ _ e.symm True.intro
  | append _ _ m i j =>
    rw [union_comm]
    refine .append j i ?_
    intro p a q b s
    obtain ⟨g,u⟩ := m q b p a s.symm
    exact ⟨g.symm,g ▸ u⟩

theorem reindex (T : ℕ → Set V) :
    (⋃ i∈slots (2*n+1), T (back n i))=⋃ i∈slots (2*n+1), T i := by
  ext p
  simp only [mem_iUnion]
  exact ⟨fun ⟨_,_,v⟩ => ⟨_,index ..,v⟩,fun ⟨i,u,v⟩ =>
    ⟨_,index n i,by rwa [twice (n:=n) u]⟩⟩

end
end HardPetal.Petal.Fill.Outside
