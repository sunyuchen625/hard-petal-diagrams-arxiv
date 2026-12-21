import TorusFace

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section


variable {q : ℕ} {y z s : ℝ}
def outside (q : ℕ) (p : Pair) := (-4≤p.1 ∧ p.1≤tick q ∧ 1≤p.2 ∧ p.2≤2) ∧
    (p.1= -4 ∨ p.1=tick q ∨ p.2=2)

theorem side_iff (q : ℕ) (p : Pair) :
    outside q p ↔ ∃ s, len q≤s ∧ s≤period q ∧ edge q s=p := by
  obtain ⟨y,z⟩ := p
  have g : len q=tick q+4 := rfl
  have w : period q=2*len q+2 := rfl
  have v := length q
  unfold outside
  dsimp only
  constructor
  · rintro ⟨⟨l,h,a,b⟩,e|e|e⟩
    · subst y
      refine ⟨period q+1-z,by linarith,by linarith,?_⟩
      rw [fall (by linarith) (by linarith)]
      congr 1;ring
    · subst y
      refine ⟨len q+z-1,by linarith,by linarith,?_⟩
      rw [rise (by linarith) (by linarith)]
      congr 1 <;> linarith
    · subst z
      refine ⟨2*len q-3-y,by linarith,by linarith,?_⟩
      rw [rear (by linarith) (by linarith)]
      congr 1;ring
  · rintro ⟨t,l,h,e⟩
    rcases le_total t (len q+1) with a|a
    · rw [rise l a] at e; grind
    rcases le_total t (2*len q+1) with b|b
    · rw [rear a b] at e;grind
    · rw [fall b h] at e;grind

theorem vertical {x a : ℝ} {p : V} :
    p∈arc (x,a,1) (x,a,2) ↔ p.1=x ∧ p.2.1=a ∧ 1≤p.2.2 ∧ p.2.2≤2 := by
  rw [interp]
  constructor
  · rintro ⟨r,l,h,rfl⟩
    exact ⟨stay ..,stay ..,lo (by norm_num) l,hi (by norm_num) h⟩
  · rintro ⟨k,t,l,h⟩
    refine ⟨p.2.2-1,by linarith,by linarith,?_⟩
    rw [stay,stay]
    exact Prod.ext k.symm (Prod.ext t.symm (by unfold Vertical.blend;ring))

theorem bridge_iff {x : ℝ} {p : V} :
    p∈Gate.bridge x (-4) (tick q) ↔ p.1=x ∧ outside q p.2 := by
  have m : -4≤tick q := by linarith [tick_nn q]
  rw [Gate.bridge,mem_union,mem_union,vertical,rail_set _ _ m,
    show arc (x,tick q,2) (x,tick q,1)=arc (x,tick q,1) (x,tick q,2) from segment_symm ..,vertical]
  unfold outside
  grind

def strands (q : ℕ) (b : Bool) (s : ℝ) :=
  two q (edge q s) (oriented b (phase q (s-4)))

theorem back {p : V} (b : Bool) :
    (∃ s, len q≤s ∧ s≤period q ∧ p∈strands q b s) ↔ p∈Warp.close (-4) (tick q) := by
  have m (s : ℝ) (h : len q≤s) :
      strands q b s={(0,edge q s),(2,edge q s)} := by
    rw [strands,full (by unfold len at h;linarith),parked]
  rw [Warp.close,mem_union,bridge_iff,bridge_iff,side_iff]
  constructor
  · rintro ⟨s,l,u,w⟩
    rw [m s l,mem_insert_iff,mem_singleton_iff] at w
    rcases w with rfl|rfl
    · exact .inl ⟨rfl,s,l,u,rfl⟩
    · exact .inr ⟨rfl,s,l,u,rfl⟩
  · rintro (⟨k,s,l,u,w⟩|⟨k,s,l,u,w⟩) <;>
      refine ⟨s,l,u,?_⟩ <;> rw [m s l,mem_insert_iff,mem_singleton_iff]
    · exact .inl (Prod.ext k w.symm)
    · exact .inr (Prod.ext k w.symm)

theorem traced (q : ℕ) (b : Bool) (p : V) :
    p∈closed (List.replicate q b) ↔ ∃ s, 0≤s ∧ s≤period q ∧ p∈strands q b s := by
  rw [closed,List.length_replicate,mem_union,←face,←back b]
  have e : period q=2*len q+2 := rfl
  have h : len q=tick q+4 := rfl
  have := length q
  constructor
  · rintro (⟨y,l,u,m⟩|⟨s,l,u,m⟩)
    · refine ⟨y+4,by linarith,by linarith,?_⟩
      rwa [strands,front (by linarith) (by linarith),add_sub_cancel_right]
    · exact ⟨s,by linarith,u,m⟩
  · rintro ⟨s,l,u,m⟩
    rcases le_total s (len q) with k|k
    · refine .inl ⟨s-4,by linarith,by linarith,?_⟩
      rwa [strands,front l k] at m
    · exact .inr ⟨s,k,u,m⟩

end
end HardPetal.Torus
