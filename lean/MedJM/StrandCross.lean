import StrandTime

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

variable {x y z t w : ℝ}

def overpass (D : ℕ) (t : ℝ) := bar (size D) 0 t 1

theorem open_lane (h : j<D-1) (p : (x,y,z)∈overpass D t)
    (q : (x,y,w)∈side t true j) : x=highX D (y-t) ∧ z=0 := by
  have e : (j:ℝ)+1≤size D := by unfold size;exact_mod_cast Nat.succ_le_of_lt h
  have u : (0:ℝ)≤j := by positivity
  obtain ⟨_,_,a,_⟩ := side_set.mp q
  unfold track at a
  simp only [overpass,bar,mem_union,interp,stay,Prod.mk.injEq] at p
  rcases p with (⟨r,l,k,f,g,_⟩|⟨r,l,k,rfl,rfl,rfl⟩)|⟨r,l,k,f,g,_⟩
  · unfold blend at g
    exfalso;linarith
  · unfold highX blend
    constructor <;> ring
  · unfold blend at g
    exfalso;linarith

theorem central (D : ℕ) (l : -1/2≤y-t) (u : y-t≤1/2) :
    (highX D (y-t),y,0)∈overpass D t := by
  refine .inl (.inr (interp.mpr ⟨y-t+1/2,by linarith,by linarith,?_⟩))
  simp only [Prod.mk.injEq,blend,highX]
  exact ⟨by ring,by ring,by ring⟩

/-- All projected intersections are interior, with the same depth
order. This equivalence includes both short ramps of the overpass. -/
theorem crossing (h : j<D-1) :
    ((x,y,z)∈overpass D t ∧ (x,y,w)∈side t true j) ↔
    y=t+moment D j ∧ x=track j (moment D j) ∧ z=0 ∧ w=1 := by
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨a,c⟩ := open_lane h p q
    obtain ⟨_,_,b,d⟩ := side_set.mp q
    have r := (unique_time ..).mp (a.symm.trans b)
    rw [r] at b
    exact ⟨by linarith,b,c,d⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨a,c⟩ := mark h
  have s : t+moment D j-t=moment D j := by ring
  constructor
  · rw [←(unique_time D j _).mpr rfl]
    simpa only [s] using central D
      (show -1/2≤t+moment D j-t by linarith) (by linarith)
  exact side_set.mpr ⟨by linarith,by linarith,by rw [s],rfl⟩

theorem sign (D j : ℕ) (u : ℝ) :
    (u<moment D j → track j u<highX D u) ∧
    (moment D j<u → highX D u<track j u) := by
  have a : 0<(2*size D+1)/2 := by linarith [denom D]
  constructor
  · intro e
    rw [←sub_pos,transverse];exact mul_pos a (sub_pos.mpr e)
  intro e
  rw [←sub_neg,transverse]
  exact mul_neg_of_pos_of_neg a (sub_neg.mpr e)

theorem lanes_below (i j : ℕ) (u : ℝ) : track i u<track j u ↔ i<j := by simp [track]

end
end HardPetal.Strand
