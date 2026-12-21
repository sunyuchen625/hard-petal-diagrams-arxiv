import TorusLongitude

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section

/-- Inflate the four sides of the inner rectangle by distance d.
On the central part of each long edge the y coordinate is unchanged. -/
def expand (a b d x : ℝ) :=
  x + max (-d) (min 0 (x-(a+1))) + min d (max 0 (x-(b-1)))

variable {a b d x y : ℝ}

theorem expand_strict (a b d : ℝ) : StrictMono (expand a b d) := by
  intro x y h
  unfold expand
  apply add_lt_add_of_lt_of_le
  · exact add_lt_add_of_lt_of_le h (max_le_max le_rfl (min_le_min le_rfl (by linarith)))
  · exact min_le_min le_rfl (max_le_max le_rfl (by linarith))

theorem expand_left (w : a+1≤b) (h : 0≤d) (k : d≤1) : expand a b d a=a-d := by
  unfold expand
  rw [min_eq_right (by linarith : a-(a+1)≤0),max_eq_left (by linarith : a-(a+1)≤ -d),
      max_eq_left (by linarith : a-(b-1)≤0),min_eq_right h]
  ring

theorem expand_right (w : a+1≤b) (h : 0≤d) (k : d≤1) : expand a b d b=b+d := by
  unfold expand
  rw [min_eq_left (by linarith : 0≤b-(a+1)),max_eq_right (by linarith : -d≤0),
      max_eq_right (by linarith : 0≤b-(b-1)),min_eq_left (by linarith : d≤b-(b-1))]
  ring

theorem expand_middle (h : 0≤d) (l : a+1≤x) (u : x≤b-1) : expand a b d x=x := by
  unfold expand
  rw [min_eq_left (by linarith : 0≤x-(a+1)),max_eq_right (by linarith : -d≤0),
      max_eq_left (by linarith : x-(b-1)≤0),min_eq_right h]
  ring

theorem expand_zero (a b x : ℝ) : expand a b 0 x=x := by simp [expand]

def layer (q : ℕ) (d : ℝ) (p : Pair) : Pair :=
  (expand (-4) (tick q) d p.1,expand 1 2 d p.2)

def distOut (q : ℕ) (p : Pair) : ℝ := max (max (-4-p.1) (p.1-tick q)) (max (1-p.2) (p.2-2))

theorem inside (w : a+1≤b) (h : 0≤d) (k : d≤1) (l : a≤x) (r : x≤b) :
    a-d≤expand a b d x ∧ expand a b d x≤b+d := by
  rw [←expand_left w h k,←expand_right w h k]
  exact ⟨(expand_strict ..).monotone l,(expand_strict ..).monotone r⟩

theorem layer_dist {q : ℕ} {p : Pair} (e : fence q p) (h : 0≤d) (k : d≤1) :
    distOut q (layer q d p)=d := by
  obtain ⟨l,r,u,v,f⟩ := e
  have w : -4+1≤tick q := by linarith [tick_nn q]
  have t : (1:ℝ)+1≤2 := by norm_num
  have g := inside w h k l r
  have j := inside t h k u v
  dsimp only [layer,distOut]
  have a := expand_left w h k
  have b := expand_right w h k
  have c := expand_left t h k
  have m := expand_right t h k
  apply le_antisymm
  · simp only [max_le_iff]; constructor <;> constructor <;> linarith
  · simp only [le_max_iff]; grind

theorem layer_inj (q : ℕ) (d : ℝ) : Function.Injective (layer q d) := by
  intro p u h
  exact Prod.ext ((expand_strict ..).injective (congrArg Prod.fst h))
    ((expand_strict ..).injective (congrArg Prod.snd h))

end
end HardPetal.Torus
