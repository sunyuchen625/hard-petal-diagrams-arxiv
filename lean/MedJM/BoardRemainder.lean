import BoardOpen

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {k : ℕ} {x X y : Labels} {i j z : ℝ}

theorem under (m : (i,j,z)∈chain k x y) : 0≤z := by
  rcases chain_def.mp m with ⟨_,_,t⟩|⟨_,_,t⟩
  · exact (top_at zero_le_one t).2.1
  exact (flat_at t).2.1.ge

theorem endpoint (m : (i,j,0)∈chain k x y) :
    ∃ t<k, (i=x t ∧ j=y t) ∨ (i=x t ∧ j=y (t+1)) ∨
      (t+1<k ∧ j=y (t+1) ∧ span (x t) (x (t+1)) i) := by
  rcases chain_def.mp m with ⟨t,h,u⟩|⟨t,h,u⟩
  · obtain ⟨a,_,_,_,b|b|b⟩ := top_at zero_le_one u
    · exact ⟨t,h,.inl ⟨a,b⟩⟩
    · exact ⟨t,h,.inr (.inl ⟨a,b⟩)⟩
    · exact zero_ne_one b |>.elim
  exact ⟨t,by omega,.inr (.inr ⟨h,(flat_at u).1,(flat_at u).2.2⟩)⟩

theorem endA (s : Row (k+1) y) (m : (i,y k,0)∈chain k x y) : i=x (k-1) := by
  obtain ⟨t,h,⟨_,g⟩|⟨a,g⟩|⟨l,g,_⟩⟩ := endpoint m
  · have := s.uniq (by omega) (by omega) g; omega
  · have := s.uniq (by omega) (by omega) g; rw [show k-1=t by omega,a]
  · have := s.uniq (by omega) (by omega) g; omega

theorem endB (s : Row (k+1) y) (m : (i,y 0,0)∈chain k x y) : i=x 0 := by
  obtain ⟨t,h,⟨e,g⟩|⟨_,g⟩|⟨l,g,_⟩⟩ := endpoint m
  · have := s.uniq (by omega) (by omega) g; rw [e,this]
  · have := s.uniq (by omega) (by omega) g; omega
  · have := s.uniq (by omega) (by omega) g; omega

theorem over (m : (i,j,z)∈chain k x y) :
    (∃ t<k, i=x t) ∨ (z=0 ∧ ∃ t, t+1<k ∧ span (x t) (x (t+1)) i) := by
  rcases chain_def.mp m with ⟨t,l,u⟩|⟨t,l,u⟩
  · exact .inl ⟨t,l,(top_at zero_le_one u).1⟩
  exact .inr ⟨(flat_at u).2.1,t,l,(flat_at u).2.2⟩

def outer (k : ℕ) (x : Labels) := (∀ t<k, x t<x k) ∨ (∀ t<k, x k<x t)

theorem room (l : 0<k) (s : Row (k+1) y) (e : outer k x) :
    Room (chain k x y) (x (k-1)) (x 0) (y k) (y 0) (x k) := by
  have u (t : ℕ) (a : t<k) : x t≠x k := e.elim (fun f => (f _ a).ne) (fun f => (f _ a).ne')
  refine ⟨poly_chain ..,fun g => (ne_of_gt l) (s.uniq (by omega) (by omega) g),
    u _ (by omega),u _ l,fun _ _ _ => under,?_,fun _ => endA s,fun _ => endB s⟩
  intro j z m
  rcases over m with ⟨t,h,d⟩|⟨_,t,h,a,b⟩
  · exact (u _ h) d.symm
  rcases e with g|g
  · exact (not_le.mpr (max_lt (g _ (by omega)) (g _ h))) b
  exact (not_le.mpr (lt_min (g _ (by omega)) (g _ h))) a

theorem recast (l : 0<k) (r : Row (k+1) x) (t : Row (k+1) X) (s : Row (k+1) y)
    (a : outer k x) (b : outer k X) (same : ∀ i<k, x i=X i) :
    Iso (board (k+1) x y) (board (k+1) X y) := by
  have f := room l s b
  rw [←chain_eq same (fun _ _ => rfl),←same _ l,←same (k-1) (by omega)] at f
  rw [leave l r s,leave l t s,←chain_eq same (fun _ _ => rfl),←same _ l,
    ←same (k-1) (by omega)]
  exact roll (room l s a) f

end
end HardPetal.Board
