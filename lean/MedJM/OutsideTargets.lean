import OutsideRoute

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

open Space Trail
variable {p q w : Word} {N : ℕ}

/-- The value to a prescribed endpoint and the value to the first
shorter word agree. The very same path works for any two drawings. -/
theorem prescribed (a : Diagram p K) (m : IsLeast (lengths K) p.length)
    (l : p.length+8≤N) (o : N%2=1) :
    ∃ w, TwoAt p w N ∧ (∃ D, Diagram w D) ∧
      ∃ t : Path w p, t.ordinary ∧ t.peak=N+2 ∧ t.inserts=1 ∧
      ∀ D, Diagram w D → Realizes t D K ∧ Spherical K D ∧ IsLeast (peaks w D) (N+2) := by
  rw [length_set a.reads.presented.1] at m
  obtain ⟨w,b,_,u,_⟩ := Star.prescribed a.reads m l o
  obtain ⟨_,s,z,_,v,_,_,h,j⟩ := b.attains
  refine ⟨w,b,⟨_,canonical b.valid⟩,_,v,h,j,fun D r => ?_⟩
  rw [peak_set r]
  exact ⟨realize _ r a,u D r.reads⟩

theorem arbitrary (a : Diagram p K) (l : 5*p.length+4≤N) (o : N%2=1) :
    ∃ w, FourAt p w N ∧ (∃ D, Diagram w D) ∧
      ∃ t : Path w p, t.ordinary ∧ t.peak=N+4 ∧
      ∀ D, Diagram w D → Realizes t D K ∧ Spherical K D ∧
        (IsLeast (lengths K) p.length → IsLeast (peaks w D) (N+4)) := by
  obtain ⟨w,b,_,u,v⟩ := Star.arbitrary a.reads l o
  obtain ⟨_,s,z,_,g,_,_,h⟩ := b.attains
  refine ⟨w,b,⟨_,canonical b.valid⟩,_,g,h,fun D r => ⟨realize _ r a,u D r.reads,?_⟩⟩
  rw [length_set a.reads.presented.1,peak_set r]
  exact fun m => (v m).1 D r.reads

theorem connection (a : Diagram p K) (b : Diagram q D) (c : Connection) :
    Spherical K D ↔ ∃ t : Path p q, Realizes t K D := by
  rw [a.reads.moves b.reads c]
  exact ⟨fun ⟨t⟩ => ⟨t,realize t a b⟩,fun ⟨t,_⟩ => ⟨t⟩⟩

end
end HardPetal.Petal.Fill.Outside
