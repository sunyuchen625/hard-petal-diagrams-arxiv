import AngularSplice

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G} {a : ℕ → G}
variable {w : Word} {p q : V} {b : ℕ}

abbrev Strip (n : ℕ) := {b : ℕ // 0<b ∧ b<N n}
inductive Site (n : ℕ)
  | sky
  | floor
  | mid (b : Strip n)

def patch (n : ℕ) (w : Word) : Site n → Set V
  | .sky => Flat.up (curve w)
  | .floor => Flat.down (curve w)
  | .mid b => band n b

def frames (n : ℕ) (w : Word) (a : ℕ → G) (U D : Strip n → ℕ → G) : Site n → V → G
  | .sky => highFrame G
  | .floor => lowFrame n a
  | .mid b => splice n w a (U b) (D b)

theorem same (u : V → G) (p : V) : Good u u p := Eventually.of_forall fun _ => by simp

theorem Legal.good (f : Legal w n) (a : ℕ → G) (p : V) (x : p∈Flat.up (curve w))
    (y : p∈Flat.down (curve w)) : Good (highFrame G) (lowFrame n a) p := by
  filter_upwards [tag_local f a p x y] with q e
  simp [highFrame,lowFrame,e]

variable {U D : Strip n → ℕ → G}
def assemble (f : Legal w n) (s : ∀ b : Strip n, Scheme n w a b (U b) (D b)) :
    Atlas (curve w)ᶜ G where
  Ix := Site n
  patch := patch n w
  frame := frames n w a U D
  inside j := by
    cases j with
    | sky => exact Flat.inside _ _
    | floor => exact Flat.inside _ _
    | mid b => exact f.free b
  isOpen j := by
    cases j with
    | sky => exact sky_open (Board.compact_poly (poly_curve w)) _
    | floor => exact sky_open (Board.compact_poly (poly_curve w)) _
    | mid b => exact band_open n b
  cover p k := by
    rcases f.windows k with g|g|⟨b,l,t,v⟩
    · exact ⟨.sky,g⟩
    · exact ⟨.floor,g⟩
    exact ⟨.mid ⟨b,l,t⟩,v⟩
  constant i j p k l := by
    cases i <;> cases j
    · exact same _ _
    · exact f.good a p k l
    · rename_i b
      exact ((s b).high_ok f b.property.1 b.property.2 l k).flip
    · exact (f.good a p l k).flip
    · exact same _ _
    · rename_i b
      exact ((s b).low_ok f b.property.1 b.property.2 l k).flip
    · rename_i b
      exact (s b).high_ok f b.property.1 b.property.2 k l
    · rename_i b
      exact (s b).low_ok f b.property.1 b.property.2 k l
    rename_i b c
    obtain rfl := show b=c from Subtype.ext (bands (n:=n) (b:=b.val) (i:=c.val) k l)
    exact same _ _

theorem trivial {A : Set V} (C : Atlas A G) (i : C.Ix) : Triv C (C.patch i) (C.frame i) := by
  intro j p k l
  exact (C.constant i j p k l).filter_mono nhdsWithin_le_nhds

theorem Legal.build_reading (f : Legal w n) (z : law n w a) :
    ∃ C : Atlas (curve w)ᶜ G, ∃ u v, Reading n (curve w) C u v a := by
  choose U D s using fun b : Strip n => build (z b b.property.1 b.property.2)
  let C := assemble f s
  have k := Board.compact_poly (poly_curve w)
  refine ⟨C,highFrame G,lowFrame n a,
    ⟨Flat.inside _ _,sky_open k _,sky_connected k one_ne_zero,trivial C Site.sky⟩,
    ⟨Flat.inside _ _,sky_open k _,sky_connected k (neg_ne_zero.mpr one_ne_zero),trivial C Site.floor⟩,
    ?_,?_⟩
  · intro p g; simp [highFrame,lowFrame,zero f.depth g]
  intro i l p g; simp [highFrame,lowFrame,one f.depth l g]

/-- Recover the flat tests of the actual complement from finite cyclic
equations and conversely realize every solution by an atlas. -/
theorem equations (f : Legal w n) (B : Test G) :
    passes B (curve w) ↔ ∃ a, law n w a ∧ B (fun _ r => fixed n a r) := by
  have k := Board.compact_poly (poly_curve w)
  constructor
  · rintro ⟨C,t⟩
    obtain ⟨u,v,a,r⟩ := reading f.depth k f.ink C
    refine ⟨a,?_,(r.test f.depth k f.simple f.ink B).mp t⟩
    intro b _ _
    obtain ⟨U,D,s⟩ := f.scheme r b
    exact s.closed
  rintro ⟨a,l,t⟩
  obtain ⟨C,u,v,r⟩ := f.build_reading l
  exact ⟨C,(r.test f.depth k f.simple f.ink B).mpr t⟩

#print axioms equations

end
end HardPetal.Angular
