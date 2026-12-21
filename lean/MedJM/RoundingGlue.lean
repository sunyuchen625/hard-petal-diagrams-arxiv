import RoundingJoin

namespace PetalProjection.Rounded
open ReturnGrid Set
noncomputable section


variable {k : ℤ} {i j : Tag} {b : Branch} {l : Layout} {q : Plane}

theorem finite (b : Branch) (l : Layout) : {i | valid b l i}.Finite := by
  let T : List Tag :=
    (List.range l.n.toNat).flatMap (fun s=>[Tag.av s,Tag.ah s,Tag.bv s,Tag.bh s]) ++
    [.topOld,.topArm,.outerOne,.toeOne,.lowerArm,.neckOne,.neckTwo,
     .upperArm,.toeTwo,.outerTwo,.floorRight,.floorLeft]
  apply T.finite_toSet.subset
  intro i h
  change valid b l i at h
  change i∈T
  cases i <;> simp [T]
  all_goals
    rename_i j
    simp [valid] at h
    exact ⟨j.toNat,by omega,by simp [Int.toNat_of_nonneg h.1]⟩

theorem away (hk : 1≤k) (u : valid b (layout k b) i) (v : valid b (layout k b) j)
    (d : i≠j) (z : q∈inner (xy (edge b (layout k b) i).a)) :
    rim (xy (edge b (layout k b) j).a) q := by
  intro t
  exact Set.disjoint_left.mp (boxesDisjoint hk b u v d)
    (inner_sub _ z) (inner_sub _ ⟨t.1.le,t.2.le⟩)

theorem fixed_trans {f g : Pair} (a : f.fixed q) (c : g.fixed q) :
    (f.trans g).fixed q := by
  constructor
  · intro t; simp only [Pair.trans,Flow.thenDo,a.1 t,c.1 t]
  intro t x y
  simp only [Pair.trans,Flow.thenDo,a.2 t x y,c.2 t x y]

def Partial (b : Branch) (l : Layout) (T : Set Tag) (f : Pair) :=
  (∀ q, (∀ i∈T, rim (xy (edge b l i).a) q) → f.fixed q) ∧
  ∀ i∈T, ∀ s∈Icc (0:ℝ) 1, f.up.f (stop,piece b l i s)=patch b l i 1 s

theorem partial_flow (hk : 1≤k) (b : Branch) (T : Set Tag) (m : T.Finite)
    (h : T⊆{i | valid b (layout k b) i}) : ∃ f, Partial b (layout k b) T f := by
  induction T,m using Set.Finite.induction_on with
  | empty =>
    exact ⟨.still,fun _ _ => ⟨fun _ => rfl,fun _ _ t => rfl⟩,by simp⟩
  | @insert i T d _ ih =>
    have g : valid b (layout k b) i := h (mem_insert ..)
    have a : T⊆{i | valid b (layout k b) i} := (subset_insert i T).trans h
    obtain ⟨f,c,r⟩ := ih a
    let e := edge b (layout k b) i
    let w := edge b (layout k b) (prev b (layout k b) i)
    obtain ⟨u,v,t⟩ := join_flow (xy e.a) (noBacktrack hk b i g) w.b.z e.a.z
    refine ⟨f.trans u,fun q o => fixed_trans (c q fun j j' => o j (.inr j'))
      (v _ (o i (mem_insert ..))),?_⟩
    rintro j (rfl|y) s z
    · have p := c _ (fun j y => away hk g (a y) (by rintro rfl;contradiction)
        (piece_inside _ _ _ z))
      simp only [Pair.trans,Flow.thenDo,p.2 stop _ rfl]
      exact t s z
    have p := v _ (away hk (a y) g (by rintro rfl;contradiction)
      (patchContained _ _ _ (by norm_num : (1:ℝ)∈Icc (0:ℝ) 1) z))
    simp only [Pair.trans,Flow.thenDo,r j y s z]
    exact p.2 stop _ rfl

end
end PetalProjection.Rounded
