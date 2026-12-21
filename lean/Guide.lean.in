import MedJMComplete

/-!
Reader's companion to *Obstructions to simplifying petal diagrams of knots*.
The import contains only the compiled mathematical modules. The examples
type-check independently stated versions of the claims. The print commands
let a reader inspect the definitions below those claims in Guide.log.
-/

open HardPetal
open HardPetal.Petal HardPetal.Space
open HardPetal.Trail

-- Replacement proof directly on projected polygonal boundaries.
#print Petal.Fill.Roof.Chain
#print Petal.Fill.Roof.SimpleLoop
#check Petal.Fill.Roof.SimpleLoop.reduce
#check Petal.Fill.Roof.replace
#check Petal.Fill.Roof.family
#print Petal.Fill.Cut.Germs
#print Petal.Fill.Cut.Boundary
#check Petal.Fill.Cut.Boundary.small
#check Petal.Fill.Cut.Boundary.unlabelled
#check Petal.Fill.Cut.centered

-- Read heights off an actual diagram, without a supplied chart or word.
#print Petal.Fill.Star.Neighbors
#print Petal.Fill.Star.Raw
#print Petal.Fill.Star.Raw.word
#print Petal.Fill.Star.Reads
#print Petal.Fill.Star.lengths
#print Petal.Fill.Star.peaks
#check Petal.Fill.Star.Neighbors.order
#check Petal.Fill.Star.ordered
#check Petal.Fill.Star.axes
#check Petal.Fill.Star.Axes.det
#check Petal.Fill.Star.Axes.iso
#check Petal.Fill.Star.Raw.exists_chart
#check Petal.Fill.Star.Raw.unlabelled
#check Petal.Fill.Star.include_draws
#check Petal.Fill.Star.canonical
#check Petal.Fill.Star.Reads.knot
#check Petal.Fill.Star.Reads.valid
#check Petal.Fill.Star.same_word
#check Petal.Fill.Star.same_knot
#check Petal.Fill.Star.invariant
#check Petal.Fill.Star.length_set
#check Petal.Fill.Star.actual_minimum
#check Petal.Fill.Star.Reads.least
#check Petal.Fill.Star.Reads.peaks
#check Petal.Fill.Star.actual_peak
#check Petal.Fill.Star.Reads.moves
#check Petal.Fill.Star.Reads.positive
#check Petal.Fill.Star.doubling
#check Petal.Fill.Star.spectrum
#check Petal.Fill.Star.prescribed
#check Petal.Fill.Star.arbitrary

-- Global nonnesting and arbitrary direction of travel.
#print Petal.Fill.Outside.exterior
#print Petal.Fill.Outside.lobe
#print Petal.Fill.Outside.Unnested
#print Petal.Fill.Outside.Drawing
#print Petal.Fill.Outside.Drawing.oriented
#print Petal.Fill.Outside.Drawing.read
#print Petal.Fill.Outside.Diagram
#print Petal.Fill.Outside.Realizes
#print Petal.Fill.Outside.lengths
#print Petal.Fill.Outside.peaks
#check Petal.Fill.Outside.variation
#check Petal.Fill.Outside.Counts.zero
#check Petal.Fill.Outside.sides
#check Petal.Fill.Outside.Drawing.sector
#check Petal.Fill.Outside.Drawing.orientation
#check Petal.Fill.Outside.Drawing.reverse_turn
#check Petal.Fill.Outside.Drawing.unlabelled
#check Petal.Fill.Outside.unnested
#check Petal.Fill.Outside.canonical
#check Petal.Fill.Outside.same_word
#check Petal.Fill.Outside.invariant
#check Petal.Fill.Outside.realize
#check Petal.Fill.Outside.achieves
#check Petal.Fill.Outside.length_set
#check Petal.Fill.Outside.actual_minimum
#check Petal.Fill.Outside.peak_set
#check Petal.Fill.Outside.minimum
#check Petal.Fill.Outside.doubling
#check Petal.Fill.Outside.spectrum
#check Petal.Fill.Outside.prescribed
#check Petal.Fill.Outside.arbitrary
#check Petal.Fill.Outside.connection

-- Numbered results. The typeset statements have the same order.
#check Article.theorem11
#check Article.theorem12
#check Article.theorem13
#check Article.theorem14
#check Article.theorem15
#check Article.lemma21
#check Article.lemma22
#check Article.lemma23
#print ReturnGrid.Arms.firstTop
#print ReturnGrid.Arms.firstBottom
#print ReturnGrid.Arms.secondTop
#print ReturnGrid.Arms.secondBottom
#print ReturnGrid.Arms.Level
#check ReturnGrid.Arms.footing
#check Article.lemma31
#check Article.lemma32
#check Article.lemma41
#check Article.lemma42
#check Article.theorem51

-- The conventions on words, moves and the two notions of cost.
#print IsPetalWord
#print CyclicEq
#print rotHeight
#print symWord
#print tPlusAt
#print TPlusStep
#print TMinusAtHead
#print pairsAtZero
#print validOtherPair
#print swapMW
#print XMoveAtZero
#print StepM
#print Shield.Step0
#print ReachableBounded
#print Trail.Op
#print Trail.Allows
#print Trail.Path
#print Trail.Path.steps
#print Trail.Path.ordinary
#print Trail.Path.peak
#print Trail.Path.inserts
#print Trail.Path.first
#check Trail.bounded_iff
#check Trail.ordinary_iff
#check Trail.counted_iff
#check Trail.Path.maximum
#check Trail.Path.attained
#check Trail.stop_early

-- A geometric knot is represented by its polygonal image.
#print Petal.curve
#print Petal.Projection
#print Warp.Knot
#print Warp.Poly
#check Petal.realization
#print Warp.CompactSphere.S3
#print Warp.CompactSphere.Within
#print Warp.CompactSphere.cap
#print Joint.Aff
#print Joint.Cell
#print Joint.Map
#print Joint.Piece
#print Joint.Pieces
#print Space.PL
#print Space.Level
#print Space.move
#print Space.Spherical
#check Space.Spherical.eventual
#check Petal.step
#check Trail.change
#print Space.related
#print Space.Lower
#print Space.Least
#print Space.Presented
#print Space.sizes
#print Space.petalNumber
#print Space.reaches
#print Space.ReducibleToMinimum
#print Space.leastPeak
#print Space.excess
#check Space.minimum
-- Projections with triangulated outer polygons, arbitrary ordered
-- slopes, height labels and boundary lifts.
#print Petal.Fill.Cap
#print Petal.Fill.Picture
#print Petal.Fill.Drawing
#print Petal.Fill.Loop
#print Petal.Fill.Draws
#check Petal.Fill.model
#check Petal.Fill.unique_knot
#check Petal.Fill.invariant
#check Petal.Fill.actual_minimum
#check Petal.Fill.Draws.minimum
#check Petal.Fill.unlabelled
#check Petal.Fill.read_back
#check Petal.Fill.actual_peak
#check Petal.Fill.prescribed
#check Petal.Fill.arbitrary
#check Trail.minimum
#check Space.at_peak
#check Space.even_excess
#check Space.reflected
#check Space.of_connectivity
#print Trail.Connection
#check Trail.Connection.moves
#check Trail.Connection.value
#check Trail.Connection.linear

section
variable {p q : Word} {N k : ℕ}

-- 1.1. Any path, including height changes and reflections.
#print Omega.InDihedralOrbit
#print Omega.Rigid
#print MedJM.AfterOne
#check Trail.obstruction
#check MedJM.after_one

example (v : IsPetalWord p) (h : Omega.Rigid p)
    (t : Trail.Path p q) (d : q.length < p.length) :
    p.length + 2 ≤ t.peak ∧
    (5 ≤ p.length →
      (¬ ∃ a b c z, Omega.InDihedralOrbit p a ∧ TPlusStep a b ∧
          CyclicEq b c ∧ XMoveAtZero c z) → p.length + 4 ≤ t.peak) :=
  Trail.obstruction v h t d

-- 2.1 to 2.3. Full cyclic arcs, not just arcs avoiding the reading cut.
#print Omega.HasModUnitGap
#print Omega.OnFullEvenArc
#check Omega.orbit_admits_deletion_iff
#check Trail.parity
#check Omega.lemma21_evenArc
#print Exchange.Witness
#print Exchange.start
#print Exchange.size
#print Exchange.Inside
#print Exchange.Outside
#check Exchange.iff_witness
#check Exchange.arc_index
#check Exchange.full
#print Chords.returns
#check Chords.return_iff
#print Chords.isolated
#check Trail.lemma23

-- 1.2 and 3.1–3.2. The index of linearWord is half the length rounded down.
#print linearWord
#print Space.Blocked
#print Space.Peak
#print Space.Values
#print Torus.target
#check ReturnGrid.manuscriptLemma31
#check Warp.manuscript32
#check Warp.CompactSphere.lemma32
#check Torus.identification
#check Space.theorem12
#check Space.doubling_values
#print Trail.Optimal
#print Trail.seven
#print Trail.four
#check Trail.plus
#check Trail.minus
#check Space.four_endpoint
#check Space.chiral

example (h : 1 ≤ k) :
    Spherical (curve (linearWord (2*k))) (Torus.target (2*k+1) true) ∧
    Spherical (curve (linearWord (2*k+1))) (Torus.target (2*k+1) false) :=
  Space.theorem12.2.2.2.1 _ h

example (h : 2 ≤ k) :
    ∃ t : Trail.Path (linearWord (2*k)) (PetalDescent.Seven.endpoint (k-2)),
      t.ordinary ∧ t.first ∧ t.steps.length = 7 ∧ t.peak = 4*k+5 ∧
      t.inserts = 2 ∧ ∀ q, ∀ s : Trail.Path (linearWord (2*k)) q,
        q.length < 4*k+1 → 4*k+5 ≤ s.peak ∧ 2 ≤ s.inserts := by
  obtain ⟨t,e,o,f,x,u,g⟩ := Trail.plus h
  refine ⟨t,o,f,by rw [e]; rfl,x,u,fun q s l => g _ s ?_⟩
  rw [linearWord_length]
  omega

example (h : 1 ≤ k) :
    ∃ t : Trail.Path (linearWord (2*k+1)) (PetalDescent.W (k-1)),
      t.ordinary ∧ t.first ∧ t.steps.length = 4 ∧ t.peak = 4*k+5 ∧
      t.inserts = 1 ∧ ∀ q, ∀ s : Trail.Path (linearWord (2*k+1)) q,
        q.length < 4*k+3 → 4*k+5 ≤ s.peak ∧ 1 ≤ s.inserts := by
  obtain ⟨t,e,o,f,x,u,g⟩ := Trail.minus h
  refine ⟨t,o,f,by rw [e]; rfl,x,u,fun q s l => g _ s ?_⟩
  rw [linearWord_length]
  omega

-- 1.3. All minima use spherical equivalence.
#check Space.small
#check Space.unknot
#check Trail.omega
example (o : N%2 = 1) :
    (∃ w : Word, IsPetalWord w ∧ w.length=N ∧ Spherical (curve [0]) (curve w) ∧
      ∃ r : ReducibleToMinimum w, 0 < excess w r) ↔ 9 ≤ N :=
  Space.unknot o

-- 4.1 and 4.2. The table is exhaustive in both directions.
#check MedJM.Columns.plus_candidates_iff
#check MedJM.Columns.minus_candidates_iff
#print Block.image
#print Block.inflate
#check Trail.lemma42

-- 1.4 and 1.5. A path must end at the specified word itself.
#check Trail.prescribed
#check Trail.arbitrary
#print Trail.FourAt
#check Trail.first_four
#check Trail.covered
#check Space.prescribed
#check Space.arbitrary
#check Space.all_sizes
#check Space.offset

example (g : IsPetalWord p)
    (m : ∀ q, IsPetalWord q → Spherical (curve p) (curve q) → p.length ≤ q.length)
    (l : p.length+8 ≤ N) (o : N%2 = 1) :
    ∃ w : Word, IsPetalWord w ∧ w.length=N ∧ Spherical (curve w) (curve p) ∧
      (∃ t : Trail.Path w p, t.ordinary ∧ t.peak=N+2 ∧ t.inserts=1) ∧
      (∀ q, ∀ s : Trail.Path w q, q.length<N → N+2≤s.peak ∧ 1≤s.inserts) ∧
      ∃ r : ReducibleToMinimum w, leastPeak w r=N+2 ∧ excess w r=2 :=
  Trail.prescribed g m l o

example (g : IsPetalWord p) (l : 5*p.length+4 ≤ N) (o : N%2 = 1) :
    ∃ w : Word, IsPetalWord w ∧ w.length=N ∧ Omega.Rigid w ∧
      Spherical (curve w) (curve p) ∧
      (∃ t : Trail.Path w p, t.ordinary ∧ t.peak=N+4) ∧
      (∀ q, ∀ s : Trail.Path w q, q.length<N → N+4≤s.peak ∧ 2≤s.inserts) ∧
      (Least p → ∃ r : ReducibleToMinimum w, leastPeak w r=N+4 ∧ excess w r=4) :=
  Trail.arbitrary g l o
end

-- Larger steps. The final inference from the cited bound is separate.
#print Grid.Shape
#check Strand.larger_steps
#check Strand.barrier
#check Space.mirror_number
#check Strand.same_number
#check Strand.parameters
#check Strand.application
#check Trail.Connection.larger
-- A uniform variant with a stronger input.
#print Strand.KimBound
#check Strand.hard

-- Last paragraph of Section 4. The Lee and Lee word and the two costs.
#print MedJM.Braided.seed
#print MedJM.Braided.stabilize
#print MedJM.Braided.factors
#print MedJM.Braided.recipe
#check MedJM.Braided.remark44
#check MedJM.Braided.definition45
#check MedJM.Braided.representative
#check MedJM.Braided.examples
#print MedJM.Braided.Pair
#check MedJM.Braided.application

-- 5.1. The uniform sample has one representative with initial height zero.
open PetalProbability PetalProbability.Events
open Filter Asymptotics
#print PetalProbability.Height
#print PetalProbability.Cycle
#print PetalumaBridge.CyclicCycle
#print Events.prob
#print Events.word
#print Events.A
#print Events.B
#print Events.R
#print Events.D
#print Events.C
#print HardPetal.Block.Safe
#print Chance.N
#check Events.chain
#check Events.h_iff
#check PetalProbability.theorem51
#check Chance.abstract_limits

section
open Chance
example :
    ((fun m => prob (m:=m) (fun p => A p ∧ B p) -
      Real.exp (-2)*(1/N m + 3/(2*(N m)^2))) =O[atTop] fun m => (N m)⁻¹^3) ∧
    ((fun m => prob (m:=m) R -
      Real.exp (-2)*(1 - 5/N m - 3/(2*(N m)^2))) =O[atTop] fun m => (N m)⁻¹^3) ∧
    ((fun m => prob (m:=m) D -
      Real.exp (-2)*(1 - 4/N m - 6/(N m)^2)) =O[atTop] fun m => (N m)⁻¹^3) ∧
    ((fun m => prob (m:=m) C - Real.exp (-3)) =O[atTop] fun m => (N m)⁻¹) ∧
    ∀ m, 2≤m →
      prob (m:=m) (fun p => A p ∧ B p) ≤ 3/8*(N m*(N m+2)/((N m-2)*(N m-4)*(N m-6))) ∧
      |prob (m:=m) A - Real.exp (-2)| ≤ 9/(4*N m) ∧
      |prob (m:=m) R - Real.exp (-2)| ≤ 3/N m :=
  PetalProbability.theorem51
end

-- The minimum over sets of vertices, the two actual paths and the
-- probability statements over original edges, chords and paths.
#print Trail.VertexCover
#check Trail.cover_least
#check Trail.first_by_cover
#print Trail.TwoAt
#check Trail.both_rigid
#print PetalProbability.Events.noDescent
#print PetalProbability.Events.noIsolated
#check PetalProbability.Events.path51
#check PetalProbability.Chance.exceptional_prob
#check PetalProbability.Chance.outside
#check PetalProbability.Events.conditional_h
#check PetalProbability.Events.h_paths

-- Supplementary reductions, arrays and counts.
#check Drawing.Four.figure
#check Space.figure_number
#check FigureEight.Layers.replay
#check FigureEight.Layers.record_count
#check MedJM.S1.optimal
#check MedJM.Columns.plus_data
#check MedJM.Columns.minus_data
#check PetalProjection.Rounded.ambient
#check PetalProjection.Rounded.double_locus
#check PetalProbability.Frequency.s4
