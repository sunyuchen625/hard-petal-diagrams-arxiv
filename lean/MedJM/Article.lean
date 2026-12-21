import OutsideTargets
import ExchangeFull
import TrailLemmas
import CoverPaths
import PrintedPairs
import Checked
import WarpS3
import ReturnArms

/-!
# Obstructions to simplifying petal diagrams of knots

The numbered statements, in paper order. Heights and places start at zero.
A word is given together with its validity proof. The diagrams in the
statements are actual subsets of space. See `Petal.Fill.Outside.actual_minimum`
for the equivalent formulation allowing different drawings of one word.

`Connection` names the cited completeness implication. Its only occurrence
here is inside one conjunct of Theorem 1.2. In particular the obstruction
to reaching *any* minimum at the starting cap is independent of that input.
-/

namespace HardPetal.Article
noncomputable section

open Petal Space Trail Omega
section Knots
variable {p q : Word} {N : ℕ}

theorem theorem11 (v : IsPetalWord p) (h : Rigid p)
    (t : Path p q) (d : q.length < p.length) :
    p.length + 2 ≤ t.peak ∧
    (5 ≤ p.length →
      (¬ ∃ a b c z, InDihedralOrbit p a ∧ TPlusStep a b ∧
          CyclicEq b c ∧ XMoveAtZero c z) → p.length + 4 ≤ t.peak) :=
  Trail.obstruction v h t d

/-- The subscript of linearWord is n, with N = 2n+1. The extremal paths
list every move and attain the two lower bounds simultaneously. -/
theorem theorem12 :
    (∀ n, 2 ≤ n → IsPetalWord (linearWord n) ∧ Rigid (linearWord n)) ∧
    Least (linearWord 2) ∧
    (∀ k, 1 ≤ k →
      Spherical (curve (linearWord (2*k))) (Torus.target (2*k+1) true) ∧
      Spherical (curve (linearWord (2*k+1))) (Torus.target (2*k+1) false)) ∧
    (∀ n, 3 ≤ n →
      petalNumber _ (presented (linearWord_isPetalWord n)) < 2*n+1 ∧
      ¬reaches (linearWord n) (2*n+1) ∧
      ∀ r : ReducibleToMinimum (linearWord n), 2 ≤ excess _ r) ∧
    (Connection → ∀ n, 3 ≤ n → ∃ r : ReducibleToMinimum (linearWord n), 0 < excess _ r) ∧
    (∀ k, 2 ≤ k → ∃ t : Path (linearWord (2*k)) (PetalDescent.Seven.endpoint (k-2)),
      t.steps = seven (4*k+1) ∧ t.steps.length = 7 ∧ Optimal t (4*k+5) 2) ∧
    (∀ k, 1 ≤ k → ∃ t : Path (linearWord (2*k+1)) (PetalDescent.W (k-1)),
      t.steps = four (4*k+3) ∧ t.steps.length = 4 ∧ Optimal t (4*k+5) 1) ∧
    Values (linearWord 3) 7 2 ∧ Values (linearWord 4) 9 4 ∧
    Values (linearWord 5) 11 2 ∧ Values (linearWord 6) 13 4 ∧ Values (linearWord 7) 15 2 := by
  refine ⟨fun n hn => ⟨linearWord_isPetalWord n,Space.theorem12.1 n hn⟩,
    Space.theorem12.2.1,Space.theorem12.2.2.2.1,doubling_positive,?_,?_,?_,doubling_values⟩
  · intro c n hn
    obtain ⟨r,a⟩ := c.linear n hn
    exact ⟨r,by omega⟩
  · intro k hk
    obtain ⟨t,e,h⟩ := Trail.plus hk
    exact ⟨t,e,by rw [e];rfl,h⟩
  intro k hk
  obtain ⟨t,e,h⟩ := Trail.minus hk
  exact ⟨t,e,by rw [e];rfl,h⟩

theorem theorem13 (o : N%2 = 1) :
    ((∃ w : Word, IsPetalWord w ∧ w.length = N ∧ Spherical (curve [0]) (curve w) ∧
      ∃ r : ReducibleToMinimum w, 0 < excess w r) ↔ 9 ≤ N) ∧
    (9 ≤ N → let w := Omega.word N
      IsPetalWord w ∧ w.length = N ∧ Rigid w ∧ Spherical (curve w) (curve [0]) ∧
      (∃ t : Path w [0], t.peak = N+2 ∧ t.inserts = 1) ∧
      (∀ q, ∀ s : Path w q, q.length < N → N+2 ≤ s.peak ∧ 1 ≤ s.inserts) ∧
      ∃ r : ReducibleToMinimum w, leastPeak w r = N+2 ∧ excess w r = 2) :=
  ⟨Space.unknot o, Trail.omega o⟩

theorem theorem14 (g : IsPetalWord p)
    (m : ∀ q, IsPetalWord q → Spherical (curve p) (curve q) → p.length ≤ q.length)
    (l : p.length+8 ≤ N) (o : N%2 = 1) :
    ∃ w : Word, IsPetalWord w ∧ w.length = N ∧ Spherical (curve w) (curve p) ∧
      (∃ t : Path w p, t.ordinary ∧ t.peak = N+2 ∧ t.inserts = 1) ∧
      (∀ q, ∀ s : Path w q, q.length < N → N+2 ≤ s.peak ∧ 1 ≤ s.inserts) ∧
      ∃ r : ReducibleToMinimum w, leastPeak w r = N+2 ∧ excess w r = 2 :=
  Trail.prescribed g m l o

theorem theorem15 (g : IsPetalWord p) (l : 5*p.length+4 ≤ N) (o : N%2 = 1) :
    ∃ w : Word, IsPetalWord w ∧ w.length = N ∧ Rigid w ∧
      Spherical (curve w) (curve p) ∧
      (∃ t : Path w p, t.ordinary ∧ t.peak = N+4) ∧
      (∀ q, ∀ s : Path w q, q.length < N → N+4 ≤ s.peak ∧ 2 ≤ s.inserts) ∧
      (Least p → ∃ r : ReducibleToMinimum w, leastPeak w r = N+4 ∧ excess w r = 4) :=
  Trail.arbitrary g l o

open Chords

theorem lemma21 (g : IsPetalWord p) (l : 3 ≤ p.length) :
    ((∃ q z, InDihedralOrbit p q ∧ TMinusAtHead q z) ↔ HasModUnitGap p) ∧
    (∀ r b q, r < p.length → b < p.length → XMoveAtZero (orbitWord p r b false) q →
      ∃ u v m w, Exchange.Witness p q r b u v m w ∧
        (Exchange.size p.length u v % 2 = 0 ∧ (p.length-4-Exchange.size p.length u v)%2=1) ∧
        ∀ j, 2*j+1<Exchange.size p.length u v →
          let t := (Exchange.start p.length u v+2*j)%p.length
          let e := Exchange.rotated p r t
          t ≠ b ∧ (t+1)%p.length ≠ b ∧
            e ∈ pairsAtZero (orbitWord p r b false) ∧
            ((Exchange.Inside m w e.1 ∧ Exchange.Inside m w e.2) ∨ (Exchange.Outside m w e.1 ∧ Exchange.Outside m w e.2))) ∧
    ∀ u v, DisjointEdges p.length u v →
      let a := v-u-2
      let b := p.length-2-(v-u)
      a+b+4 = p.length ∧ (a%2=0 ↔ u%2=v%2) ∧ (b%2=0 ↔ u%2≠v%2) ∧
      ∀ r j m w, r < p.length → j < p.length →
        Paired p.length j u → Paired p.length j v → m+2 ≤ w → w+1 < p.length →
        Distinguished p.length r m w (p[u]!,p[(u+1)%p.length]!)
          (p[v]!,p[(v+1)%p.length]!) →
        (∀ e ∈ pairsAtZero (orbitWord p r j false), validOtherPair m w e.1 e.2 = true) →
        ∀ t, OnFullEvenArc p.length u v t →
          Paired p.length j t ∧
          let x := spin p.length r p[t]!
          let y := spin p.length r p[(t+1)%p.length]!
          x ≠ m ∧ x ≠ m+1 ∧ x ≠ w ∧ x ≠ w+1 ∧
          y ≠ m ∧ y ≠ m+1 ∧ y ≠ w ∧ y ≠ w+1 ∧
          (m+2 ≤ x ∧ x ≤ w-1 ↔ m+2 ≤ y ∧ y ≤ w-1) := by
  refine ⟨orbit_admits_deletion_iff g l,fun _ _ _ => Exchange.full g,?_⟩
  intro u v d
  obtain ⟨s,e,f⟩ := Trail.parity g.1 d
  exact ⟨s,e,f,fun _ _ _ _ i j x y a b c h _ t => lemma21_evenArc g i j d x y a b c h t⟩

theorem lemma22 (g : IsPetalWord p) (l : 5 ≤ p.length) :
    returns p ↔ ¬HasModUnitGap p :=
  Chords.return_iff g l

theorem lemma23 (g : IsPetalWord p) (l : 5 ≤ p.length) :
    ((∃ r u v z, InDihedralOrbit p r ∧ TPlusStep r u ∧
      InDihedralOrbit u v ∧ XMoveAtZero v z) ↔ ∃ q, CyclicEq p q ∧ isolated q) ∧
    ((∃ q, CyclicEq p q ∧ isolated q) →
      ∃ u v z, TPlusStep p u ∧ CyclicEq u v ∧ XMoveAtZero v z) :=
  Trail.lemma23 g l

section Grid
open ReturnGrid AmbientTriangle

/-- The isotopy fixes the static part pointwise. The two endpoints of
each spine are given after the conversion from quarter rows. -/
theorem lemma31 {k : ℤ} (hk : 1 ≤ k) (b : ReturnGrid.Branch) :
    let l := layout k b
    let n := 2*l.n+1
    let M := manuscriptChart.map
    let E := M ∘ embed l.n.toNat
    Topology.IsClosedEmbedding E ∧
    (∃ h : RelMove (M '' static l) (Set.range E) (M '' diagram b l (finalStage b)),
      PolyhedralMap h.H ∧ PolyhedralMap h.H.symm) ∧
    (l.h,l.g) = (if b = .plus then (3,2) else (2,3)) ∧
    (∀ i, poly (outerParts l i) = line (outerSpine l i)) ∧
    (∀ e ∈ outerParts l true, e ∈ one b l (finalStage b).one) ∧
    (∀ e ∈ outerParts l false, e ∈ two b l (finalStage b).two) ∧
    (⟨⟨l.Y,0,0⟩,⟨l.p,0,0⟩⟩ : ReturnGrid.Edge) ∈ two b l (finalStage b).two ∧
    (Arms.Level (diagram b l (finalStage b)) (Arms.firstTop b l) l.h ∧
      Arms.Level (diagram b l (finalStage b)) (Arms.firstBottom l) l.h ∧
      Arms.Level (diagram b l (finalStage b)) (Arms.secondTop l) l.g ∧
      Arms.Level (diagram b l (finalStage b)) (Arms.secondBottom l) 0) ∧
    (l.X=n+1 ∧ l.Y=n+2) ∧
    M (point (outerSpine l true).a) = ((l.X:ℝ),((n:ℝ)-1:ℝ),(l.h:ℝ)) ∧
    M (point (outerSpine l true).b) = ((l.X:ℝ),(3/4:ℝ),(l.h:ℝ)) ∧
    M (point (outerSpine l false).a) = ((l.Y:ℝ),((n:ℝ)-7/4:ℝ),(l.g:ℝ)) ∧
    M (point (outerSpine l false).b) = ((l.Y:ℝ),(0:ℝ),(l.g:ℝ)) := by
  obtain ⟨u,v⟩ := manuscriptLemma31 hk b
  obtain ⟨a,c,d⟩ := finalEdges k b
  exact ⟨u,v,by cases b <;> rfl,finalSpines hk b,a,c,d,Arms.levels b _,rowEndpoints b⟩

/-- Each letter of the two-strand closure has the same sign. The additional
sphere statement is in quarter rows. Both maps of space-time are PL. -/
theorem lemma32 {k : ℕ} (hk : 1 ≤ k) (b : ReturnGrid.Branch) :
    let l := layout (k:ℤ) b
    let M := manuscriptChart.map
    let D := diagram b l (finalStage b)
    let B := Warp.closed (List.replicate (2*k+1) (Warp.over b))
    Warp.Iso (M '' D) (M '' B) ∧
    ∃ L, 0 < L ∧ ∀ R ≥ L, Warp.CompactSphere.SphereIso R D B := by
  obtain ⟨L,a,g⟩ := Warp.CompactSphere.lemma32 hk b
  exact ⟨(Warp.manuscript32 hk b).1,L,a,fun R h => (g R h).1⟩
end Grid

open MedJM.Columns in
/-- A Table 1 row includes the witness edge and interval data. -/
theorem lemma41 (k u v : ℕ) :
    (3 ≤ k → (CandidateAt (4*k+1) (plusEdge k) u v ↔
      ∃ t ℓ d a b, BlockPlus k u v t ℓ d a b)) ∧
    (5 ≤ k → (CandidateAt (4*k-1) (minusEdge k) u v ↔
      ∃ t ℓ d a b, BlockMinus k u v t ℓ d a b)) :=
  ⟨plus_candidates_iff, minus_candidates_iff⟩

theorem lemma42 {z : ℕ} (v : IsPetalWord p) (a : 1 < p.length)
    (u : IsPetalWord q) (g : Rigid q) (b : 5 ≤ q.length) (l : z < q.length) :
    let w := Block.inflate z p q
    w.length = p.length+q.length-1 ∧
    (Least p → IsPetalWord w ∧ ∀ r, ∀ t : Path w r, r.length < w.length → 1 ≤ t.inserts) ∧
    (Rigid p → IsPetalWord w ∧ Rigid w) :=
  Trail.lemma42 v a u g b l

end Knots

open PetalProbability PetalProbability.Events PetalProbability.Chance Asymptotics Filter in
/-- The sample size is N(m) = 2m+5. The event definitions quantify over
actual moves, bounded paths, and the full cyclic chord systems. -/
theorem theorem51 :
    ((fun m => prob (m:=m) (fun q => noRemoval q ∧ exchange q) -
      Real.exp (-2)*(1/N m+3/(2*(N m)^2))) =O[atTop] (fun m => (N m)⁻¹^3)) ∧
    ((fun m => prob (m:=m) (fun q => noRemoval q ∧ ¬exchange q) -
      Real.exp (-2)*(1-5/N m-3/(2*(N m)^2))) =O[atTop] (fun m => (N m)⁻¹^3)) ∧
    ((fun m => prob (m:=m) noDescent - Real.exp (-2)*(1-4/N m-6/(N m)^2))
      =O[atTop] (fun m => (N m)⁻¹^3)) ∧
    ((fun m => prob (m:=m) noIsolated - Real.exp (-3))
      =O[atTop] (fun m => (N m)⁻¹)) ∧
    ∀ m, 2 ≤ m →
      prob (m:=m) (fun q => noRemoval q ∧ exchange q) ≤
        3/8*(N m*(N m+2)/((N m-2)*(N m-4)*(N m-6))) ∧
      |prob (m:=m) noRemoval - Real.exp (-2)| ≤ 9/(4*N m) ∧
      |prob (m:=m) (fun q => noRemoval q ∧ ¬exchange q) - Real.exp (-2)| ≤ 3/N m :=
  PetalProbability.Events.path51

end
end HardPetal.Article
