import RealCrossings
import VisitOrder
import GlobalTrack
import PairProbability
import Mathlib.Logic.Equiv.Fintype
import Mathlib.SetTheory.Cardinal.Finite
import HardPetal.Moves
import Mathlib.Data.List.Permutation
import ProbabilityBound
import FourBounded

/-! GeometryCount -/
namespace PetalProjection
open ReturnGrid Set
noncomputable section
private theorem planarInj : Function.Injective planar := by
  intro a b h
  have x := congrArg Prod.fst h; have y := congrArg Prod.snd h
  dsimp [planar] at x y
  exact Prod.ext (by exact_mod_cast x) (by exact_mod_cast y)
def pointEquiv (k : Nat) (hk : 1≤k) (b : Branch) :
    Fin (2*k+1) ≃ {x : Plane // doublePoint (regularized b (layout k b) 1) x} := by
  let f (r : Fin (2*k+1)) := planar (labelPoint b k r.val)
  have hD (r : Fin (2*k+1)) : doublePoint (regularized b (layout k b) 1) (f r) :=
    (doubleIff (by exact_mod_cast hk) b _).mpr ⟨_,(labelSpec (k:=(k:ℤ)) (r:=(r.val:ℤ)) (by omega) (by omega) (by omega) b).1,rfl⟩
  refine Equiv.ofBijective (fun r=>⟨f r,hD r⟩) ⟨?_,?_⟩
  · intro r s e
    have E:=planarInj (congrArg Subtype.val e : f r=f s)
    have G:=pointInjective (k:=(k:ℤ)) (by omega) b (x₁:=(r.val:ℤ)) (x₂:=(s.val:ℤ)) (by constructor <;> omega) (by constructor <;> omega) E
    exact Fin.ext (by exact_mod_cast G)
  · rintro ⟨x,hx⟩
    obtain ⟨p,hp,hx⟩:=(doubleIff (k:=(k:ℤ)) (by omega) b x).mp hx
    let j:Crossing b k:=⟨p,hp⟩
    let r:Fin (2*k+1):=(indexEquiv k hk b).symm j
    have e:=congrArg Subtype.val ((indexEquiv k hk b).apply_symm_apply j)
    change labelPair b k (r.val:ℤ)=p at e
    refine ⟨r,Subtype.ext ?_⟩
    change planar (labelPoint b k (r.val:ℤ))=x
    unfold labelPoint; rw [e,hx]
theorem geometricCount (k : Nat) (hk : 1≤k) (b : Branch) :
    Nat.card {x : Plane // doublePoint (regularized b (layout k b) 1) x} = 2*k+1 := by
  rw [Nat.card_congr (pointEquiv k hk b).symm,Nat.card_fin]
theorem twoHeights {k : ℤ} (hk : 1≤k) (b : Branch) {i j : Tag} (g : actual k b (i,j)) {q : Space}
    (hq : q∈regularized b (layout k b) 1)
    (hx : proj q=planar (crossesAt (edge b (layout k b) i) (edge b (layout k b) j))) :
    q.2.2=((edge b (layout k b) i).a.z:ℝ) ∨ q.2.2=((edge b (layout k b) j).a.z:ℝ) := by
  let l:=layout k b; let v:=edge b l i; let h:=edge b l j
  obtain ⟨hi,hj,c⟩:=g
  have out : outside b l (proj q) := by
    intro u hu s; rw [hx] at s
    exact crossingOutside hk b hu hi hj c (inner_sub _ s)
  obtain ⟨u,hu,om,zu⟩:=visibleOutside hk b ((awayFromBoxes b l (by norm_num [mem_Icc]) out).mp hq) out
  rw [hx] at om
  rcases om with ⟨gx,px,gi⟩|⟨gy,py,gi⟩
  · have xeq : v.a.x=(edge b l u).a.x := by
      change (v.a.x:ℝ)=((edge b l u).a.x:ℝ) at px; exact_mod_cast px
    have p : parallelOverlap v (edge b l u) := Or.inl ⟨c.1,gx,xeq,by
      have A : str v.a.y v.b.y (h.a.y:ℝ) := by
        have G : strictBt v.a.y v.b.y h.a.y:=c.2.2.2
        simp only [str,Int.cast_lt]; unfold strictBt at G; omega
      change str (edge b l u).a.y (edge b l u).b.y (h.a.y:ℝ) at gi
      exact ⟨by exact_mod_cast A.1.trans gi.2,by exact_mod_cast gi.1.trans A.2⟩⟩
    have E:=parallelFacts hk b i u hi hu p; subst u; exact Or.inl zu
  · have yeq : h.a.y=(edge b l u).a.y := by
      change (h.a.y:ℝ)=((edge b l u).a.y:ℝ) at py; exact_mod_cast py
    have p : parallelOverlap h (edge b l u) := Or.inr ⟨c.2.1,gy,yeq,by
      have A : str h.a.x h.b.x (v.a.x:ℝ) := by
        have G : strictBt h.a.x h.b.x v.a.x:=c.2.2.1
        simp only [str,Int.cast_lt]; unfold strictBt at G; omega
      change str (edge b l u).a.x (edge b l u).b.x (v.a.x:ℝ) at gi
      exact ⟨by exact_mod_cast A.1.trans gi.2,by exact_mod_cast gi.1.trans A.2⟩⟩
    have E:=parallelFacts hk b j u hj hu p; subst u; exact Or.inr zu
end
end PetalProjection

/-! PaperProjection -/
namespace PetalProjection
open ReturnGrid Set
noncomputable section
def rowCoords : Plane ≃ Plane where
  toFun p := (p.1,p.2/4)
  invFun p := (p.1,4*p.2)
  left_inv p := by rcases p with ⟨x,y⟩; simp; ring
  right_inv p := by rcases p with ⟨x,y⟩; simp
theorem projPaper (q : Space) : proj (manuscriptChart.map q)=rowCoords (proj q) := by
  rcases q with ⟨x,y,z⟩; rw [manuscriptChart_apply]; rfl
theorem imageDouble (S : Set Space) (x : Plane) :
    doublePoint (manuscriptChart.map '' S) (rowCoords x) ↔ doublePoint S x := by
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,_,⟨r,hr,rfl⟩,a,b,n⟩
    rw [projPaper] at a b
    exact ⟨q,hq,r,hr,rowCoords.injective a,rowCoords.injective b,fun eq=>n (congrArg _ eq)⟩
  · rintro ⟨q,hq,r,hr,a,b,n⟩
    exact ⟨_,⟨q,hq,rfl⟩,_,⟨r,hr,rfl⟩,(projPaper q).trans (congrArg _ a),(projPaper r).trans (congrArg _ b),
        fun eq=>n (manuscriptChart.map.injective eq)⟩
def paperEquiv (S : Set Space) : {x : Plane // doublePoint S x} ≃
    {x : Plane // doublePoint (manuscriptChart.map '' S) x} where
  toFun x:=⟨rowCoords x.val,(imageDouble S x.val).mpr x.property⟩
  invFun x:=⟨rowCoords.symm x.val,(imageDouble S _).mp (by simpa using x.property)⟩
  left_inv x:=Subtype.ext (rowCoords.symm_apply_apply x.val)
  right_inv x:=Subtype.ext (rowCoords.apply_symm_apply x.val)
theorem manuscriptCrossings (k : Nat) (hk : 1≤k) (b : Branch) :
    Nat.card {x : Plane // doublePoint (manuscriptChart.map '' regularized b (layout k b) 1) x}=2*k+1 := by
  rw [Nat.card_congr (paperEquiv _).symm,geometricCount k hk b]
theorem paperDet (v w : Plane) :
    (rowCoords v).1*(rowCoords w).2-(rowCoords v).2*(rowCoords w).1=(v.1*w.2-v.2*w.1)/4 := by
  change v.1*(w.2/4)-(v.2/4)*w.1=_; ring
end
end PetalProjection

/-! BraidReading -/
namespace PetalProjection
open ReturnGrid
/-- A left-to-right braid tile has one descending and one ascending tangent. -/
def laneTangent (descending : Bool) : XY := (1,if descending then -1 else 1)
def det (a b : XY) := a.1*b.2-a.2*b.1
def tileOver : Branch → Bool → Bool
  | .plus,down => down
  | .minus,down => !down
def laneAfter : Nat → Bool → Bool
  | 0,l => l
  | r+1,l => !(laneAfter r l)
theorem laneParity (r : Nat) (l : Bool) :
    laneAfter r l=(if r%2=0 then l else !l) := by
  induction r with
  | zero => simp [laneAfter]
  | succ r ih =>
    simp only [laneAfter,ih]
    by_cases h : r%2=0
    · have h':(r+1)%2≠0:=by omega
      simp [h,h']
    · have h':(r+1)%2=0:=by omega
      simp [h,h']
theorem tileSign (b : Branch) :
    let d:=tileOver b true
    det (laneTangent d) (laneTangent (!d))=2*signFor b := by cases b <;> decide
theorem oppositeLaneAtClosure (k : Nat) (l : Bool) : laneAfter (2*k+1) l = !l := by
  rw [laneParity]; simp
theorem sameReading (k : Nat) (hk : 1≤k) (b : Branch) (r : Fin (2*k+1)) :
    let pair := labelPair b k r.val
    firstOver pair.1 pair.2 b (layout k b)=tileOver b (laneAfter r.val true) ∧
    crossSign (edge b (layout k b) pair.1) (edge b (layout k b) pair.2)=signFor b := by
  dsimp only
  have role:=crossingRole (k:=(k:ℤ)) (r:=(r.val:ℤ)) (by omega) (by omega) (by omega) b
  have hc:=(labelSpec (k:=(k:ℤ)) (r:=(r.val:ℤ)) (by omega) (by omega) (by omega) b).1
  refine ⟨?_,((pairFacts (k:=(k:ℤ)) (by omega) b _ _ hc.1 hc.2.1).2.2.2 hc.2.2).2⟩
  dsimp only at role
  rw [laneParity]
  have natMod : (r.val:ℤ)%2 = ((r.val%2:ℕ):ℤ) := by simp
  rw [natMod] at role
  cases b <;> simp only [ite_true,ite_false,reduceCtorEq] at role <;> by_cases h : r.val%2=0 <;> simp [tileOver,h] <;>
    first | (apply role.mpr; omega) | (apply Bool.eq_false_iff.mpr; intro H; have:=role.mp H; omega)
end PetalProjection

/-! KnotIsotopy -/
namespace PetalProjection
open ReturnGrid Set
noncomputable section
private def tagList (l : Layout) : List Tag :=
  (List.range l.n.toNat).flatMap (fun s=>[Tag.av s,Tag.ah s,Tag.bv s,Tag.bh s]) ++
  [Tag.topOld,Tag.topArm,Tag.outerOne,Tag.toeOne,Tag.lowerArm,Tag.neckOne,Tag.neckTwo,Tag.upperArm,Tag.toeTwo,Tag.outerTwo,Tag.floorRight,Tag.floorLeft]
private theorem validFinite (b : Branch) (l : Layout) : {i : Tag|valid b l i}.Finite := by
  apply (tagList l).finite_toSet.subset
  intro i h
  change valid b l i at h
  change i∈tagList l
  cases i <;> simp [tagList]
  all_goals
    rename_i j
    simp [valid] at h
    refine ⟨j.toNat,by omega,?_⟩
    simp [Int.toNat_of_nonneg h.1]
private theorem compactK {k : ℤ} (hk : 1≤k) (b : Branch) :
    IsCompact (diagram b (layout k b) (finalStage b)) := by
  obtain ⟨he,⟨g⟩⟩ := lemma31 hk b
  unfold finalStage
  rw [←g.finish]
  exact (isCompact_range he.continuous).image (continuous_snd.comp (g.H.continuous.comp (continuous_const.prodMk continuous_id)))
private theorem fixedCompact {k : ℤ} (hk : 1≤k) (b : Branch) : IsCompact (fixedPart b (layout k b)) := by
  apply (compactK hk b).inter_right
  apply isClosed_iInter; intro i; apply isClosed_iInter; intro _
  apply IsOpen.isClosed_compl
  change IsOpen {q : Space | |q.1-_|<delta ∧ |q.2.1-_|<delta}
  exact (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
    (isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).abs continuous_const)
private theorem contPatch (b : Branch) (l : Layout) (i : Tag) : Continuous (fun x : ℝ×ℝ=>patch b l i x.1 x.2) :=
  localContinuous ..
private def graphSet (b : Branch) (l : Layout) : Set ((ℝ×Space)×Space) :=
  {x | x.1.1∈Icc 0 1 ∧ track b l x.1.1 x.1.2 x.2}
private theorem graphCompact {k : ℤ} (hk : 1≤k) (b : Branch) : IsCompact (graphSet b (layout k b)) := by
  let l:=layout k b
  let fixed := fun u : ℝ×Space => (u,u.2)
  let curve := fun (i : Tag) (u : ℝ×ℝ) => ((u.1,patch b l i 0 u.2),patch b l i u.1 u.2)
  have cf (i : Tag) : Continuous (curve i) :=
    (continuous_fst.prodMk ((contPatch b l i).comp (continuous_const.prodMk continuous_snd))).prodMk (contPatch b l i)
  have id : graphSet b l = (fixed '' (Icc 0 1 ×ˢ fixedPart b l)) ∪
      ⋃i∈{i | valid b l i},curve i '' (Icc 0 1 ×ˢ Icc 0 1) := by
    ext z
    constructor
    · rcases z with ⟨⟨t,q⟩,r⟩
      change t∈Icc 0 1 ∧ track b l t q r → _
      rintro ⟨ht,⟨g,h⟩|⟨i,hi,s,hs,h,h'⟩⟩
      · subst r; exact Or.inl ⟨(t,q),⟨ht,g⟩,rfl⟩
      · subst q; subst r; exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,(t,s),⟨ht,hs⟩,rfl⟩)
    · rintro (⟨⟨t,q⟩,⟨ht,g⟩,rfl⟩|x)
      · exact ⟨ht,Or.inl ⟨g,rfl⟩⟩
      · obtain ⟨i,hi,⟨t,s⟩,⟨ht,hs⟩,e⟩:=mem_iUnion₂.mp x
        cases e; exact ⟨ht,Or.inr ⟨i,hi,s,hs,rfl,rfl⟩⟩
  rw [show graphSet b (layout k b)=_ from id]
  apply IsCompact.union
  · exact (isCompact_Icc.prod (fixedCompact hk b)).image (continuous_id.prodMk continuous_snd)
  · exact (validFinite b l).isCompact_biUnion (fun i _=>(isCompact_Icc.prod isCompact_Icc).image (cf i))
private theorem trackSource {k : ℤ} (hk : 1≤k) (b : Branch) {t : ℝ} {q r : Space}
    (g : track b (layout k b) t q r) : q∈diagram b (layout k b) (finalStage b) := by
  rcases g with ⟨g,_⟩|⟨i,hi,s,hs,rfl,_⟩
  · exact g.1
  · have f:=terminalPatch hk b i hi
    have h : patch b _ i 0 s∈patch b (layout k b) i 0 '' Icc 0 1 := ⟨s,hs,rfl⟩
    rw [f] at h; exact h.1
theorem jointIsotopy {k : ℤ} (hk : 1≤k) (b : Branch) :
    let l := layout k b; let K:=diagram b l (finalStage b)
    ∃H : J × K → Space, Continuous H ∧ (∀s : J,Topology.IsClosedEmbedding (fun q : K=>H (s,q))) ∧
      (∀q : K,H (0,q)=q) ∧ (∀s q,track b l s.val q.val (H (s,q))) := by
  dsimp only
  let l:=layout k b; let K:=diagram b l (finalStage b); let G := graphSet b l
  let : CompactSpace G := isCompact_iff_compactSpace.mp (graphCompact hk b)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (compactK hk b)
  let F (u : G) : J × K := (⟨u.val.1.1,u.property.1⟩,⟨u.val.1.2,trackSource hk b u.property.2⟩)
  have bij : Function.Bijective F := by
    constructor
    · intro u v h
      have t := congrArg (fun x : J×K=>x.1.val) h
      have p := congrArg (fun x : J×K=>x.2.val) h
      obtain ⟨⟨⟨a,q⟩,r⟩,hu⟩:=u
      obtain ⟨⟨⟨a',q'⟩,r'⟩,hv⟩:=v
      change a=a' at t; change q=q' at p; subst a'; subst q'
      exact Subtype.ext (Prod.ext rfl (trackFunctional hk b hu.2 hv.2))
    · rintro ⟨⟨t,ht⟩,⟨q,hq⟩⟩
      obtain ⟨r,g⟩:=trackTotal hk b hq t
      exact ⟨⟨((t,q),r),ht,g⟩,rfl⟩
  let E := Equiv.ofBijective F bij
  have contF : Continuous F :=
    (((continuous_fst.comp continuous_fst).comp continuous_subtype_val).subtype_mk _).prodMk
      (((continuous_snd.comp continuous_fst).comp continuous_subtype_val).subtype_mk _)
  let homeo := Continuous.homeoOfEquivCompactToT2 (f:=E) contF
  let H (x : J×K) : Space := (homeo.symm x).val.2
  have cont : Continuous H := (continuous_snd.comp continuous_subtype_val).comp homeo.symm.continuous
  have tr (x : J×K) : track b l x.1.val x.2.val (H x) := by
    have g := (homeo.symm x).property.2
    have he : F (homeo.symm x)=x := homeo.apply_symm_apply x
    have t:=congrArg (fun q : J×K=>q.1.val) he
    have q:=congrArg (fun q : J×K=>q.2.val) he
    change (homeo.symm x).val.1.1=x.1.val at t
    change (homeo.symm x).val.1.2=x.2.val at q
    change track b l _ _ (H x) at g; rwa [t,q] at g
  refine ⟨H,cont,?_,?_,fun t q=>tr (t,q)⟩
  · intro t
    apply (cont.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
    intro q r eq; apply Subtype.ext
    change H (t,q)=H (t,r) at eq
    exact trackInjective hk b t.property (tr (t,q)) (eq.symm ▸ tr (t,r))
  · intro q
    rcases tr (0,q) with ⟨_,h⟩|⟨i,hi,s,hs,h,g⟩
    · exact h
    · exact g.symm.trans h
end
end PetalProjection

/-! ProjectionIsotopy -/
namespace PetalProjection
open ReturnGrid Set
noncomputable section
theorem trackRange {k : ℤ} (hk : 1≤k) (b : Branch) {t : ℝ} (_ht : t∈Icc (0:ℝ) 1) (r : Space) :
    (∃q,track b (layout k b) t q r) ↔ r∈regularized b (layout k b) t := by
  let l:=layout k b
  constructor
  · rintro ⟨q,⟨g,e⟩|⟨i,hi,s,hs,rfl,rfl⟩⟩
    · subst r
      by_cases H : outside b l (proj q)
      · exact Or.inl ⟨g.1,H⟩
      · unfold outside at H; push Not at H; obtain ⟨i,hi,ii⟩:=H
        have G := terminalPatch hk b i hi
        have member : q∈patch b l i 0 '' Icc 0 1 := by rw [G]; exact ⟨g.1,ii⟩
        obtain ⟨s,hs,rfl⟩:=member
        have F := trackFunctional hk b (t:=t) (Or.inl ⟨g,rfl⟩) (Or.inr ⟨i,hi,s,hs,rfl,rfl⟩)
        exact Or.inr ⟨i,hi,s,hs,F.symm⟩
    · exact Or.inr ⟨i,hi,s,hs,rfl⟩
  · rintro (⟨g,out⟩|⟨i,hi,s,hs,rfl⟩)
    · refine ⟨r,Or.inl ⟨⟨g,?_⟩,rfl⟩⟩
      simp only [mem_iInter,mem_compl_iff,mem_preimage]
      exact fun i hi v=>out i hi ⟨v.1.le,v.2.le⟩
    · exact ⟨_,Or.inr ⟨i,hi,s,hs,rfl,rfl⟩⟩
theorem regularizesTerminalKnot {k : ℤ} (hk : 1≤k) (b : Branch) :
    let l:=layout k b; let K:=diagram b l (finalStage b)
    ∃H : J × K → Space, Continuous H ∧ (∀s : J,Topology.IsClosedEmbedding (fun q : K=>H (s,q))) ∧
      (∀q : K,H (0,q)=q) ∧
      (∀t : J,Set.range (fun q : K=>H (t,q))=regularized b l t.val) ∧
      (∀t : J,∀q : K,q.val∈fixedPart b l → H (t,q)=q.val) := by
  let l:=layout k b; let K:=diagram b l (finalStage b)
  obtain ⟨H,hc,he,h₀,htrack⟩:=jointIsotopy hk b
  refine ⟨H,hc,he,h₀,?_,?_⟩
  · intro t; ext r
    constructor
    · rintro ⟨q,rfl⟩; exact (trackRange hk b t.property _).mp ⟨_,htrack t q⟩
    · intro g
      obtain ⟨q,tr⟩:=(trackRange hk b t.property _).mpr g
      have src : q∈K := by
        rcases tr with ⟨g,_⟩|⟨i,hi,s,hs,rfl,_⟩
        · exact g.1
        · have h : patch b l i 0 s∈patch b l i 0 '' Icc 0 1:=⟨s,hs,rfl⟩
          rw [terminalPatch hk b i hi] at h; exact h.1
      refine ⟨⟨q,src⟩,trackFunctional hk b (htrack t ⟨q,src⟩) tr⟩
  · intro t q g; exact trackFunctional hk b (htrack t q) (Or.inl ⟨g,rfl⟩)
end
end PetalProjection

/-! UniformFibers -/
namespace PetalProbability
open Finset Set
noncomputable section
def placements {α β : Type*} (J : Finset α) (s : Finset β) :=
  {g : α ≃ β // ∀x,x∈J ↔ g x∈s}
def transportPositions {α β : Type*} [Fintype β] [DecidableEq β]
    (J : Finset α) (s t : Finset β) (h : s.card=t.card) : placements J s ≃ placements J t := by
  classical
  let E : s ≃ t := Fintype.equivOfCardEq (by simpa using h)
  let p : β ≃ β := E.extendSubtype
  have preserves (x : β) : p x∈t ↔ x∈s := by
    by_cases hx : x∈s
    · exact iff_of_true (E.extendSubtype_mem x hx) hx
    · have H := E.extendSubtype_apply_of_not_mem x hx
      have hh : p x∉t := by rw [show p x=_ from H]; exact (E.toCompl ⟨x,hx⟩).property
      exact iff_of_false hh hx
  refine ⟨(fun g=>⟨g.val.trans p,fun x=>(g.property x).trans (preserves (g.val x)).symm⟩),
    (fun g=>⟨g.val.trans p.symm,fun x=>?_⟩),?_,?_⟩
  · have H:=preserves (p.symm (g.val x)); rw [p.apply_symm_apply] at H; exact (g.property x).trans H
  · intro g; apply Subtype.ext; ext x; simp
  · intro g; apply Subtype.ext; ext x; simp
theorem equiprobablePositions {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (J : Finset α) (s t : Finset β) (h : s.card=t.card) :
    Nat.card (placements J s)=Nat.card (placements J t) :=
  Nat.card_congr (transportPositions J s t h)
end
end PetalProbability

/-! SmallCounts -/
namespace PetalSmall
open HardPetal
def words (n : Nat) := ((List.range n).map (·+1)).permutations.map (0::·)
theorem enumerates (p : Word) (n : Nat) : p∈words n ↔ ∃q,p=0::q ∧ q.Perm ((List.range n).map (·+1)) := by
  simp only [words,List.mem_map,List.mem_permutations]; constructor
  · rintro ⟨q,h,e⟩; exact ⟨q,e.symm,h⟩
  · rintro ⟨q,e,h⟩; exact ⟨q,h,e.symm⟩
def gapFree (p : Word) : Bool :=
  (adjPairs p).all fun (a,b) => !((a+1)%p.length==b || (b+1)%p.length==a)
def noExchange (p : Word) : Bool :=
  (List.range p.length).all fun h=>
    let w:=p.map (fun z=>(z+h)%p.length)
    (List.range p.length).all fun j=> !hasXMoveAtZeroB (rotPos j w) && !hasXMoveAtZeroB (rotPos j (symWord w))
def tally (n : Nat) :=
  let all:=words n; let clear:=all.filter gapFree
  (all.length,clear.length,(clear.filter noExchange).length)
set_option maxRecDepth 100000
-- The structural enumeration reduces in the kernel. The library proof that
-- it is a permutation of the original list preserves both filters.
private def structuralTally (n : Nat) :=
  let all := ((List.range n).map (·+1)).permutations'.map (0::·)
  let clear := all.filter gapFree
  (all.length, clear.length, (clear.filter noExchange).length)

private theorem structural_eq (n : Nat) : tally n = structuralTally n := by
  have h := (List.permutations_perm_permutations' ((List.range n).map (·+1))).map (0::·)
  exact Prod.ext h.length_eq (Prod.ext (h.filter gapFree).length_eq
    ((h.filter gapFree).filter noExchange).length_eq)

theorem counts5 : tally 4=(24,2,2) := by
  rw [structural_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem counts7 : tally 6=(720,46,46) := by
  rw [structural_eq]; decide +kernel

theorem counts9 : tally 8=(40320,3106,2530) := by native_decide

theorem counts7and9 : (tally 6).1=720 ∧ (tally 6).2.2=46 ∧ tally 8=(40320,3106,2530) := by
  rw [counts7,counts9]; exact ⟨rfl,rfl,rfl⟩
end PetalSmall

/-! SmallSemantics -/
namespace PetalSmall
open HardPetal
theorem wordsDistinct (n : Nat) : (words n).Nodup := by
  apply List.Nodup.map (fun _ _ h=>List.cons.inj h |>.2)
  apply List.nodup_permutations
  exact (List.nodup_range).map (fun _ _ h=>Nat.add_right_cancel h)
private theorem boolNoX {p : Word} (h : ∀ q, ¬XMoveAtZero p q) : hasXMoveAtZeroB p=false := by
  cases hb : hasXMoveAtZeroB p with
  | false => rfl
  | true =>
    exfalso
    unfold hasXMoveAtZeroB at hb
    split at hb
    · contradiction
    · rename_i hc
      have bounds : p.length%2=1 ∧ 5≤p.length := by
        simp at hc
        omega
      obtain ⟨e,he,hh⟩ := List.any_eq_true.mp hb
      dsimp only at hh
      split at hh
      · contradiction
      · let m := min e.1 e.2
        let w := max e.1 e.2-1
        change isValidXMW _ _ m w = true at hh
        simp only [isValidXMW,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true] at hh
        exact h (p.map (swapMW m w)) ⟨bounds.1,bounds.2,m,w,hh.1.1.1.1,hh.1.1.1.2,hh.1.1.2,hh.1.2,hh.2,rfl⟩

theorem excludes (p : Word) : hasXMoveAtZeroB p=false ↔ ∀q,¬XMoveAtZero p q := by
  exact ⟨fun h q g=>not_XMoveAtZero_of_false h ⟨q,g⟩,boolNoX⟩
theorem noExchange_iff (p : Word) : noExchange p=true ↔
    ∀h<p.length,∀j<p.length,
      let w:=p.map (fun z=>(z+h)%p.length)
      (∀q,¬XMoveAtZero (rotPos j w) q) ∧ (∀q,¬XMoveAtZero (rotPos j (symWord w)) q) := by
  simp only [noExchange,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.not_eq_true',excludes]
end PetalSmall

/-! GluedTangents -/
namespace PetalProjection
open Set
noncomputable section
private theorem glueAt {f g : ℝ → Plane} {a : ℝ} {v : Plane} (e : f a=g a)
    (hf : HasDerivAt f v a) (hg : HasDerivAt g v a) :
    HasDerivAt (fun t=>if t≤a then f t else g t) v a := by
  apply hasDerivWithinAt_univ.mp
  rw [← Iic_union_Ici (a:=a)]
  apply HasDerivWithinAt.union
  · exact hf.hasDerivWithinAt.congr_of_mem (fun t ht=>by simp [show t≤a from ht]) (Set.mem_Iic.mpr le_rfl)
  · apply hg.hasDerivWithinAt.congr_of_mem _ (Set.mem_Ici.mpr le_rfl)
    intro t ht
    by_cases h : t≤a
    · obtain rfl:=le_antisymm h ht; simpa using e
    · simp [h]
private def straightAt (p v : Plane) (a t : ℝ) : Plane :=
  (p.1+(t-a)*v.1,p.2+(t-a)*v.2)
private theorem straightDerivative (p v : Plane) (a : ℝ) :
    HasDerivAt (straightAt p v a) v a := by
  have h := (hasDerivAt_id a).sub_const a
  have h₁ := (h.mul_const v.1).const_add p.1
  have h₂ := (h.mul_const v.2).const_add p.2
  have d₁ : HasDerivAt (fun t=>p.1+(t-a)*v.1) v.1 a := by simpa using h₁
  have d₂ : HasDerivAt (fun t=>p.2+(t-a)*v.2) v.2 a := by simpa using h₂
  exact d₁.prodMk d₂
theorem regularPorts (p : XY) {a b : Dir} (h : b≠opposite a) :
    let B:=rounding p a b; let v:=velocity a b
    HasDerivAt (fun t=>if t≤0 then straightAt (B 0) (v 0) 0 t else B t) (v 0) 0 ∧
    HasDerivAt (fun t=>if t≤1 then B t else straightAt (B 1) (v 1) 1 t) (v 1) 1 ∧
    v 0≠0 ∧ v 1≠0 := by
  dsimp only
  exact ⟨glueAt (by simp [straightAt]) (straightDerivative ..) (round_velocity ..),
    glueAt (by simp [straightAt]) (round_velocity ..) (straightDerivative ..),
    speed_nonzero h 0,speed_nonzero h 1⟩
end
end PetalProjection

/-! PointSigns -/
namespace PetalProjection
open ReturnGrid Set
noncomputable section
/-- The ordered determinant uses the height comparison on the two spatial edges. -/
def signAtPoint (k : ℕ) (hk : 1≤k) (b : Branch)
    (x : {x : Plane // doublePoint (manuscriptChart.map '' regularized b (layout k b) 1) x}) : ℤ :=
  let g := (imageDouble _ (rowCoords.symm x.val)).mp (by simpa using x.property)
  let p := Classical.choose ((doubleIff (k:=(k:ℤ)) (by omega) b _).mp g)
  crossSign (edge b (layout k b) p.1) (edge b (layout k b) p.2)
theorem signAtPoint_eq (k : ℕ) (hk : 1≤k) (b : Branch)
    (x : {x : Plane // doublePoint (manuscriptChart.map '' regularized b (layout k b) 1) x}) :
    signAtPoint k hk b x=signFor b := by
  let g := (imageDouble _ (rowCoords.symm x.val)).mp (by simpa using x.property)
  let G := (doubleIff (k:=(k:ℤ)) (by omega) b _).mp g
  obtain ⟨v,h,c⟩ := (Classical.choose_spec G).1
  exact ((pairFacts (k:=(k:ℤ)) (by omega) b _ _ v h).2.2.2 c).2
theorem manuscriptSigned (k : ℕ) (hk : 1≤k) (b : Branch) :
    let P:={x : Plane // doublePoint (manuscriptChart.map '' regularized b (layout k b) 1) x}
    let E:Fin (2*k+1) ≃ P := (pointEquiv k hk b).trans (paperEquiv _)
    letI := Fintype.ofEquiv _ E
    (∑ x:P, signAtPoint k hk b x)=(2*(k:ℤ)+1)*signFor b := by
  dsimp only
  let E := (pointEquiv k hk b).trans (paperEquiv _)
  let := Fintype.ofEquiv _ E
  have hc := Fintype.card_congr E.symm
  simp only [Fintype.card_fin] at hc
  simp [signAtPoint_eq, hc]
end
end PetalProjection
#print axioms PetalProjection.terminalPatch
#print axioms PetalProjection.regularPorts
#print axioms PetalProjection.noBoxDouble
#print axioms PetalProjection.doubleIff
#print axioms PetalProjection.signedCount
#print axioms PetalProjection.visitOrder
#print axioms PetalProjection.pointEquiv
#print axioms PetalProjection.geometricCount
#print axioms PetalProjection.twoHeights
#print axioms PetalProjection.manuscriptCrossings
#print axioms PetalProjection.manuscriptSigned
#print axioms PetalProjection.regularizesTerminalKnot
#print axioms PetalProjection.sameReading
#print axioms PetalDescent.fourMoves
#print axioms PetalDescent.firstDescent
#print axioms PetalProbability.probability_whole
#print axioms PetalProbability.sumBound
#print axioms PetalProbability.finalFactor
#print axioms PetalProbability.equiprobablePositions
#print axioms PetalSmall.counts5
#print axioms PetalSmall.counts7
#print axioms PetalSmall.counts9
#print axioms PetalSmall.counts7and9
#print axioms PetalSmall.noExchange_iff
