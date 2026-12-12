import Proofs
import Mathlib.Topology.Instances.AddCircle.Defs

namespace ReturnGrid
open Set
noncomputable section
private def numEdges (n : ℕ) := 4*(2*n+1)
private def period (n : ℕ) : ℝ := numEdges n
private instance (n : ℕ) : Fact (0<period n) := ⟨by unfold period numEdges; positivity⟩
private def digit : Step → ℕ | .up=>0 | .acrossY=>1 | .down=>2 | .acrossX=>3
private def readDigit (s : ℕ) : Step := if s=0 then .up else if s=1 then .acrossY else if s=2 then .down else .acrossX
private def rank {n : ℕ} (i : EdgeIndex n) := 4*i.1.val+digit i.2
private theorem rankLt {n : ℕ} (i : EdgeIndex n) : rank i<numEdges n := by
  rcases i with ⟨⟨j,h⟩,s⟩; cases s <;> simp [rank,digit,numEdges] <;> omega
private theorem rankInj {n : ℕ} : Function.Injective (@rank n) := by
  rintro ⟨⟨i,hi⟩,s⟩ ⟨⟨j,hj⟩,t⟩ h
  cases s <;> cases t <;> simp_all [rank,digit] <;> omega
private def unrank (n r : ℕ) (h : r<numEdges n) : EdgeIndex n :=
  (⟨r/4,by unfold numEdges at h; omega⟩,readDigit (r%4))
private theorem rank_unrank (n r : ℕ) (h : r<numEdges n) : rank (unrank n r h)=r := by
  simp only [rank,unrank,readDigit]; split <;> (repeat' split) <;> simp [digit] <;> omega
private def advance {n : ℕ} : EdgeIndex n → EdgeIndex n
  | (j,.up) => (j,.acrossY)
  | (j,.acrossY) => (j,.down)
  | (j,.down) => (j,.acrossX)
  | (j,.acrossX) => (if h:j.val=2*n then ⟨0,by omega⟩ else ⟨j.val+1,by have:=j.isLt; omega⟩,.up)
private theorem matchesNext {n : ℕ} (i : EdgeIndex n) :
    following n (idx i).1 (idx i).2=idx (advance i) := by
  rcases i with ⟨⟨j,hj⟩,s⟩
  by_cases h:j=2*n
  · have he : (j:ℤ)=2*n:=by exact_mod_cast h
    cases s <;> simp [advance,idx,following,next,h,he]
  · have he : (j:ℤ)≠2*n:=by exact_mod_cast h
    cases s <;> simp [advance,idx,following,next,h,he]
private theorem rankAdvance {n : ℕ} (i : EdgeIndex n) :
    rank (advance i) = if rank i+1=numEdges n then 0 else rank i+1 := by
  split <;> rename_i endCase <;>
    rcases i with ⟨⟨j,hj⟩,s⟩ <;> cases s <;> by_cases h:j=2*n <;>
    simp [advance,rank,digit,numEdges,h] at endCase ⊢ <;> omega
private def timeOn {n : ℕ} (u : Param n) : ℝ := (rank u.1:ℝ)+u.2.val
private def timeClass {n : ℕ} (u : Param n) : AddCircle (period n) := (timeOn u:ℝ)
private theorem joinsTime {n : ℕ} (u v : Param n) (h : joinRel n u v) : timeClass u=timeClass v := by
  obtain ⟨h₁,h₂,h₃⟩:=h
  have hi : advance u.1=v.1 := idxInj ((matchesNext u.1).symm.trans h₁)
  unfold timeClass timeOn
  rw [←hi,h₂,h₃]
  change (((rank u.1:ℝ)+1:ℝ):AddCircle (period n)) = (((rank (advance u.1):ℝ)+0:ℝ):AddCircle (period n))
  rw [add_zero,rankAdvance]
  split
  · rename_i g
    have eq : (rank u.1:ℝ)+1=period n  := by unfold period; exact_mod_cast g
    rw [eq]; simpa using AddCircle.coe_period (period n)
  · push_cast; rfl
private def parameterTime (n : ℕ) : Polygon n → AddCircle (period n) := Quot.lift timeClass joinsTime
private theorem normalized {n : ℕ} (u : Param n) :
    ∃v : Param n,v.2.val<1 ∧ (Quot.mk (joinRel n) v)=Quot.mk _ u := by
  by_cases h : u.2.val=1
  · refine ⟨(advance u.1,0),by norm_num,Eq.symm (Quot.sound ?_)⟩
    exact ⟨matchesNext u.1,Subtype.ext h,rfl⟩
  · exact ⟨u,lt_of_le_of_ne u.2.property.2 h,rfl⟩
private theorem icoTime {n : ℕ} (u : Param n) (hu : u.2.val<1) : timeOn u∈Ico 0 (0+period n) := by
  have e : (rank u.1:ℝ)+1≤period n := by unfold period; exact_mod_cast (Nat.succ_le_of_lt (rankLt u.1))
  have h:=u.2.property.1
  change 0≤(rank u.1:ℝ)+u.2.val ∧ _+_<0+period n
  constructor <;> linarith [show (0:ℝ)≤rank u.1 by positivity]
private theorem timeInj (n : ℕ) : Function.Injective (parameterTime n) := by
  intro q r h
  induction q using Quot.inductionOn with | h u =>
  induction r using Quot.inductionOn with | h v =>
  obtain ⟨a,ha,ea⟩:=normalized u; obtain ⟨b,hb,eb⟩:=normalized v
  rw [←ea,←eb] at h ⊢
  have eq : timeOn a=timeOn b := (AddCircle.coe_eq_coe_iff_of_mem_Ico (icoTime a ha) (icoTime b hb)).mp h
  obtain ⟨i,t⟩:=a; obtain ⟨j,s⟩:=b
  change (rank i:ℝ)+t.val=(rank j:ℝ)+s.val at eq
  change t.val<1 at ha; change s.val<1 at hb
  have f : rank i=rank j := by
    rcases lt_trichotomy (rank i) (rank j) with g|g|g
    · have d : (rank i:ℝ)+1≤rank j := by exact_mod_cast g
      linarith [s.property.1]
    · exact g
    · have d : (rank j:ℝ)+1≤rank i := by exact_mod_cast g
      linarith [t.property.1]
  obtain rfl:=rankInj f
  have ts : t=s := Subtype.ext (by linarith : t.val=s.val)
  subst s; rfl
private theorem timeSurj (n : ℕ) : Function.Surjective (parameterTime n) := by
  intro z
  let y:=AddCircle.equivIco (period n) 0 z
  have hy₀:0≤y.val:=y.property.1
  have hy₁:y.val<(numEdges n:ℝ):=by simpa [period] using y.property.2
  let r:=⌊y.val⌋₊
  have hr:r<numEdges n:=(Nat.floor_lt hy₀).mpr hy₁
  let t:unitInterval:=⟨y.val-r,by
    constructor
    · exact sub_nonneg.mpr (Nat.floor_le hy₀)
    · linarith [Nat.lt_floor_add_one y.val]⟩
  refine ⟨Quot.mk _ (unrank n r hr,t),?_⟩
  change (((rank (unrank n r hr):ℝ)+(y.val-r):ℝ):AddCircle (period n))=z
  rw [rank_unrank,add_sub_cancel]
  exact AddCircle.coe_equivIco
/-- The original geometric parameter quotient is a single circle for every grid size. -/
def polygonCircle (n : ℕ) : Polygon n ≃ₜ AddCircle (1:ℝ) := by
  let e:=Equiv.ofBijective (parameterTime n) ⟨timeInj n,timeSurj n⟩
  have hc : Continuous (parameterTime n) := by
    apply continuous_quot_lift
    apply continuous_prod_of_discrete_left.mpr
    intro i
    apply (AddCircle.continuous_mk' (period n)).comp
    change Continuous (fun t : unitInterval=>(rank i:ℝ)+t.val)
    fun_prop
  exact (Continuous.homeoOfEquivCompactToT2 (f:=e) hc).trans
    (AddCircle.homeomorphAddCircle (period n) (1:ℝ) (Fact.out : 0<period n).ne' one_ne_zero)
end
end ReturnGrid
#print axioms ReturnGrid.polygonCircle

namespace PetalProjection
open ReturnGrid AmbientTriangle Set
noncomputable section
/-- A single parametrized circle, in the manuscript's coordinates, through the entire rounding. -/
theorem manuscriptCircleIsotopy {k : ℤ} (hk : 1≤k) (b : Branch) :
    let l:=layout k b
    ∃F : J × AddCircle (1:ℝ) → Space, Continuous F ∧
      (∀t : J,Topology.IsClosedEmbedding (fun z=>F (t,z))) ∧
      (∀t : J,range (fun z=>F (t,z))=manuscriptChart.map '' regularized b l t.val) ∧
      (∀t z,F (0,z)∈manuscriptChart.map '' fixedPart b l → F (t,z)=F (0,z)) := by
  let l:=layout k b; let K:=diagram b l (finalStage b); let n:=l.n.toNat
  obtain ⟨he,⟨g⟩⟩:=lemma31 hk b
  let T:=slice g.H g.level 1
  have finish : T '' range (embed n)=K := g.finish
  let E := (polygonCircle n).symm
  letI : CompactSpace (AddCircle (1:ℝ)) := (polygonCircle n).compactSpace
  let f (z : AddCircle (1:ℝ)) : K := ⟨T (embed n (E z)),finish.subset ⟨_,⟨_,rfl⟩,rfl⟩⟩
  have fc : Continuous f := (T.continuous.comp (he.continuous.comp E.continuous)).subtype_mk _
  have inj : Function.Injective f := by
    intro a b h; exact E.injective (he.injective (T.injective (congrArg Subtype.val h)))
  have surj : Function.Surjective f := by
    intro q
    obtain ⟨_,⟨x,rfl⟩,e⟩:=finish.symm.subset q.property
    refine ⟨E.symm x,Subtype.ext ?_⟩
    change T (embed n (E (E.symm x)))=q.val; rwa [E.apply_symm_apply]
  obtain ⟨H,hc,hi,hzero,hr,hfixed⟩:=regularizesTerminalKnot hk b
  let F (u : J×AddCircle (1:ℝ)):=manuscriptChart.map (H (u.1,f u.2))
  refine ⟨F,manuscriptChart.map.continuous.comp (hc.comp (continuous_fst.prodMk (fc.comp continuous_snd))),?_,?_,?_⟩
  · intro t
    exact manuscriptChart.map.isClosedEmbedding.comp ((hi t).comp (fc.isClosedEmbedding inj))
  · intro t
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,(hr t).subset ⟨f z,rfl⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨a,rfl⟩:=(hr t).symm.subset hq
      obtain ⟨z,e⟩:=surj a
      exact ⟨z,by simp [F,e]⟩
  · intro t z h
    obtain ⟨q,hq,eq⟩:=h
    have e : q=(f z).val := (manuscriptChart.map.injective eq).trans (hzero _)
    dsimp [F]; rw [hzero,hfixed t _ (e ▸ hq)]
end
end PetalProjection
#print axioms PetalProjection.manuscriptCircleIsotopy

namespace PetalProjection
open ReturnGrid Set
noncomputable section
/-- The projected spatial patch, transported to paper rows, has its indicated nonzero derivative. -/
theorem manuscriptJoinDerivative {k : ℤ} (hk : 1≤k) (b : Branch) (i : Tag)
    (hi : valid b (layout k b) i) (s : ℝ) :
    let l:=layout k b
    let d:=velocity (direction (edge b l (prev b l i))) (direction (edge b l i)) s
    HasDerivAt (fun u=>proj (manuscriptChart.map (patch b l i 1 u))) (rowCoords d) s ∧
      rowCoords d≠0 := by
  let l:=layout k b
  let e:=edge b l i; let f:=edge b l (prev b l i)
  let B:=rounding (xy e.a) (direction f) (direction e)
  let v:=velocity (direction f) (direction e) s
  have hB : HasDerivAt B v s:=round_velocity _ _ _ _
  have eq : (fun u=>proj (manuscriptChart.map (patch b l i 1 u)))=fun u=>((B u).1,(B u).2/4) := by
    funext u
    rw [projPaper]
    have h : proj (patch b l i 1 u)=B u := localFinal _ _ _ _ _ _
    rw [h]; rfl
  dsimp only
  constructor
  · rw [eq]
    have dx : HasDerivAt (fun u=>(B u).1) v.1 s := hB.fst
    have dy : HasDerivAt (fun u=>(B u).2) v.2 s := hB.snd
    have dz : HasDerivAt (fun u=>(B u).2/4) (v.2/4) s := by simpa only [div_eq_mul_inv] using dy.mul_const (4:ℝ)⁻¹
    exact dx.prodMk dz
  · intro zero
    exact speed_nonzero (noBacktrack hk b i hi) s (rowCoords.injective (by simpa [rowCoords] using zero))
end
end PetalProjection
#print axioms PetalProjection.manuscriptJoinDerivative
