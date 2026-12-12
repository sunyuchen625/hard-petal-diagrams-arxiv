import Regularized
namespace PetalProjection
open ReturnGrid Set
noncomputable section
def str (a b : ℤ) (x : ℝ) := ((min a b:ℤ):ℝ)<x ∧ x<((max a b:ℤ):ℝ)
def openShadow (e : Edge) (x : Plane) :=
  (e.a.x=e.b.x ∧ x.1=(e.a.x:ℝ) ∧ str e.a.y e.b.y x.2) ∨
  (e.a.y=e.b.y ∧ x.2=(e.a.y:ℝ) ∧ str e.a.x e.b.x x.1)
private theorem strictCast {a b c : ℤ} : str a b (c:ℝ) ↔ strictBt a b c := by
  simp only [str,Int.cast_lt,strictBt]; omega
private theorem parallelTest {a b c d : ℤ} {x : ℝ} (g : str a b x) (h : str c d x) : insideOverlap a b c d := by
  exact ⟨by exact_mod_cast (g.1.trans h.2),by exact_mod_cast (h.1.trans g.2)⟩
theorem meeting {e f : Edge} {x : Plane} (g : openShadow e x) (h : openShadow f x) :
    parallelOverlap e f ∨ (crosses e f ∧ x=planar (crossesAt e f)) ∨
                          (crosses f e ∧ x=planar (crossesAt f e)) := by
  rcases g with ⟨ga,gx,gu⟩|⟨ga,gy,gu⟩ <;> rcases h with ⟨ha,hx,hu⟩|⟨ha,hy,hu⟩
  · exact Or.inl (Or.inl ⟨ga,ha,by exact_mod_cast gx.symm.trans hx,parallelTest gu hu⟩)
  · rw [gx] at hu; rw [hy] at gu
    exact Or.inr (Or.inl ⟨⟨ga,ha,strictCast.mp hu,strictCast.mp gu⟩,Prod.ext gx hy⟩)
  · rw [hx] at gu; rw [gy] at hu
    exact Or.inr (Or.inr ⟨⟨ha,ga,strictCast.mp gu,strictCast.mp hu⟩,Prod.ext hx gy⟩)
  · exact Or.inl (Or.inr ⟨ga,ha,by exact_mod_cast gy.symm.trans hy,parallelTest gu hu⟩)
private theorem strictInterior {a b : ℤ} {x : ℝ} (g : coordBetween a b x) (h : x≠a) (h' : x≠b) : str a b x := by
  rcases g with G|G
  · have H : a≤b := by exact_mod_cast G.1.trans G.2
    exact ⟨by simpa [min_eq_left H] using G.1.lt_of_ne h.symm, by simpa [max_eq_right H] using G.2.lt_of_ne h'⟩
  · have H : b≤a := by exact_mod_cast G.1.trans G.2
    exact ⟨by simpa [min_eq_right H] using G.1.lt_of_ne h'.symm, by simpa [max_eq_left H] using G.2.lt_of_ne h⟩
private theorem same {a : ℤ} {x : ℝ} (h : coordBetween a a x) : x=a :=
  h.elim (fun g=>le_antisymm g.2 g.1) (fun g=>le_antisymm g.2 g.1)
private theorem open_of_away {e : Edge} {x : Plane} (h : x∈shadow e)
    (a : x≠planar (xy e.a)) (b : x≠planar (xy e.b))
    (ax : (e.a.x=e.b.x ∧ e.a.y≠e.b.y) ∨ (e.a.y=e.b.y ∧ e.a.x≠e.b.x)) : openShadow e x := by
  obtain ⟨hx,hy⟩:=h
  rcases ax with ⟨g,_⟩|⟨g,_⟩
  · have h₁ : x.1=(e.a.x:ℝ) := same (by rwa [←g] at hx)
    exact Or.inl ⟨g,h₁,strictInterior hy (fun h=>a (Prod.ext h₁ h)) (fun h=>b (Prod.ext (h₁.trans (congrArg (fun n : ℤ => (n:ℝ)) g)) h))⟩
  · have h₂ : x.2=(e.a.y:ℝ) := same (by rwa [←g] at hy)
    exact Or.inr ⟨g,h₂,strictInterior hx (fun h=>a (Prod.ext h h₂)) (fun h=>b (Prod.ext h (h₂.trans (congrArg (fun n : ℤ => (n:ℝ)) g))))⟩
private theorem outsideCenter {b : Branch} {l : Layout} {x : Plane} (H : outside b l x)
    (i : Tag) (hi : valid b l i) : x≠planar (xy (edge b l i).a) := by
  rintro rfl; exact H i hi (by simp [planar,inner,delta])
theorem visibleOutside {k : ℤ} (hk : 1≤k) (b : Branch) {q : Space} (g : q∈diagram b (layout k b) (finalStage b))
    (h : outside b (layout k b) (proj q)) :
    ∃i,valid b (layout k b) i ∧ openShadow (edge b (layout k b) i) (proj q) ∧ q.2.2=((edge b (layout k b) i).a.z:ℝ) := by
  let l := layout k b
  obtain ⟨i,hi,v|s⟩ := (terminalCarrier hk b q).mp g
  · have n:=neighbors hk b i hi
    have n':=(neighbors hk b (next b l i) n.2.1).2.2.2.2
    rw [show prev b l (next b l i)=i from n.2.2.2.1] at n'
    have ax:=axial hk b i hi
    refine ⟨i,hi,open_of_away ⟨v.1,v.2.1⟩ (outsideCenter h i hi) ?_ ax.2,?_⟩
    · rw [n']; exact outsideCenter h _ n.2.1
    · have z:=v.2.2; rw [←ax.1] at z; exact same z
  · exact (outsideCenter h i hi (spacerShadow hk b i hi s)).elim
private theorem castBetween {a b c : ℤ} (h : strictBt a b c) : coordBetween a b (c:ℝ) := by
  unfold strictBt at h; unfold coordBetween; exact_mod_cast (show (a≤c ∧ c≤b) ∨ (b≤c ∧ c≤a) by omega)
private theorem selfB (a : ℤ) : coordBetween a a (a:ℝ) := Or.inl ⟨le_rfl,le_rfl⟩
theorem doubleIff {k : ℤ} (hk : 1≤k) (b : Branch) (x : Plane) :
    doublePoint (regularized b (layout k b) 1) x ↔
      ∃p, actual k b p ∧ x=planar (crossesAt (edge b (layout k b) p.1) (edge b (layout k b) p.2)) := by
  let l:=layout k b
  constructor
  · intro D
    have H : outside b l x := fun i hi I=>noBoxDouble hk b i hi I (by norm_num) le_rfl D
    obtain ⟨q,hq,r,hr,h₁,h₂,ne⟩:=D
    have H₁ : outside b l (proj q) := h₁ ▸ H
    have H₂ : outside b l (proj r) := h₂ ▸ H
    obtain ⟨i,hi,vi,zi⟩:=visibleOutside hk b ((awayFromBoxes b l (by norm_num [mem_Icc]) H₁).mp hq) H₁
    obtain ⟨j,hj,vj,zj⟩:=visibleOutside hk b ((awayFromBoxes b l (by norm_num [mem_Icc]) H₂).mp hr) H₂
    rw [h₁] at vi; rw [h₂] at vj
    rcases meeting vi vj with par|⟨c,e⟩|⟨c,e⟩
    · have E:=parallelFacts hk b i j hi hj par; subst j
      have P:=h₁.trans h₂.symm
      exact (ne (Prod.ext (congrArg (fun p : Plane=>p.1) P) (Prod.ext (congrArg (fun p : Plane=>p.2) P) (zi.trans zj.symm)))).elim
    · exact ⟨(i,j),⟨hi,hj,c⟩,e⟩
    · exact ⟨(j,i),⟨hj,hi,c⟩,e⟩
  · rintro ⟨⟨i,j⟩,⟨hi,hj,c⟩,rfl⟩
    let v:=edge b l i; let h:=edge b l j; let p:=planar (crossesAt v h)
    have O : outside b l p := fun s hs H=>crossingOutside hk b hs hi hj c (inner_sub _ H)
    have z := (pairFacts hk b i j hi hj).2.2.2 c
    have V : atZ p v.a.z∈rectangle v := by
      refine ⟨?_,castBetween c.2.2.2,?_⟩
      · change coordBetween v.a.x v.b.x (v.a.x:ℝ); rw [←c.1]; exact selfB _
      · change coordBetween v.a.z v.b.z (v.a.z:ℝ); rw [←(axial hk b i hi).1]; exact selfB _
    have U : atZ p h.a.z∈rectangle h := by
      refine ⟨castBetween c.2.2.1,?_,?_⟩
      · change coordBetween h.a.y h.b.y (h.a.y:ℝ); rw [←c.2.1]; exact selfB _
      · change coordBetween h.a.z h.b.z (h.a.z:ℝ); rw [←(axial hk b j hj).1]; exact selfB _
    refine ⟨atZ p v.a.z,(awayFromBoxes (q:=atZ p v.a.z) b l (by norm_num [mem_Icc]) O).mpr ((terminalCarrier hk b _).mpr ⟨i,hi,Or.inl V⟩),
      atZ p h.a.z,(awayFromBoxes (q:=atZ p h.a.z) b l (by norm_num [mem_Icc]) O).mpr ((terminalCarrier hk b _).mpr ⟨j,hj,Or.inl U⟩),rfl,rfl,?_⟩
    intro eq; apply z.1; have H:=congrArg (fun u : Space=>u.2.2) eq
    change (v.a.z:ℝ)=(h.a.z:ℝ) at H; exact_mod_cast H
end
end PetalProjection
