import BlockTransport
import HardPetal.OmegaRigidity
/-! A cut-free exchange is an actual move modulo symmetries. Work with
absence of a shorter word at the original cap, not with a knot oracle. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

theorem compose (g : Recut p q) (h : Recut q u) : Recut p u := by
  induction h with
  | refl => exact g
  | cut _ c ih => exact ih.cut c
  | turn _ ih => exact ih.turn
  | flip _ ih => exact ih.flip

theorem inverse_turn (hp : IsPetalWord p) : Recut (rotHeight p) p := by
  have r := shift_recut hp.rotHeight (p.length-1)
  rw [rotHeight_length,rotHeight,List.map_map] at r
  have eq : p.map ((fun x => (x+(p.length-1))%p.length) ∘
      fun x => (x+1)%p.length) = p.map id := by
    apply List.map_congr_left
    intro x hx
    rw [Function.comp_apply,Nat.mod_add_mod,show x+1+(p.length-1)=x+p.length by
        have := hp.2.1; omega,Nat.add_mod_right,Nat.mod_eq_of_lt (hp.mem_lt hx)]
    rfl
  rw [eq,List.map_id] at r
  exact r

theorem inverse (hp : IsPetalWord p) (r : Recut p q) : Recut q p := by
  induction r with
  | refl => exact .refl _
  | cut _ h ih => exact compose (.cut (.refl _) (cyclicEq_symm h)) ih
  | turn h ih => exact compose (inverse_turn (h.petal hp)) ih
  | @flip q h ih =>
    refine compose ?_ ih
    have g := h.petal hp
    have k := (Recut.refl (symWord q)).flip
    rw [symWord_symWord _ (fun _ hx => g.mem_lt hx)] at k
    exact k

theorem reach_recut {B : Nat} (r : Recut p q) (h : p.length ≤ B) :
    ReachableBounded B p q := by
  induction r with
  | refl => exact .refl _ h
  | cut g c ih =>
    exact ih.trans (.step _ _ _ (by rw [g.length]; exact h) (.cyclic c)
      (.refl _ (by rw [← cyclicEq_length c,g.length]; exact h)))
  | turn g ih =>
    exact ih.trans (.step _ _ _ (by rw [g.length]; exact h) .rot
      (.refl _ (by rw [rotHeight_length,g.length]; exact h)))
  | flip g ih =>
    exact ih.trans (.step _ _ _ (by rw [g.length]; exact h) .sym
      (.refl _ (by rw [symWord_length,g.length]; exact h)))

theorem realized_order (hp : IsPetalWord p) (fr : Frame p.length a b c d)
    (t : test p a b c d) (hab : a+1=b) (hcd : c+1=d) (hac : a<c) :
    ∃ u v, Recut p u ∧ XMoveAtZero u v ∧ Recut (p.map (sw a b c d)) v := by
  subst b d
  have h := fr.bc
  obtain ⟨v,hv,g⟩ := ordinary hp (a:=a) (c:=c) (by omega) fr.hd t
  exact ⟨_,_,.cut (.refl _) hv,g,.cut (.refl _) (map_cut _ hv)⟩

theorem realized_cut (hp : IsPetalWord p) (fr : Frame p.length a b c d)
    (t : test p a b c d) (hab : a+1=b) (hcd : c+1=d) :
    ∃ u v, Recut p u ∧ XMoveAtZero u v ∧ Recut (p.map (sw a b c d)) v := by
  rcases Nat.lt_or_gt_of_ne fr.ac with h|h
  · exact realized_order hp fr t hab hcd h
  rw [fr.swap_alt]
  exact realized_order hp fr.alt t.alt hcd hab h

theorem realized (hp : IsPetalWord p) (e : circleX p q) :
    ∃ u v, Recut p u ∧ XMoveAtZero u v ∧ Recut q v := by
  obtain ⟨a,b,c,d,fr,t,rfl⟩ := e
  by_cases h : a+1=b ∧ c+1=d
  · exact realized_cut hp fr t h.1 h.2
  have gap : inc p.length a + 1=inc p.length b ∧ inc p.length c + 1=inc p.length d := by
    obtain ⟨_,_,_,_,_,j,k,_,_,_,_⟩ := fr
    unfold Suc at j k; unfold inc
    split <;> split <;> split <;> split <;> omega
  obtain ⟨g,r,hx⟩ := rotate_data hp fr t
  obtain ⟨u,v,hu,hv,e⟩ := realized_cut hp.rotHeight g r gap.1 gap.2
  rw [← hx] at e
  exact ⟨u,v,compose (.turn (.refl _)) hu,hv,compose (.turn (.refl _)) e⟩

def Safe (p : Word) := ∀ q, ReachableBounded p.length p q → p.length ≤ q.length

theorem Safe.step (h : Safe p) (e : ReachableBounded p.length p q) (l : q.length=p.length) :
    Safe q := by
  intro v hv
  rw [l] at hv ⊢
  exact h _ (e.trans hv)

theorem Safe.exchange (hp : IsPetalWord p) (h : Safe p) (e : circleX p q) :
    Safe q ∧ IsPetalWord q := by
  obtain ⟨u,v,ru,hx,rv⟩ := realized hp e
  have lq : q.length=p.length := by obtain ⟨_,_,_,_,_,_,rfl⟩ := e; simp
  have lv := rv.length.trans lq
  have hv' : Recut v q := by
    obtain ⟨a,b,c,d,fr,_,rfl⟩ := e
    apply inverse _ rv
    apply IsPetalWord.of_nodup_lt
    · simpa using hp.1
    · simpa using hp.2.1
    · apply nodup_map_mem _ hp.nodup
      intro i j _ _ h
      have inj (x) : sw a b c d (sw a b c d x) = x := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := fr
        unfold sw; grind
      exact (inj i).symm.trans ((congrArg (sw a b c d) h).trans (inj j))
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rw [List.length_map]
      unfold sw; repeat' split
      all_goals first | exact fr.ha | exact fr.hb | exact fr.hc | exact fr.hd | exact hp.mem_lt hy
  have e : ReachableBounded p.length p q := by
    refine (reach_recut ru le_rfl).trans (.step _ _ _ ru.length.le (.xMove hx) ?_)
    exact reach_recut hv' lv.le
  exact ⟨h.step e lq,ReachableBounded.preserves_isPetalWord hp e⟩

theorem impossible (hp : IsPetalWord p) (hr : Rigid p) (e : circleX p q) : False := by
  obtain ⟨u,v,ru,hx,_⟩ := realized hp e
  exact (hr _ ((recut_iff_orbit hp).mp ru) v).2 hx

end HardPetal.Block
#print axioms HardPetal.Block.realized
#print axioms HardPetal.Block.Safe.exchange
#print axioms HardPetal.Block.impossible
