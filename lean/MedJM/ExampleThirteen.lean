import ExampleCut
import RigidCounts

namespace HardPetal.Example
open Block Omega Chords
variable {p q : Word} {a b c d n : Nat}

def start : Word := [3,0,6,9,12,4,2,7,10,5,1,8,11]
def first := perform start (0,5)
def alt := perform start (1,4)
def last := perform first (1,4)

set_option maxHeartbeats 500000 in
theorem frames : choices start=[(0,5),(1,4),(4,1),(5,0)] := by decide +kernel

theorem both (q : Word) : circleX start q ↔ q=first ∨ q=alt := by
  rw [actions,frames]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨_,h,rfl⟩
    rcases h with rfl|rfl|rfl|rfl <;> decide
  rintro (rfl|rfl)
  · exact ⟨_,.inl rfl,rfl⟩
  exact ⟨_,.inr (.inl rfl),rfl⟩

theorem next_step : circleX first last :=
  actions.mpr ⟨(1,4),by decide +kernel,rfl⟩

theorem deletion : TMinusAtHead last [2,7,10,3,1,5,8,4,0,6,9] :=
  ⟨3,2,[4,9,12,5,1,7,10,6,0,8,11],rfl,.inr rfl,rfl⟩

theorem good : IsPetalWord start := (isPetalWordB_true_iff _).mp (by decide)

def edges (d : Nat) := (adjPairs start).filter fun e =>
  (e.1+d)%13 == e.2 || (e.2+d)%13 == e.1

theorem triple :
    (0,6)∈pairsAtZero start ∧ (5,1)∈pairsAtZero start ∧ (4,2)∈pairsAtZero start ∧
    edges 4=[(5,1)] ∧ edges 2=[(4,2)] := by decide +kernel

def noDeletion (p : Word) :=
  ∀ u, Recut p u → ∀ v, ¬TMinusAtHead u v

theorem check_clear (g : isPetalWordB p=true) (n : 3≤p.length)
    (e : PetalSmall.gapFree p=true) : noDeletion p := by
  have t := (isPetalWordB_true_iff _).mp g
  intro u r v d
  exact (PetalSmall.gapFree_iff t).mp e ((orbit_admits_deletion_iff t n).mp
    ⟨_,_,(recut_iff_orbit t).mp r,d⟩)

/-- A deletion is impossible both initially and after *any* one exchange,
allowing arbitrary intervening word symmetries. -/
theorem no_first_exit : noDeletion start ∧
    ∀ u v, Recut start u → circleX u v → noDeletion v := by
  refine ⟨check_clear (by decide) (by decide) (by decide),?_⟩
  intro u v r x
  obtain ⟨q,t,j⟩ := recut_transport (r.petal good) x (inverse good r)
  have k : IsPetalWord v := by
    obtain ⟨a,b,c,d,z,_,rfl⟩ := x
    have l := r.petal good
    apply IsPetalWord.of_nodup_lt
    · simpa using l.1
    · simpa using l.2.1
    · apply nodup_map_mem _ l.nodup
      intro i j _ _ h
      have inj (w) : sw a b c d (sw a b c d w)=w := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := z
        unfold sw;grind
      exact (inj i).symm.trans ((congrArg (sw a b c d) h).trans (inj j))
    intro i h
    obtain ⟨w,g,rfl⟩ := List.mem_map.mp h
    rw [List.length_map]
    unfold sw;repeat' split
    all_goals first | exact z.ha | exact z.hb | exact z.hc | exact z.hd | exact l.mem_lt g
  have w : noDeletion q := by
    rcases (both _).mp j with rfl|rfl <;> exact check_clear (by decide) (by decide) (by decide)
  exact fun _ y => w _ (compose (inverse k t) y)

/-- The indicated order, gives the adjacent heights 3 and 2. -/
theorem delayed_exit : circleX start first ∧ circleX first last ∧ ¬Safe start := by
  have e := (both _).mpr (.inl rfl)
  refine ⟨e,next_step,?_⟩
  intro s
  obtain ⟨g,k⟩ := Safe.exchange good s e
  have z := (Safe.exchange k g next_step).1
  have t := z _ (.step _ _ _ le_rfl (.tMinus deletion) (.refl _ (by decide)))
  exact (by decide : ¬last.length≤11) t

end HardPetal.Example
