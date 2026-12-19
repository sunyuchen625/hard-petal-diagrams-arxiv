import BlockMarks
/-! Transport the exchange colors, the two transpositions and their
output across every symmetry rule in StepM. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

theorem map_cut (f : Nat → Nat) (h : CyclicEq p q) : CyclicEq (p.map f) (q.map f) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,(rotPos_map _ _ _).symm⟩

theorem cut_petal (hp : IsPetalWord p) (h : CyclicEq p q) : IsPetalWord q := by
  obtain ⟨i,rfl⟩ := h; exact hp.rotPos i

theorem mem_of_cut (h : CyclicEq p q) (hx : x ∈ q) : x ∈ p := by
  obtain ⟨i,rfl⟩ := h
  unfold rotPos at hx; split at hx
  · contradiction
  · exact (List.mem_append.mp hx).elim List.mem_of_mem_drop List.mem_of_mem_take

theorem possible.map {α β : Type} {f : Nat → α} {g : Nat → β} {u : Nat → Nat}
    (h : possible p f) (hg : ∀ x ∈ p, ∀ y ∈ p, f x=f y → g (u x)=g (u y)) :
    possible (p.map u) g := by
  obtain ⟨w,hw,hm⟩ := h
  refine ⟨_,map_cut u hw,?_⟩
  rw [pairsAtZero_map]
  intro t ht
  obtain ⟨⟨x,y⟩,he,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hx,hy⟩ := mem_pairsAtZero_mem he
  exact hg x (mem_of_cut hw hx) y (mem_of_cut hw hy) (hm _ he)

theorem possible.flip {α β : Type} {f : Nat → α} {g : Nat → β}
    (hp : IsPetalWord p) (h : possible p f)
    (hg : ∀ x ∈ p, ∀ y ∈ p, f x=f y → g (p.length-1-x)=g (p.length-1-y)) :
    possible (symWord p) g := by
  obtain ⟨w,hw,hm⟩ := h
  have c : CyclicEq (symWord p) (symWord w) := by
    obtain ⟨i,rfl⟩ := hw; exact cyclicEq_symm (symWord_rotPos i p)
  have hl := cyclicEq_length hw
  have odd := hp.1
  cases w with
  | nil => simp only [List.length_nil] at hl; omega
  | cons z t =>
    let F := fun x => p.length-1-x
    have ev : t.length%2=0 := by simp only [List.length_cons] at hl; omega
    have hc : CyclicEq (symWord (z::t)) (F z :: t.reverse.map F) := by
      simpa only [symWord,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
        ← hl,F,List.singleton_append] using swapCut (t.reverse.map F) [F z]
    refine ⟨_,cyclicEq_trans c hc,?_⟩
    rw [pairsAtZero,pairsAdj_reverse_map _ ev]
    intro e he
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp he
    rw [List.mem_reverse] at hxy
    obtain ⟨hx,hy⟩ := mem_pairsAtZero_mem (p:=z::t) hxy
    exact (hg x (mem_of_cut hw hx) y (mem_of_cut hw hy) (hm (x,y) hxy)).symm

def inc (N x : Nat) := if x+1=N then 0 else x+1

theorem modular (hx : x<N) : inc N x = (x+1)%N := by
  unfold inc; split
  · rename_i e; rw [e,Nat.mod_self]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

theorem inc_bound (h : x<N) : inc N x < N := by unfold inc; split <;> omega
theorem inc_inj (_hx : x<N) (_hy : y<N) : inc N x=inc N y ↔ x=y := by
  unfold inc; split <;> split <;> omega

theorem next (hx : x<N) (hy : y<N) (h : Suc N x y) :
    Suc N (inc N x) (inc N y) := by
  unfold Suc at *
  unfold inc; split <;> split <;> omega

theorem Frame.turn (h : Frame N a b c d) :
    Frame N (inc N a) (inc N b) (inc N c) (inc N d) :=
  ⟨h.size,inc_bound h.ha,inc_bound h.hb,inc_bound h.hc,inc_bound h.hd,next h.ha h.hb h.ab,
    next h.hc h.hd h.cd,mt (inc_inj h.ha h.hc).mp h.ac,mt (inc_inj h.ha h.hd).mp h.ad,
    mt (inc_inj h.hb h.hc).mp h.bc,mt (inc_inj h.hb h.hd).mp h.bd⟩

theorem Frame.flip (h : Frame N a b c d) :
    Frame N (N-1-d) (N-1-c) (N-1-b) (N-1-a) := by
  obtain ⟨_,_,_,_,_,j,k,_,_,_,_⟩ := h
  unfold Suc at j k
  constructor <;> first | omega | unfold Suc; omega

theorem mark_turn (ha : a<N) (hb : b<N) (hx : x<N) (hy : y<N)
    (h : mark a b x = mark a b y) :
    mark (inc N a) (inc N b) (inc N x) = mark (inc N a) (inc N b) (inc N y) := by
  rw [same_mark] at h ⊢
  unfold inc
  split <;> split <;> split <;> split <;> omega

theorem mark_flip (ha : a<N) (hb : b<N) (hx : x<N) (hy : y<N)
    (h : mark a b x = mark a b y) :
    mark (N-1-b) (N-1-a) (N-1-x) = mark (N-1-b) (N-1-a) (N-1-y) := by
  rw [same_mark] at h ⊢
  omega
