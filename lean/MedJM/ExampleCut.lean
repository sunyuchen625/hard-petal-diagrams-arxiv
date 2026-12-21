import BlockLock

namespace HardPetal.Example
open Block Omega Chords
variable {p q : Word} {a b c d n : Nat}

def up (n a : Nat) := if a+1=n then 0 else a+1

theorem valid_succ (x : a<n) : up n a<n ∧ Suc n a (up n a) := by
  unfold up Suc
  split <;> omega

theorem fixed (b' : b<n) (r : Suc n a b) : b=up n a := by
  unfold up Suc at *
  split <;> omega

def check (p : Word) (a b c d : Nat) : Bool :=
  (List.range p.length).any fun i =>
    (pairsAtZero (rotPos i p)).all fun e => colors a b c d e.1 == colors a b c d e.2

theorem check_spec (l : 0<p.length) : check p a b c d=true ↔ test p a b c d := by
  simp only [check,List.any_eq_true,List.mem_range,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨i,_,g⟩
    exact ⟨_,⟨i,rfl⟩,g⟩
  rintro ⟨u,⟨i,rfl⟩,g⟩
  exact ⟨i%p.length,Nat.mod_lt _ l,by rw [rotPos_mod];exact g⟩

def choices (p : Word) : List (Nat × Nat) := (List.range p.length).flatMap fun a =>
  ((List.range p.length).filter fun c =>
    let b := up p.length a
    let d := up p.length c
    decide (5≤p.length ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d) && check p a b c d).map fun c => (a,c)

theorem choices_spec :
    (a,c)∈choices p ↔ Frame p.length a (up p.length a) c (up p.length c) ∧
      test p a (up p.length a) c (up p.length c) := by
  simp only [choices,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
    Bool.and_eq_true,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,ha,_,⟨hc,⟨l,i,j,k,z⟩,t⟩,rfl,rfl⟩
    obtain ⟨hb,f⟩ := valid_succ ha
    obtain ⟨hd,g⟩ := valid_succ hc
    exact ⟨⟨l,ha,hb,hc,hd,f,g,i,j,k,z⟩,(check_spec (by omega)).mp t⟩
  rintro ⟨e,t⟩
  exact ⟨a,e.ha,c,⟨e.hc,⟨e.size,e.ac,e.ad,e.bc,e.bd⟩,(check_spec
    (by have := e.size;omega)).mpr t⟩,rfl,rfl⟩

def perform (p : Word) (e : Nat × Nat) :=
  p.map (sw e.1 (up p.length e.1) e.2 (up p.length e.2))

theorem actions : circleX p q ↔ ∃ e∈choices p, q=perform p e := by
  constructor
  · rintro ⟨a,b,c,d,t,w,rfl⟩
    rw [fixed t.hb t.ab,fixed t.hd t.cd] at *
    exact ⟨(a,c),choices_spec.mpr ⟨t,w⟩,rfl⟩
  rintro ⟨⟨a,c⟩,h,rfl⟩
  exact ⟨_,_,_,_,(choices_spec.mp h).1,(choices_spec.mp h).2,rfl⟩

end HardPetal.Example
