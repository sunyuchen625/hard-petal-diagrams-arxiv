import TrailConcat

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

open Chords Block Omega
variable {z : ℕ} {t : Word}

def letter : Shield.Op → Op
  | .I .. => .add
  | .X .. => .exchange
  | .D .. => .drop

def Spells (B : ℕ) (p q : Word) (ops : List Shield.Op) :=
  ∃ t : Path p q, t.peak≤B ∧ t.steps.map Prod.fst=ops.map letter

theorem lift_op (e : z∉t) (hz : z≤t.length) (ev : t.length%2=0)
    (hp : p.length≤B) (hq : q.length≤B) (o : Shield.Op) (h : Shield.next p o = some q) :
    Spells (B+t.length) (surround z t p) (surround z t q) [o] := by
  have x : (surround z t p).length≤B+t.length := by simp [hp]
  have y : (surround z t q).length≤B+t.length := by simp [hq]
  cases o with
  | I j m rev =>
    rw [Shield.next] at h
    split at h
    · rename_i h'
      obtain rfl := Option.some.inj h.symm
      exact ⟨.step .add (lift_plus e hz h'.1 h'.2) (.stop _),by simp only [Path.peak];exact max_le x y,rfl⟩
    · contradiction
  | D a =>
    simp only [Shield.next] at h
    generalize p.take (min (p.idxOf a) (p.idxOf (a+1))) = l at h
    generalize p.drop (min (p.idxOf a) (p.idxOf (a+1))+2) = r at h
    split at h
    · rename_i h'
      obtain rfl := Option.some.inj h.symm
      rcases h' with ⟨bound,ha,hb,rfl|rfl⟩
      · exact ⟨.step .drop (lift_minus_trace (l:=l) (r:=r) (a:=a) (b:=a+1)
          e (.inl rfl) (by omega) ⟨ha,hb⟩) (.stop _),
            by simp only [Path.peak];exact max_le x y,rfl⟩
      · rw [show shrink a (a+1)=shrink (a+1) a by funext i; simp [shrink]] at y ⊢
        exact ⟨.step .drop (lift_minus_trace (l:=l) (r:=r) (a:=a+1) (b:=a)
          e (.inr rfl) (by omega) ⟨hb,ha⟩) (.stop _),
            by simp only [Path.peak];exact max_le x y,rfl⟩
    · contradiction
  | X a m w =>
    simp only [Shield.next] at h
    generalize p.take (p.idxOf a) = l at h
    generalize p.drop (p.idxOf a+1) = r at h
    split at h
    · rename_i h'
      obtain rfl := Option.some.inj h.symm
      obtain ⟨rfl,le,re,ge,ok⟩ := h'
      obtain ⟨u,v,c,g,d⟩ := lift_exchange_trace e hz ev le re ge ok
      refine ⟨.step .cut c (.step .exchange g (.step .cut d (.stop _))),?_,rfl⟩
      exact max_le x (max_le ((cyclicEq_length c) ▸ x) (max_le ((cyclicEq_length d).symm ▸ y) y))
    · contradiction

theorem lift_run (e : z∉t) (hz : z≤t.length) (ev : t.length%2=0)
    {ops : List Shield.Op} (h : run B p ops = some q) :
    Spells (B+t.length) (surround z t p) (surround z t q) ops := by
  induction ops generalizing p with
  | nil =>
    have l := run_bound h
    rw [run,ite_eq_left l] at h
    obtain rfl := Option.some.inj h
    exact ⟨.stop _,by simp [Path.peak,l],rfl⟩
  | cons o ops ih =>
    have l := run_bound h
    rw [run,ite_eq_left l] at h
    obtain ⟨u,hu,r⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,a,b⟩ := lift_op e hz ev l (run_bound r) o hu
    obtain ⟨j,x,y⟩ := ih r
    exact ⟨s.join j,by rw [Path.join_peak];exact max_le a x,by simp [Path.join_steps,b,y]⟩

theorem lift_block {ops : List Shield.Op} (h : certified p ops) (hq : IsPetalWord (z::q)) :
    Spells ((surround z q p).length+4) (surround z q p) (z::q) ops := by
  have fr := (List.nodup_cons.mp hq.nodup).1
  have hz := hq.mem_lt (x:=z) (by simp)
  have ev := hq.1
  simp only [List.length_cons] at hz ev
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at h
  have k := lift_run fr (by omega) (by omega) h.2
  rwa [Shield.singleton,show p.length+4+q.length=(surround z q p).length+4 by simp;omega] at k
end HardPetal.Trail
