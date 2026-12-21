import FrequencyPairs

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}


def available (u : ℕ) (P : Matrix) (key : ℕ × ℕ) :=
  someMask (fun j =>
    mono u key.1 (inc P.length key.2) (cut j P) &&&
    mono u (inc P.length key.1) key.2 (cut j P)) (List.range P.length)

theorem available_ok {P : Matrix} (h : on u i) (l : 0<P.length) (e : ℕ × ℕ) :
    on (available u P e) i ↔ permitted (row i P) e := by
  rw [permitted,row_len,test,possible,reduced (by simpa)]
  simp only [available,on_some,List.mem_range,on_and,mono_ok h,row_cut,row_len,measure,
    colors,Prod.mk.injEq,forall_and]

def enabled (u : ℕ) (P : Matrix) :=
  someMask (available u P) (pairs P.length)

theorem enabled_ok {P : Matrix} (h : on u i) (l : 5≤P.length) :
    on (enabled u P) i ↔ ∃ q, circleX (row i P) q := by
  simp only [enabled,on_some,available_ok h (by omega : 0<P.length)]
  constructor
  · rintro ⟨k,t,s⟩
    exact ⟨_,perform (by simpa) (by rwa [row_len]) s⟩
  rintro ⟨q,d⟩
  obtain ⟨k,r,t,_⟩ := as_key d
  exact ⟨k,by simpa using r,t⟩

theorem no_switch (h : IsPetalWord p) (l : 5≤p.length) (f : Free p)
    (s : ¬∃ q, circleX p q) : Rigid p := by
  intro q o w
  have r := (recut_iff_orbit h).mpr o
  refine ⟨fun d => f.undeletable h (by omega) r d,?_⟩
  intro x
  obtain ⟨v,_,a⟩ := recut_transport (r.petal h) (fromX (r.petal h) x) (inverse h r)
  exact s ⟨v,a⟩

end PetalProbability.Frequency
