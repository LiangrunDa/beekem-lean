module

public import Proofs.BeeKEM.Security.IntervalFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Interval

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

structure Offsets (m L : Nat) where
  person : Fin L → User m
  gap : Fin L → Nat
  fallback : Fin L

namespace Offsets

variable (T : Offsets m L) (i : Slot q) (t : Transcript (User m))

def start (r : Fin L) : Slot q := ⟨i.val - T.gap r, (Nat.sub_le _ _).trans_lt i.isLt⟩

def menu (q : Nat) : Menu m q L where
  mask a r := mask (some (T.person r)) (T.start a r) a
  active _ _ := active _ _ _
  fallback := T.fallback

def Allows : Prop :=
  ∃ lo x, Recovery t.dag t.log lo i x ∧ ∃ r, T.person r = x ∧ lo.val + T.gap r = i.val

theorem allows_iff :
    T.Allows i t ↔ ∃ r, T.gap r ≤ i.val ∧
      Recovery t.dag t.log (T.start i r) i (T.person r) := by
  constructor
  · rintro ⟨lo, x, ready, r, rfl, eq⟩
    have same : T.start i r = lo := Fin.ext (by simp only [start]; omega)
    exact ⟨r, by omega, same.symm ▸ ready⟩
  · rintro ⟨r, le, ready⟩
    exact ⟨_, _, ready, r, rfl, Nat.sub_add_cancel le⟩

variable {T i t}

theorem Allows.cover (ok : T.Allows i t) (k : Nat) : (T.menu q).CoversRequired k i t := by
  obtain ⟨r, _, h⟩ := (allows_iff _ _ _).mp ok
  refine ⟨r, required h.ordered h.rows ?_, timed h.ordered ?_ h.later⟩
  · intro b eq
    rw [Option.some.inj eq]
    exact h.leaf
  · exact fun b ne ↦ h.initial b (fun eq ↦ ne (congrArg some eq))

theorem Allows.good (ok : T.Allows i t) : Good i t := by
  obtain ⟨lo, x, recov, _⟩ := ok
  exact .inr ⟨lo, x, recov⟩

def pair (a b : User m) (d : Nat) : Offsets m 4 where
  person j := if j.val < 2 then a else b
  gap j := d + (j.val % 2)
  fallback := 0

theorem pair_allows {a b x : User m} {d : Nat} {lo : Slot q}
    (recov : Recovery t.dag t.log lo i x) (role : x = a ∨ x = b)
    (delta : lo.val+d = i.val ∨ lo.val+(d+1) = i.val) : (pair a b d).Allows i t := by
  refine ⟨lo,x,recov,?_⟩
  rcases role with rfl | rfl <;> rcases delta with h | h
  · exact ⟨0, rfl, h⟩
  · exact ⟨1, rfl, h⟩
  · exact ⟨2, rfl, h⟩
  · exact ⟨3, rfl, h⟩

end Offsets

end Proofs.BeeKEM.Security.Live.Wide.Select.Interval
