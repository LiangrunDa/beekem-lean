module

public import Proofs.BeeKEM.Security.PinsDiagonal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Pins

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

open Neighborhood (Coord value)
open CoveringArray (Agrees)
open Cover (mask)

def flip (v : CoveringArray.Row (Coord m q)) (c : Coord m q) :=
  Function.update v c (!(v c))

def positions (k : Nat) : Spots m q := fun i t ↦
  let v := value (rosterLeast t.dag t.log i)
  Finset.univ.filter fun c ↦ !Scan.walletRule k i (mask i (flip v c)) t.dag t.log

def guess (m q d k : Nat) : Design m q k (size m q d) (copies m q) :=
  draw d k (clear q k) (positions k) (reference m q)

variable {t : Transcript (User m)} {i : Slot q} {r : CoveringArray.Row (Coord m q)}
    {s : Finset (Coord m q)} {c : Coord m q}

theorem free :
    c ∉ positions k i t ↔
      Valid t.dag t.log k (mask i (flip (value (rosterLeast t.dag t.log i)) c)) := by
  simp [positions, Scan.walletRule_iff, Valid]

def Enough (k : Nat) (i : Slot q) (t : Transcript (User m)) (s : Finset (Coord m q)) : Prop :=
  ∀ r, Agrees s (value (rosterLeast t.dag t.log i)) r →
    Valid t.dag t.log k (mask i r)

theorem minimal (enough : Enough k i t s) : positions k i t ⊆ s := by
  intro a ha
  by_contra miss
  apply ((free (k := k) (t := t) (i := i) (c := a)).mpr (enough _ ?_)) ha
  intro b hb
  exact Function.update_of_ne (fun eq : b = a ↦ miss (eq ▸ hb)) _ _

theorem enough (ok : (rosterLeast t.dag t.log i).OutsideWallet t.log k) :
    Enough k i t (positions k i t) := by
  intro u agree
  apply joint
  intro a
  let v := value (rosterLeast t.dag t.log i)
  by_cases same : u a = v a
  · rw [one, same, show Function.update v a (v a) = v from Function.update_eq_self ..]
    rw [show mask i v = rosterLeast t.dag t.log i from fixed ..]
    exact ⟨rosterLeast_rostered _ _ _,ok⟩
  · have ne : a ∉ positions k i t := fun ha ↦ same (agree a ha)
    have swap : u a = !(v a) := by revert same; cases u a <;> cases v a <;> decide
    rw [one, swap]
    exact free.mp ne

theorem enough_iff (ok : (rosterLeast t.dag t.log i).OutsideWallet t.log k) :
    Enough k i t s ↔ positions k i t ⊆ s :=
  ⟨minimal, fun sub u hu ↦ enough ok u (fun a h ↦ hu a (sub h))⟩

theorem subset (ok : (rosterLeast t.dag t.log i).OutsideWallet t.log k) :
    positions k i t ⊆ Cover.touched i t.log := by
  apply minimal
  exact fun _ h ↦ ⟨rostered h, outside h ok⟩

theorem sound (m q d k : Nat) : Sound (guess m q d k) := by
  intro j a tr _ sc ok yes
  have pass : clear q k tr = true := (Bool.and_eq_true _ _ |>.mp ok).1
  have agree : Agrees (positions k j tr) (value (rosterLeast tr.dag tr.log j))
      (fun c ↦ seedEquiv m q d a (.inl c)) := CoveringArray.agrees_of_hit yes
  exact enough ((clear_iff tr).mp pass j sc) _ agree

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Pins
