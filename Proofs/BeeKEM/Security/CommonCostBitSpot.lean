module

public import Proofs.BeeKEM.Security.CommonCostBitActor
public import Proofs.BeeKEM.Security.LiveBroadcastCommonBits
public import Proofs.BeeKEM.Security.LiveAdaptiveFocusResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Measured

open Live.Wave IdealSecret
open Wide.Select.Meter.Actor (BitReader)
open Adaptive.Continuation.Filtered (inspect unaffected same_play)

variable {U : Type} {P : Suite} {n d : Nat}

abbrev State (U : Type) (P : Suite) (n : Nat) :=
  Machine.State U (Response U P n)

variable (U : Type) (P : Suite) (i : Nat) (axis : Fin n)

def reader : BitReader U n (State U P n) (Option Bool) where
  start s _ _ :=
    let before := (s.seen.take (i+1)).length
    ⟨if before = i then none else some false,5*(i+1)+3⟩
  query a := ⟨if a.isNone then some axis else none,3⟩
  record _ b := ⟨some b,2⟩
  finish a := ⟨fun _ ↦ a.getD false,3⟩

theorem reader_within : (reader U P i axis).Within (5*(i+1)+3) :=
  ⟨fun _ _ _ ↦ le_rfl,fun _ ↦ Nat.le_add_left _ _,fun _ _ ↦
    Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_left _ _),fun _ ↦ Nat.le_add_left _ _⟩

theorem one (s : State U P n) (u : U) (c : Nat) (z : Bits n) (hit : s.seen.length = i) :
    ((reader U P i axis).supply (P := P) (1,s) (.inr (.challenge u c))
      (.inr (some z))).value = (0,.inr (some (fun _ ↦ z axis))) := by
  simp only [BitReader.supply,reader,BitReader.read,List.length_take,hit,
    Nat.min_eq_right (Nat.le_succ _),↓reduceIte]
  rfl

theorem off (s : State U P n) (u : U) (c : Nat) (z : Bits n) (miss : s.seen.length ≠ i) :
    ((reader U P i axis).supply (P := P) (d,s) (.inr (.challenge u c))
      (.inr (some z))).value = (d,.inr (some (fun _ ↦ false))) := by
  have ne : min (i+1) s.seen.length ≠ i := by omega
  cases d <;> simp only [BitReader.supply,reader,BitReader.read,List.length_take,ne,↓reduceIte]
    <;> rfl

variable {U P}

theorem spare (s : State U P n) (r : Request U) (y : Response U P n)
    (early : s.seen.length < i) :
    ((reader U P i axis).supply (d,s) (.inr r) y).value.1 = d := by
  cases r with
  | challenge u c =>
    rcases y with _ | (_ | z)
    · rfl
    · rfl
    · rw [off U P i axis s u c z early.ne]
  | _ => rfl

theorem preserved (s : State U P n) (r : Request U) (y : Response U P n)
    (vote : Bool → Bool) (ready : s.seen.length ≤ i → d = 1)
    (more : List (Response U P n)) :
    let alt := ((reader U P i axis).supply (d,s) (.inr r) y).value.2
    inspect i (fun z ↦ vote (z axis)) ((s.seen ++ [alt]) ++ more) =
      inspect i (fun z ↦ vote (z axis)) ((s.seen ++ [y]) ++ more) := by
  intro alt
  by_cases hit : s.seen.length = i
  · have eq := ready hit.le
    rw [inspect,inspect,List.append_assoc,List.append_assoc,
      List.getElem?_append_right hit.le,List.getElem?_append_right hit.le,
      hit,Nat.sub_self]
    unfold alt
    rw [eq]
    cases r with
    | challenge u c =>
      rcases y with _ | (_ | z)
      · rfl
      · rfl
      · rw [one U P i axis s u c z hit]
        rfl
    | _ => rfl
  · exact congrArg (fun a : Option (Response U P n) ↦
      (a.bind readResult).any (fun z ↦ vote (z axis))) (unaffected i hit alt y more)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Measured
