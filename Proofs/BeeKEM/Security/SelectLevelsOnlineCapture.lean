module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineScan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Charge

open Cost (Tick ViewBound)
open Select.Common.Compile (Checker)
open Select.Meter (load load_value)
open Select.Meter.Actor (Tagged)
open Wide.Meter (Cache)
open Levels.Meter

variable {σ : Type} {u p : Nat}

section Session

variable (B : Select.Meter.Actor.Code P m n σ) (M : Profile m q)
    (fill : P.SK) (bk : Book P) (x : Draw P m q h) (C : Cache P m q h)
    (hh : 0 < h) (k cut : Nat) (tape : Nat → Bits n) (out : Public.Root (User m) P → Bits n)

def session : Tick (Transcript (User m)) :=
  let hello := B.boot (.inl (.ready (input M fill bk x C hh).initial))
  let run := guarded B M fill bk x C hh k cut tape out (q+1) hello.value (none,∅)
  ⟨run.value,hello.steps + run.steps + 1 + 5⟩

theorem session_value :
    (session B M fill bk x C hh k cut tape out).value =
      ((((input M fill bk x C hh).tree
        (Gate.player (check M C.book) (Screen.player (known bk) (B.player (q+1)))) k).fill out).eval
          (ReadTree.cut cut tape)) := by
  simp only [session,guarded_value]
  exact walk_value M fill bk x C hh k cut tape out (none,∅)
    (B.player (q+1) (.inl (.ready (input M fill bk x C hh).initial))) 0 id

theorem session_log :
    let tr := (session B M fill bk x C hh k cut tape out).value
    tr.log.length ≤ q+1 ∧ ViewBound tr.log (q+1) := by
  simp only [session,guarded_value]
  exact walk_log M fill bk x C hh k cut tape out (none,∅) (B.compile_within (q+1) _)
    (Nat.zero_add _).le

end Session

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Tagged P m n q σ) (pad : Bits n) (i j : Slot q) (b : Bool)
    (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h) (aux : P.PK)
    (vs : Fin h → Version P) (d : Fin h → Bits n)

def capture (M : Profile m q) : Tick (Transcript (User m)) :=
  let x := w.1.1.1
  let ids := Derived.Meter.register j x aux
  let bits := grids g M j x w.2 aux d
  let c := prepare M fill j pool x vs
  let keys := load M.leaves x
  let player := A ids.value
  let z := session player.value M fill keys.value x c.value hh k (FlexEnd.At.cut i b)
    (Position.extend w.1.1.2 pad) (Plain.read hh pad bits.value)
  ⟨z.value,keys.steps + ids.steps + bits.steps + c.steps + player.steps + z.steps + 12⟩

theorem capture_value (M : Profile m q) :
    (capture hh g fill k A pad i j b pool w aux vs d M).value =
      record hh g fill k pad i j b pool w aux
        (Select.Meter.Actor.select A (Function.update (Derived.tags w.1.1.1) j aux)) vs d M := by
  simp only [capture,session_value,input,load_value,prepare_book,prepare_value,
    Derived.Meter.register_value,grids_value]
  rfl

theorem capture_log (M : Profile m q) :
    let tr := (capture hh g fill k A pad i j b pool w aux vs d M).value
    tr.log.length ≤ q+1 ∧ ViewBound tr.log (q+1) := by
  simp only [capture]
  exact session_log _ _ _ _ _ _ _ _ _ _ _

theorem capture_steps (price : Select.Meter.Actor.Fits A u) (M : Profile m q) :
    (capture hh g fill k A pad i j b pool w aux vs d M).steps ≤
      driveBound q h (count m q h) 1 u := by
  let one : Checker (m := m) (fun _ ↦ true) := ⟨fun _ ↦ ⟨true,1⟩,fun _ ↦ rfl⟩
  exact perform_steps M one hh g fill k A pad i j b pool w aux vs d (fun _ _ _ ↦ le_rfl) price

end Charge

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
