module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRestrictClock

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (Chart)
open Turns (demand mem_demand want bans mem_bans atSlot segment)
open TracePlan (required)
open Timing (counter)

variable {m q h k R r l : Nat} {hh : 0 < h} {i j : Slot q}
    {t : Transcript (User m)} {s : View} {b : User m} {M : Mask m q}
    {C : Word m q R}

open Cost (Tick)

variable {F G : Policy m q} {u v : Nat}

def reader (f : Reader F) (g : Reader G) : Reader (restrictPolicy F G) where
  run t :=
    let x := f.run t
    let y := g.run t
    let rows := Cost.Path.table fun j : Slot q ↦ (⟨x.value j && y.value j,4⟩ : Tick Bool)
    ⟨rows.value,x.steps+y.steps+rows.steps+(m+1)*4+6⟩
  correct t := by
    funext j
    simp only [Cost.Path.table_value,f.correct,g.correct,restrictPolicy]

def fee (m q u v : Nat) := u+v+((q+1)*(4+3)+2)+(m+1)*4+6

theorem steps {f : Reader F} {g : Reader G} (left : f.Within u) (right : g.Within v) :
    (reader f g).Within (fee m q u v) := by
  intro t len views
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add_right _ ((m+1)*4)
  apply Nat.add_le_add (Nat.add_le_add (left t len views) (right t len views))
  exact Cost.Path.table_steps fun _ ↦ le_rfl

theorem fee_poly {m q u v : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pu : PolyBound u) (pv : PolyBound v) :
    PolyBound (fun z ↦ fee (m z) (q z) (u z) (v z)) :=
  let rows := ((pq.add (PolyBound.const 1)).mul (PolyBound.const (4+3))).add (PolyBound.const 2)
  let flags := (pm.add (PolyBound.const 1)).mul (PolyBound.const 4)
  (((pu.add pv).add rows).add flags).add (PolyBound.const 6)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
