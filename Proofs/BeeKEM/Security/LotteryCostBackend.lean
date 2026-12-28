module

public import Proofs.BeeKEM.Security.LotteryCostInventory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest

open IdealSecret
open Cost (Tick)
open Cost.Path (table_steps table_value arrayBound array_poly)
open Cost.Repeat (retained_length)
open Wide.Meter (Cache send send_value send_steps)
open Select.Meter (Service release release_value release_steps load load_value load_steps
  loadBound load_poly)
open Meter.Log (fillBound fill_poly)

variable {P : Suite} {n m q h : Nat} (hh : 0 < h) (fill : P.SK) (x : Draw P m q h)

def cache : Tick (Cache P m q h) :=
  let rows := Cost.Path.table fun s ↦ Cost.Path.table (send fill x (table x) s 0)
  ⟨⟨table x, rows.value⟩, rows.steps + 2⟩

theorem cache_value : (cache fill x).value.inputs hh = Wide.stage hh fill x 0 := by
  simp only [cache, Cache.inputs, table_value, send_value, Wide.stage]
  apply congrArg (Wide.machine hh (table x))
  funext s
  simp only [Wide.bulk, Nat.not_lt_zero, ↓reduceIte]

def cacheBound (q h N : Nat) := fillBound (q+1) (arrayBound h N) + 2

theorem cache_steps : (cache fill x).steps ≤ cacheBound q h (Wide.count m q h) :=
  Nat.add_le_add_right (table_steps (fun _ ↦ table_steps (send_steps fill x (table x) _ 0))) 2

variable (bk : Book P) (C : Cache P m q h) (k : Nat) (s : Public.State (User m) P)
    (req : Request (User m))

def publicInput := expose fill bk (Plain.clip q h (C.inputs hh))

def step : Tick (Public.Frame (User m) P) :=
  match req, s.1 with
  | .compromise a, _ =>
    let ps := (publicInput hh fill bk C).retained s.1 k a
    let held := release fill bk ps
    let snap := Later.Meter.report s.1 a held.value
    ⟨⟨s, .inl (.snapshot snap), 0, s.1.elim ∅ fun g ↦ g.inbox a, false⟩, held.steps + 12⟩
  | .update u, some g =>
    if ((g.tree u).key u).isSome then
      let a := Wide.Meter.patch C hh u g
      let d := Plain.width q h g.rank (g.tree u).depth
      let patch := Patch.mk a.value.personal (a.value.layers.reverse.take d).reverse
      let o := g.issue u (.update u patch ((g.tree u).direct u))
      ⟨⟨(o.state, s.2), .inl o.reply, o.op, o.seen, false⟩,
        a.steps + 3 * a.value.layers.length + 22⟩
    else ⟨⟨(some g, s.2), .inl .denied, 0, ∅, false⟩, 6⟩
  | _, _ => ⟨(publicInput hh fill bk C).plain k s req, 9⟩

theorem step_value :
    (step hh fill bk C k s req).value = (publicInput hh fill bk C).plain k s req := by
  cases req with
  | compromise a =>
    simp only [step, release_value]
    rfl
  | update u =>
    rcases s with ⟨_ | g, used⟩
    · rfl
    simp only [step, Wide.Meter.patch_value, publicInput, expose, Plain.clip, Public.Inputs.plain,
      Public.Inputs.process]
    split <;> rfl
  | _ => rfl

def stepBound (q h N : Nat) :=
  Wide.Meter.buildBound q h N + 3*h + Meter.scan q N + 22

theorem step_steps (cap : bk.length ≤ Wide.count m q h) (room : Cost.Exposed.size s.1 ≤ q+1) :
    (step hh fill bk C k s req).steps ≤ stepBound q h (Wide.count m q h) := by
  unfold step
  split
  · rename_i a
    have len := (retained_length (publicInput hh fill bk C) s.1 k a).trans (Nat.succ_le_succ room)
    exact (Nat.add_le_add_right (release_steps fill bk cap len) 12).trans (by unfold stepBound; omega)
  · rename_i u g eq
    rw [eq] at room
    split
    · have len : (Wide.Meter.patch C hh u g).value.layers.length = h := by
        simp [Wide.Meter.patch_value, Cache.inputs, Wide.machine, Wide.packet]
      have bound := Wide.Meter.patch_steps C hh u g room
      simp only [len, stepBound]
      omega
    · change 6 ≤ _
      unfold stepBound
      omega
  · change 9 ≤ _
    unfold stepBound
    omega

def controller (g : MapKey P n) (pad : Bits n) : Service (User m) P n where
  ready := Cost.Path.table fun a ↦ ⟨C.book (init a), 3⟩
  step := step hh fill bk C
  output p := ⟨Plain.read hh pad (Select.raw g x) p, 16⟩

theorem controller_value (g : MapKey P n) (pad : Bits n) :
    (controller hh fill x bk C g pad).Implements (publicInput hh fill bk C)
      (Plain.read hh pad (Select.raw g x)) where
  ready := by rw [controller, table_value]; rfl
  step := step_value hh fill bk C
  output _ := rfl

def controllerBound (m q h N : Nat) := fillBound (m+1) 3 + stepBound q h N + 16

theorem controller_steps (g : MapKey P n) (pad : Bits n)
    (cap : bk.length ≤ Wide.count m q h) :
    (controller hh fill x bk C g pad).Within (q+1) (controllerBound m q h (Wide.count m q h)) where
  ready := (table_steps (p := 3) fun _ ↦ le_rfl).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  step a d y seen room r := by
    have len := (Service.Implements.size (controller_value hh fill x bk C g pad) seen).trans room.le
    exact (step_steps hh fill bk C a y r cap len).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  output _ _ _ _ _ _ _ _ := Nat.le_add_left _ _

def setup (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (pad : Bits n) : Backend P m n q h :=
  fun y ↦
    let keys := load (unmasked m q) y
    let rows := cache fill y
    ⟨controller hh fill y keys.value rows.value g pad, keys.steps + rows.steps + 5⟩

theorem setup_value (g : MapKey P n) (pad : Bits n) :
    (setup hh fill g pad x).value.Implements (inputs hh fill x)
      (Plain.read hh pad (Select.raw g x)) := by
  simp only [setup, load_value, inputs, inventory, ← cache_value]
  exact controller_value _ _ _ _ _ _ _

def budget (m q h N : Nat) :=
  loadBound N + cacheBound q h N + 5 + controllerBound m q h N

theorem setup_steps (g : MapKey P n) (pad : Bits n) :
    Cheap (setup (m := m) (q := q) hh fill g pad) (budget m q h (Wide.count m q h)) := by
  intro y
  constructor
  · exact (Nat.add_le_add_right (Nat.add_le_add (load_steps (unmasked m q) y)
      (cache_steps fill y)) 5).trans (Nat.le_add_right _ _)
  · simp only [setup, load_value]
    have cap := book_length (unmasked m q) y
    have price := controller_steps hh fill y _ (cache fill y).value g pad cap
    exact ⟨price.ready.trans (Nat.le_add_left _ _),
      fun a d z seen room r ↦ (price.step a d z seen room r).trans (Nat.le_add_left _ _),
      fun a d z seen room r p hit ↦
        (price.output a d z seen room r p hit).trans (Nat.le_add_left _ _)⟩

theorem budget_poly {m q h N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ budget (m z) (q z) (h z) (N z)) :=
  let one := PolyBound.const 1
  let three := PolyBound.const 3
  let cache := (fill_poly (pq.add one) (array_poly ph pn)).add (PolyBound.const 2)
  let step := (((Wide.Meter.build_poly pq ph pn).add (three.mul ph)).add
    (Meter.scan_poly_bound pq pn)).add (PolyBound.const 22)
  let controller := ((fill_poly (pm.add one) three).add step).add (PolyBound.const 16)
  (((load_poly pn).add cache).add (PolyBound.const 5)).add controller

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest
