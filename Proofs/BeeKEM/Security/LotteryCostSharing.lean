module

public import Proofs.BeeKEM.Security.LotteryCostProfile

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing.Compile

open Cost (Tick ViewBound)
open Cost.Path (table_steps table_value)
open Meter.Log (fillBound fill_poly)

section One

variable {m q L : Nat} (F : Profiles m q L) (d k : Nat) (i : Slot q)
    (r : Number m q L d) (t : Transcript (User m))

def build : Tick (Mask m q) :=
  let z := finProdFinEquiv.symm r
  let row := (F i z.1).read fun c ↦ seedEquiv m q d z.2 (.inl c)
  let mask := Cover.mask i row
  let users := Cost.Path.table fun x ↦ ⟨mask.initial x, 17⟩
  let slots := Cost.Path.table fun j ↦ ⟨mask.row j, 21⟩
  ⟨⟨users.value,slots.value⟩, users.steps + slots.steps + 8⟩

theorem build_value : (build F d i r).value = (design F d k).mask i r := by
  simp only [build, table_value, design]

def buildBound (m q : Nat) := fillBound (m+1) 17 + fillBound (q+1) 21 + 8

theorem build_steps : (build F d i r).steps ≤ buildBound m q := by
  apply Nat.add_le_add_right _ 8
  exact Nat.add_le_add (table_steps fun _ ↦ le_rfl) (table_steps fun _ ↦ le_rfl)

def check : Tick Bool := (pass F d k t).both (checkSeed F d k i t r)

theorem check_value :
    (check F d k i r t).value = ((design F d k).ok t && (design F d k).choose i t r) := by
  simp only [check, Tick.both, pass_value, checkSeed_value, design]

def checkBound (m q L d : Nat) := passBound m q L + seedBound m q L d + 1

theorem check_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (check F d k i r t).steps ≤ checkBound m q L d :=
  Nat.add_le_add_right (Nat.add_le_add (pass_steps F d k t len views)
    (checkSeed_steps F d k i t r len views)) 1

def program : Program (design F d k) where
  build := build F d
  test := check F d k
  build_value := build_value F d k
  test_value := check_value F d k

def cost (m q L d : Nat) := buildBound m q + checkBound m q L d

theorem program_bound : (program F d k).Within (cost m q L d) where
  build i r := (build_steps F d i r).trans (Nat.le_add_right _ _)
  test i r t len views := (check_steps F d k i r t len views).trans (Nat.le_add_left _ _)

end One

variable {m q L d : Nat → Nat}

def profiles (F : Tables m q L) (d : Nat → Nat) : Engine (choices F d) :=
  fun z k ↦ program (F z k) (d z) k

def price (m q L d : Nat → Nat) (z : Nat) := cost (m z) (q z) (L z) (d z)

theorem bounded (F : Tables m q L) (d : Nat → Nat) :
    Engine.Bounded (profiles F d) (price m q L d) :=
  fun z k _ ↦ program_bound (F z k) (d z) k

theorem build_poly (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ buildBound (m z) (q z)) :=
  let one := PolyBound.const 1
  ((fill_poly (pm.add one) (PolyBound.const 17)).add (fill_poly (pq.add one)
    (PolyBound.const 21))).add (PolyBound.const 8)

theorem price_poly (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pd : PolyBound d) :
    PolyBound (price m q L d) :=
  let charge := ((pass_poly pm pq pl).add (seed_poly pm pq pl pd)).add (PolyBound.const 1)
  (build_poly pm pq).add charge

theorem short (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) (pd : PolyBound d) :
    Short (fun z ↦ L z * pool m q d z) :=
  Short.mul pl.clog_two (Audit.pool_short pm pq pd)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing.Compile
