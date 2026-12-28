module

public import Proofs.BeeKEM.Security.CostRepeatScan

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat

open Live IdealSecret
open _root_.Proofs.BeeKEM.Security.Live.Repeated

variable {P : Suite} {q n : Nat} (side : Draw P q) (u : Bool) (i : Slot q)
    (vs : Fin 2 → Version P) (a : Bool)

def read (r : Repeated.Entry q) : Tick P.PK :=
  if a = u then ⟨if r = i.succ then (vs 0).focus else key side a r, 5⟩
  else if r.val < i.val + 1 then
    let b := Pool.lookup r.val (vs 0).boxes
    ⟨(b.value.map Prod.fst).getD (vs 0).focus, b.steps + 6⟩
  else ⟨key side a r, 5⟩

theorem read_value (r : Repeated.Entry q) :
    (read side u i vs a r).value = readKeys u i side vs a r := by
  simp only [read, readKeys, readPeer]
  split_ifs <;> simp only [Pool.lookup_value]

def readBound (q : Nat) := 2 * (q + 2) + 6

theorem read_steps (r : Repeated.Entry q) : (read side u i vs a r).steps ≤ readBound q := by
  have small : 5 ≤ readBound q := by unfold readBound; omega
  rw [read]
  split
  · exact small
  · split
    · exact Nat.add_le_add_right ((Pool.lookup_steps _ _).trans
        (Nat.mul_le_mul_left 2 r.isLt)) 6
    · exact small

def keys := Path.table (read side u i vs a)

theorem keys_value : (keys side u i vs a).value = readKeys u i side vs a := by
  rw [keys, Path.table_value]
  exact funext (read_value side u i vs a)

def keysBound (q : Nat) := (q + 2) * (readBound q + 3) + 2

theorem keys_steps : (keys side u i vs a).steps ≤ keysBound q :=
  Path.table_steps (read_steps side u i vs a)

variable (j : Slot q)

def pick : Option (Earlier j) → Tick (Patch P)
  | none => ⟨⟨(vs 0).focus, [vs 1, vs 0]⟩, 5⟩
  | some r =>
    let b := Pool.lookup r.val (vs 0).boxes
    ⟨⟨(vs 0).focus, [vs 1, {vs 0 with boxes := b.value.toList}]⟩, b.steps + 7⟩

theorem pick_value (pool : Earlier j → P.PK) (pk : P.PK) :
    (pick vs j (locateKey pool pk).value).value = target pool vs pk := by
  rw [locateKey_value, Repeated.target]
  split
  · simp only [pick, Pool.lookup_value, Batch.Pool.one]
  · rfl

theorem pick_steps (addr : Option (Earlier j)) :
    (pick vs j addr).steps ≤ 2 * (q+1) + 7 := by
  cases addr with
  | none => exact (show 5 ≤ _ from by omega)
  | some r =>
    exact Nat.add_le_add_right ((Pool.lookup_steps _ _).trans (Nat.mul_le_mul_left 2
      (r.isLt.trans_le j.isLt))) 7

def sendOther (pk leaf : P.PK) (addr : Option (Earlier j)) : Patch P :=
  let r := (book side a).2 j
  let prior := (addr.map (fun l ↦ ((book side (!a)).1 (early j l)).2)).getD ((book side (!a)).1 0).2
  let d := if a ≠ u ∧ j < i then P.share leaf prior else P.share pk ((book side a).1 j.succ).2
  let coin := (addr.map r.2.1).getD (r.2.2.2 0)
  ⟨leaf, [topBox r, ⟨r.2.2.1.1.1, leaf, [(pk, P.enc d r.2.2.1.1.2 coin)]⟩]⟩

theorem sendOther_value (pool : Earlier j → P.PK) (pk leaf : P.PK) :
    sendOther side u i a j pk leaf (locateKey pool pk).value =
      packet leaf ((book side a).2 j) pool pk (sessionKey side u i a j pool pk leaf) := by
  simp only [sendOther, locateKey_byKey, packet, sessionKey, earlierSecret, lower]

def patch (pk : P.PK) : Tick (Patch P) :=
  let own := keys side u i vs a
  let reg := keys side u i vs (!a)
  let pool := prefixOf (P := P) reg.value j
  let addr := locateKey pool pk
  let out := if a = u ∧ j = i then pick vs j addr.value
    else ⟨sendOther side u i a j pk (own.value j.succ) addr.value, 32⟩
  ⟨out.value, own.steps + reg.steps + addr.steps + out.steps + 7⟩

theorem patch_value (pk : P.PK) :
    (patch side u i vs a j pk).value = simulate side u i vs a j pk := by
  simp only [patch, keys_value, simulate]
  split
  · exact pick_value _ _ _ _
  · exact sendOther_value _ _ _ _ _ _ _ _

def patchBound (q : Nat) :=
  keysBound q + keysBound q + (7 * (q+1) + 5) + (2 * (q+1) + 32) + 7

theorem patch_steps (pk : P.PK) :
    (patch side u i vs a j pk).steps ≤ patchBound q := by
  simp only [patch, patchBound]
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (keys_steps _ _ _ _ _) (keys_steps _ _ _ _ _)) ?_) ?_) _
  · exact (locateKey_steps _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 7 j.isLt) 5)
  · split
    · exact (pick_steps _ _ _).trans (by omega)
    · exact (show 32 ≤ _ from by omega)

theorem patch_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ patchBound (q z)) :=
  let two := hq.add (PolyBound.const 2)
  let one := hq.add (PolyBound.const 1)
  let readWork := ((PolyBound.const 2).mul two).add (PolyBound.const 6)
  let keyWork := (two.mul (readWork.add (PolyBound.const 3))).add (PolyBound.const 2)
  (((keyWork.add keyWork).add
    (((PolyBound.const 7).mul one).add (PolyBound.const 5))).add
      (((PolyBound.const 2).mul one).add (PolyBound.const 32))).add (PolyBound.const 7)

end Proofs.BeeKEM.Security.Cost.Repeat
