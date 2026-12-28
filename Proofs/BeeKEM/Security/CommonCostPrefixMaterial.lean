module

public import Proofs.BeeKEM.Security.CommonCostPrefixTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter

open Cost (Tick collect_steps scanBound)

variable {U : Type} {P : Suite} {m q h N : Nat}
    (a : Stock P m q h) (hh : 0 < h) (i : Slot q) (v : Epoch P m q h)

def randomness (l : Nat) (pk : P.PK) : Tick P.Coins :=
  let idx := Wide.Meter.find a.names i pk
  let slot := if hl : l-1 < h then (⟨l-1,hl⟩ : Fin h) else ⟨0,hh⟩
  ⟨(v.2.2 slot).2 idx.value,idx.steps+7⟩

theorem randomness_value (l : Nat) (pk : P.PK) :
    (randomness a hh i v l pk).value = (a.material hh i v).coins l pk := by
  simp only [randomness, Wide.Meter.find_value, Stock.material]
  split <;> rfl

theorem randomness_steps (l : Nat) (pk : P.PK) :
    (randomness a hh i v l pk).steps ≤ 7 * count m q h + 19 :=
  Nat.add_le_add_right (Wide.Meter.find_steps a.names i pk) 7

def encrypt (l : Nat) (x y : P.SK) (peers : List P.PK) : Tick (List (P.PK × P.CT)) :=
  Cost.collect (fun pk ↦
    let coin := randomness a hh i v l pk
    ⟨some (pk,P.enc (P.share pk x) y coin.value),coin.steps+5⟩) peers

theorem encrypt_value (l : Nat) (x y : P.SK) (peers : List P.PK) :
    (encrypt a hh i v l x y peers).value =
      peers.map fun pk ↦ (pk,P.enc (P.share pk x) y ((a.material hh i v).coins l pk)) := by
  simp [encrypt,Cost.collect_value,randomness_value]

theorem encrypt_steps (l : Nat) (x y : P.SK) {peers : List P.PK} (size : peers.length ≤ N) :
    (encrypt a hh i v l x y peers).steps ≤ scanBound N (7 * count m q h + 24) :=
  collect_steps size (fun pk _ ↦ Nat.add_le_add_right (randomness_steps a hh i v l pk) 5)

def rise (l : Nat) (side : Tree U P) (below : Batch.Pair P × Patch P) :
    Tick (Batch.Pair P × Patch P) :=
  let peers := prepend side []
  let row := a.material hh i v
  let next := row.pair l
  let targets := Version.targets (row.dummy l) peers.value
  let boxes := encrypt a hh i v l below.1.2 next.2 targets
  let version : Version P := ⟨next.1,below.1.1,boxes.value⟩
  ⟨(next,⟨below.2.personal,version::below.2.layers⟩),peers.steps + boxes.steps + 22⟩

theorem rise_value (l : Nat) (side : Tree U P) (below : Batch.Pair P × Patch P) :
    (rise a hh i v l side below).value =
      (a.material hh i v).up l side.resolve below := by
  simp only [rise,prepend_value,List.append_nil,encrypt_value,Material.up,Version.wrap]

def layerCost (N : Nat) := 7*N + 58

theorem rise_steps (l : Nat) {side : Tree U P} (perfect : side.Perfect)
    (below : Batch.Pair P × Patch P) :
    (rise a hh i v l side below).steps ≤ 2 ^ side.depth * layerCost (count m q h) := by
  have pos := Nat.pow_pos (by decide : 0 < 2) (n := side.depth)
  have first := prepend_steps perfect []
  have len : (Version.targets ((a.material hh i v).dummy l) (prepend side []).value).length ≤
      2 ^ side.depth := by
    rw [prepend_value,List.append_nil]
    exact Tree.target_count perfect _
  have next := encrypt_steps a hh i v l below.1.2 ((a.material hh i v).pair l).2 len
  simp only [rise,layerCost,scanBound,Nat.mul_add] at next ⊢
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter
