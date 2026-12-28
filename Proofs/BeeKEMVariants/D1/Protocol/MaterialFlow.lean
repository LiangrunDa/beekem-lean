module

public import Proofs.BeeKEMVariants.D1.Protocol.MaterialBilling

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open Security Head.LocalName
open Head.Relay
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

variable {B : ℕ} {xs : List (Meta.Item M)} {db : Cache (Fin M)}

def Writes (B : ℕ) (q : Fin Q) (x : Fin M) (keys : List ℕ) : Prop :=
  let z := machine tr B (q.val+1) x
  Puts tr q x keys ∧ changes z keys ≤ HotWire.committed tr q x * (2 + z.t.bank.cap)

theorem writes_of (wide : 0 < B) {keys : List ℕ} (h : Puts tr q x keys) :
    Writes tr B q x keys := ⟨h,costs tr wide _ q x h⟩

def ordinary (q b : Fin Q) (e : Event (Fin M)) (x : Fin M) :=
  let f := Stamp.fields tr b e
  Stamp.receive x f.name f (Stamp.mark tr q x f.name) (Home.cache tr q.val x).tally.size
    ((Stamp.visits x f).map (Home.rows tr q x))

def Flow (B : ℕ) (q b : Fin Q) (e : Event (Fin M)) (x : Fin M) (i : ℕ)
    (xs : List (Meta.Item M)) (db : Cache (Fin M)) : Prop :=
  match HotWire.stage tr q b e x xs db with
  | .wait => False
  | .ordinary =>
    (Stamp.visits x (Stamp.fields tr b e)).length = 3 ∧
    Writes tr B q x (if (ordinary tr q b e x).isSome
      then [number (Meta.causal tr b e).name] else [])
  | .reject =>
    HotWire.Refused tr q ∧ Writes tr B q x []
  | .merge =>
    let keys := (HotWire.missing tr q.val b e x xs).map number
    keys.length = (HotWire.records tr q b e x xs).length ∧ 2 ≤ keys.length ∧
    Writes tr B q x (if HotWire.trial tr q b e x i xs then keys else [])
theorem flow (wide : 0 < B) (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = some i)
    (src : Home.Origin tr q.val i b r e) (same : (a,j) = (e.author,Home.address tr b e))
    (sup : HotWire.Supply tr q.val b e xs db) :
    Flow tr B q b e x i xs db := by
  rw [Flow,HotWire.stage_eq tr src sup.path sup.ready]
  by_cases full : (tr.idx q).state.hist.dag.past i ⊆ (tr.idx q).state.hist.inbox x
  · rw [ite_eq_left full]
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have row := Stamp.receiver tr src cmd full (Stamp.mark_eq tr src x)
    have result : (tr.idx q).plan (tr.cmd q) = if (ordinary tr q b e x).isSome
        then .receive x i else .deny := row.2.2.1
    refine ⟨row.2.1,writes_of tr wide ?_⟩
    split
    · rename_i yes
      rw [ite_eq_left yes] at result
      exact put_one tr result src full
    rename_i no
    rw [ite_eq_right no] at result
    exact put_none tr (HotWire.refused tr result) x
  rw [ite_eq_right full]
  by_cases run : (HotWire.credit tr q x i && HotWire.requested tr q x i) = true
  · rw [ite_eq_left run]
    have go := HotWire.catchup tr src sup cmd idx full run
    have eq : ((HotWire.missing tr q.val b e x xs).map number).length =
        (HotWire.records tr q b e x xs).length := by
      simp only [List.length_map,HotWire.records,HotWire.ids]
    refine ⟨eq,go.several.trans eq.ge,writes_of tr wide ?_⟩
    split
    · rename_i yes
      have verdict := go.verdict
      rw [ite_eq_left yes] at verdict
      exact put_delta tr verdict src sup
    rename_i no
    exact put_none tr (go.keep (Bool.eq_false_iff.mpr no)) x
  rw [ite_eq_right run]
  have stop := HotWire.reject tr cmd idx full run
  exact ⟨stop,writes_of tr wide (put_none tr stop x)⟩
end Proofs.BeeKEM.Variants.C1.Material
