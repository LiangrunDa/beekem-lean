module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialCheck

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

structure Result (M : ℕ) where
  state : Depot M
  flags : D1Paid.Flags
  change : Option (Permit.Change (Fin M))
  frames : ℕ

def attempt (d : Depot M) (x : Fin M) (want : Name (Fin M))
    (h : Header (Fin M)) (f : Stamp.Fields (Fin M)) (width : ℕ) (rows : List Permit.Row) :
    Option (Result M) :=
  if h.refs.filterMap Sum.getRight? = [] ∧ f.name = want then
    let reg := d.register (.real h)
    let ack := reg.state.release reg.slot
    if ack.success then
      let move := Stamp.receive x want f reg.saved.ready width rows
      let after := if move.isSome then ack.state else d
      some ⟨after,⟨true,true⟩,move,reg.frames+ack.frames+1⟩
    else none
  else none

def run (q b : Fin Q) (e : Event (Fin M)) (x : Fin M) :=
  let f := Stamp.fields tr b e
  attempt (storeAt tr q.val x) x f.name (Meta.causal tr b e) f
    (Home.cache tr q.val x).tally.size ((Stamp.visits x f).map (Home.rows tr q x))
theorem selected (all : Direct tr q.val) (src : Home.Origin tr q.val i b r e) (x : Fin M) :
    (run tr q b e x).isSome = true ↔ Home.Ordinary tr q x i := by
  have pub : tr.Posted b e := Stage.Index.event_iff.mpr src.actual
  have clean := all b src.before e pub
  rw [← matched tr all src x]
  unfold Bare at clean
  simp only [run,attempt,clean,and_self,ite_true,Directory.Depot.dispatch]
  split <;> simp [*]

theorem result (all : Direct tr q.val) (src : Home.Origin tr q.val i b r e)
    (full : Home.Ordinary tr q x i) :
    let h := Meta.causal tr b e
    let d := storeAt tr q.val x
    let change := Material.ordinary tr q b e x
    run tr q b e x = some ⟨if change.isSome then (d.dispatch (.real h)).state else d,
      D1Paid.checks (tr.idx q).state x i,change,(d.dispatch (.real h)).frames⟩ := by
  have pub := Stage.Index.event_iff.mpr src.actual
  have clean := all b src.before e pub
  have mark := (check_exact tr all src x).1
  have ready := (matched tr all src x).mpr full
  unfold Bare at clean
  simp only [Directory.Depot.dispatch] at ready
  simp only [run,attempt,clean,and_self,ite_true,ready,mark,paid tr full]
  rfl
structure Charge (q : Fin Q) (x : Fin M) (h : Header (Fin M)) : Prop where
  single : h.refs.length ≤ 1
  inputs : incoming tr q x = [.real h]
  receipt : Fast (storeAt tr q.val x) (storeAt tr (q.val+1) x) h
  steps : let d := storeAt tr q.val x
          let reg := d.register (.real h)
          let ack := reg.state.release reg.slot
          reg.lines ≤ 8 ∧ ack.frames ≤ 3 ∧
          (d.dispatch (.real h)).frames ≤ 50 * Directory.wireBits (.real (Sig := Unit) h) + 4
  closed : ∀ B, (Material.machine tr B (q.val+1) x).t.watch (Material.number h.name) = ∅ ∧
    Material.changes (Material.machine tr B (q.val+1) x) [Material.number h.name] = 2
  change : Material.Puts tr q x [Material.number h.name]

theorem charge (line : Chain tr n) (last : n ≤ Q) (lt : q.val < n)
    {h : Header (Fin M)} (few : h.refs.length ≤ 1) (only : incoming tr q x = [.real h])
    (put : Material.Puts tr q x [Material.number h.name]) : Charge tr q x h := by
  refine ⟨few,only,step tr line last lt only,simple tr line last lt only few,?_,put⟩
  intro B
  rw [(capacity tr (direct tr (back tr line lt last) q.isLt) q.isLt B x).2]
  exact ⟨rfl,rfl⟩
end Proofs.BeeKEM.Variants.C1.ChainMaterial
