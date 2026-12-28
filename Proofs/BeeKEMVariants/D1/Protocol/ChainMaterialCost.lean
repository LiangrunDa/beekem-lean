module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialAttempt

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

namespace Local

variable {c : Book M} {h : Header (Fin M)}

variable {B : ℕ}

theorem same (B : ℕ) (src : Home.Origin tr q.val i b r e)
    (cmd : tr.cmd q = .inr (.deliver e.author (Home.address tr b e) x))
    (clean : Bare (Meta.causal tr b e)) :
    storage tr B (q.val+1) x = storage tr B q.val x := by
  have idx := src.index
  rw [← tr.old] at idx
  have hit := Material.hit tr cmd idx src
  rw [storage,carry,Material.append,storage]
  have emptyLoad : Material.rows (ChainMaterial.keep tr q x).toList = [] := by
    simp only [ChainMaterial.keep]
    split
    · split
      · rw [hit]
        change Material.load (Material.report tr q.val b e) ++ [] = []
        rw [(reply tr clean _).2,List.append_nil]
      rfl
    rfl
  rw [emptyLoad,List.foldl_nil]

structure Job (B : ℕ) (q : Fin Q) (x : Fin M) (h : Header (Fin M)) : Prop where
  bare : Bare h
  inputs : incoming tr q x = [.real h]
  dispatch : Fast (store tr q.val x) (store tr (q.val+1) x) h
  puts : Material.Puts tr q x [Material.number h.name]
  unchanged : storage tr B (q.val+1) x = storage tr B q.val x
  charges :
    let z := storage tr B (q.val+1) x
    let key := Material.number h.name
    Material.charge B z h = 0 ∧ z.t.watch key = ∅ ∧ Material.changes z [key] = 2 ∧
    z.t.debt (Material.marks (tr.idx q).state x) =
      z.t.debt (Material.marks (tr.base (q.val+1)).state x) ∧
    Material.used B z (Material.marks (tr.idx q).state x) =
      Material.used B z (Material.marks (tr.base (q.val+1)).state x)

theorem job (wide : 0 < B) (clean : Bare h) (only : incoming tr q x = [.real h])
    (put : Material.Puts tr q x [Material.number h.name])
    (stable : storage tr B (q.val+1) x = storage tr B q.val x) : Job tr B q x h := by
  have eq := before_change tr _ (resident_paid tr wide q x) put
  rw [← put.2,List.length_singleton] at eq
  refine ⟨clean,only,step tr clean only put,put,stable,?_⟩
  rw [stable]
  refine ⟨?_,eq.2.1 _ (List.mem_cons_self ..),eq.1,eq.2.2⟩
  unfold Bare at clean
  rw [Material.charge,clean]
  rfl

theorem posted (wide : 0 < B) (pub : tr.Posted b e) (clean : Bare (Meta.causal tr b e)) :
    Job tr B b e.author (Meta.causal tr b e) := by
  have deny : ∀ i, (tr.idx b).plan (tr.cmd b) ≠ .receive e.author i := by
    rw [Stage.Index.event_iff.mp pub]
    intro i bad
    contradiction
  exact job tr wide clean (sent tr pub) (Material.published tr pub)
    (by rw [storage,rollback tr deny]; rfl)

theorem arrived (wide : 0 < B) (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (src : Home.Origin tr q.val i b r e) (full : Home.Ordinary tr q x i)
    (cmd : tr.cmd q = .inr (.deliver e.author (Home.address tr b e) x))
    (clean : Bare (Meta.causal tr b e)) :
    Job tr B q x (Meta.causal tr b e) :=
  job tr wide clean (one tr hit full src) (Material.put_one tr hit src full)
    (same tr B src cmd clean)

theorem simple (pub : tr.Posted b e) (single : ¬forked tr b e)
    (paid : Job tr B q x (Meta.causal tr b e)) :
    let p : Meta.Item M := .real (Meta.causal tr b e)
    let d := store tr q.val x
    let reg := d.register p
    let ack := reg.state.release reg.slot
    reg.lines ≤ 8 ∧ ack.frames ≤ 3 ∧
    (d.dispatch p).frames ≤ 50 * Directory.wireBits p + 4 ∧
    (d.dispatch p).frames ≤ 300 * digits M b.val + 4 := by
  have few : (Meta.causal tr b e).refs.length ≤ 1 := (HotWire.bounds tr pub).2 single
  have words := address_bits tr pub single
  obtain ⟨_,_,_,_,lines,_,_,price,_,cost⟩ := paid.dispatch
  dsimp only
  omega

end Local

end Proofs.BeeKEM.Variants.C1.ChainMaterial
