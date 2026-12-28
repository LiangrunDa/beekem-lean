module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialCost

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open BeeKEMVariants Security Head.LocalName
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M z : ℕ} {q b : Fin Q} {a x : Fin M} {e : Event (Fin M)} {i n : ℕ}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

namespace Local

variable {B j : ℕ} {u : Request (Fin M)} {group auth : Word} {out : Work Word}
    {main aux : Meta.Tags M}

def probe (q b : Fin Q) (e : Event (Fin M)) (x : Fin M) (authentic : Meta.Auth M)
    (group : Word) (k : Code Word) (u : Word) :=
  let f := Stamp.fields tr b e
  serve (store tr q.val x) x f.name authentic group k (bits z) u
    (Home.cache tr q.val x).tally.size ((Stamp.visits x f).map (Home.rows tr q x))

theorem parsed (pub : tr.Posted b e) (frame : Meta.Publication (S := S) tr W b e k group auth out)
    (x : Fin M) (authentic : Meta.Auth M)
    (valid : authentic e.author (Meta.signed x (Meta.message tr W b e k group auth)) auth = true)
    (q : Fin Q) : probe tr q b e x authentic group k out.value = run tr q b e x := by
  simp only [probe,serve,frame.read x authentic valid,Option.bind_eq_bind,Option.bind_some,
    Meta.info,Stamp.extract_record tr pub]
  rfl

structure Invoice (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word) (B : ℕ)
    (group : Word) (main : Meta.Tags M) (b : Fin Q) (e : Event (Fin M))
    (q : Fin Q) (x : Fin M) : Prop where
  issue : HotWire.Published p tr X k group main b e
  approved : Job tr B q x (Meta.causal tr b e)
  noSegment : ∀ l, Material.response tr l b e = [] ∧ Material.load (Material.report tr l b e) = []
  steps :
    let item : Meta.Item M := .real (Meta.causal tr b e)
    let d := store tr q.val x
    let reg := d.register item
    let ack := reg.state.release reg.slot
    let frames := (d.dispatch item).frames
    let out := Meta.submit p tr X b e k group (Meta.tagAt tr main b e)
    frames ≤ 50 * Meta.metadataBits tr.anchor (Meta.info tr b e k) +
      (Meta.causal tr b e).refs.length + 3 ∧
    frames ≤ 50 * out.value.length + (Meta.causal tr b e).refs.length + 3 ∧
    (¬forked tr b e →
      reg.lines ≤ 8 ∧ ack.frames ≤ 3 ∧ frames ≤ 50 * Directory.wireBits item + 4 ∧
      frames ≤ 300 * digits M b.val + 4)

theorem invoice (pub : tr.Posted b e) (sent : HotWire.Published p tr X k group main b e)
    (paid : Job tr B q x (Meta.causal tr b e)) : Invoice p tr X k B group main b e q x := by
  have frame := sent.sent.frame
  let v := Meta.message tr W b e k group (Meta.tagAt tr main b e)
  let u := Meta.submit p tr X b e k group (Meta.tagAt tr main b e)
  have le : Directory.wireBits (.real (Sig := Unit) (Meta.causal tr b e)) ≤
      Meta.metadataBits tr.anchor (Meta.info tr b e k) :=
    Directory.Wire.metadata tr.anchor v
  have len : Directory.wireBits (.real (Sig := Unit) (Meta.causal tr b e)) ≤ u.value.length := by
    unfold u
    rw [frame.encoded]
    exact Directory.Wire.packet_bits tr.anchor v
  obtain ⟨_,_,_,_,_,_,_,_,_,cost⟩ := paid.dispatch
  refine ⟨sent,paid,reply tr paid.bare,?_,?_,fun one ↦ simple tr pub one paid⟩
  · exact cost.trans (by omega)
  exact cost.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 50 len) _) _)

def Ordinary (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word) (B : ℕ)
    (group : Word) (main : Meta.Tags M) (q b : Fin Q) (x : Fin M) (i : ℕ)
    (e : Event (Fin M)) : Prop :=
  Invoice p tr X k B group main b e q x ∧
  Stamp.Receiver tr q x i (Stamp.fields tr b e) false ∧
  ∃ c, Home.cache tr (q.val+1) = Function.update (Home.cache tr q.val) x
      (Permit.write (Home.cache tr q.val x) c) ∧
    let auth := Meta.tagAt tr main b e
    let out := Meta.submit p tr X b e k group auth
    let steps := ((store tr q.val x).dispatch (.real (Meta.causal tr b e))).frames
    ∀ authentic : Meta.Auth M,
      authentic e.author (Meta.signed x (Meta.message tr W b e k group auth)) auth = true →
      probe tr q b e x authentic group k out.value =
        some ⟨store tr (q.val+1) x,⟨true,true⟩,some c,steps⟩

theorem ordinary (wide : 0 < B) (src : Home.Origin tr q.val i b u e)
    (sent : HotWire.Published p tr X k group main b e)
    (cmd : tr.cmd q = .inr (.deliver e.author (Home.address tr b e) x))
    (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (full : Home.Ordinary tr q x i) (clean : Bare (Meta.causal tr b e)) :
    Ordinary p tr X k B group main q b x i e := by
  have pub := Stage.Index.event_iff.mpr src.actual
  have job := arrived tr wide hit src full cmd clean
  obtain ⟨_,_,_,_,_,_,out⟩ := Home.receive_source tr hit
  have recv := Stamp.receiver tr src cmd full (decide_eq_false out).symm
  have detail := (Stamp.receiver tr src cmd full (Stamp.mark_eq tr src x)).2.2
  have how : (tr.idx q).plan (tr.cmd q) =
      (if (Material.ordinary tr q b e x).isSome then .receive x i else .deny) := detail.1
  have after : Home.cache tr (q.val+1) = (Material.ordinary tr q b e x).elim
      (Home.cache tr q.val) (fun c ↦ Function.update (Home.cache tr q.val) x
        (Permit.write (Home.cache tr q.val x) c)) := detail.2
  rw [hit] at how
  cases move : Material.ordinary tr q b e x with
  | none => rw [move] at how; contradiction
  | some c =>
    rw [move] at after
    refine ⟨invoice p tr pub sent job,recv,c,after,?_⟩
    dsimp only
    intro authentic verified
    have next := (stored tr q x).1
    rw [batch,job.inputs,List.map_cons,List.map_nil,keep clean] at next
    rw [parsed tr pub sent.sent.frame x authentic verified q,result tr clean src full,move,
      paid tr full,(dispatched next).2]
    rfl

end Local

end Proofs.BeeKEM.Variants.C1.ChainMaterial
