module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialDecision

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

variable {B : ℕ} {group : Word} {main aux : Meta.Tags M}

structure Invoice (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word)
    (group : Word) (main : Meta.Tags M) (b : Fin Q) (e : Event (Fin M))
    (q : Fin Q) (x : Fin M) : Prop where
  issue : HotWire.Published p tr X k group main b e
  approved : Charge tr q x (Meta.causal tr b e)
  direct : ¬ forked tr b e
  noSegment : ∀ l, Material.response tr l b e = [] ∧ Material.load (Material.report tr l b e) = []
  steps :
    let frames := ((storeAt tr q.val x).dispatch (.real (Meta.causal tr b e))).frames
    let out := Meta.submit p tr X b e k group (Meta.tagAt tr main b e)
    frames ≤ 300 * digits M b.val + 4 ∧
    frames ≤ 50 * Meta.metadataBits tr.anchor (Meta.info tr b e k) + 4 ∧
    frames ≤ 50 * out.value.length + 4

theorem invoice (pub : tr.Posted b e) (sent : HotWire.Published p tr X k group main b e)
    (single : ¬forked tr b e) (job : Charge tr q x (Meta.causal tr b e)) :
    Invoice p tr X k group main b e q x :=
  ⟨sent,job,single,reply tr (bare tr single),ticks tr pub single job,price tr sent.sent.frame job⟩

def Ordinary (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word)
    (group : Word) (main : Meta.Tags M) (q : Fin Q) (x : Fin M) (i : ℕ) : Prop :=
  ∃ b u e c, Home.Origin tr q.val i b u e ∧
    Stamp.Receiver tr q x i (Stamp.fields tr b e) false ∧
    Invoice p tr X k group main b e q x ∧
    Home.cache tr (q.val+1) = Function.update (Home.cache tr q.val) x
      (Permit.write (Home.cache tr q.val x) c) ∧
    let auth := Meta.tagAt tr main b e
    let out := Meta.submit p tr X b e k group auth
    let steps := ((storeAt tr q.val x).dispatch (.real (Meta.causal tr b e))).frames
    ∀ authentic : Meta.Auth M,
      authentic e.author (Meta.signed x (Meta.message tr W b e k group auth)) auth = true →
      probe tr q b e x authentic group k out.value =
        some ⟨storeAt tr (q.val+1) x,⟨true,true⟩,some c,steps⟩

theorem ordinary (base : HotWire.Prefix p tr X k n group main aux)
    (line : Chain tr n) (last : n ≤ Q) (lt : q.val < n)
    (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) (full : Home.Ordinary tr q x i) :
    Ordinary p tr X k group main q x i := by
  obtain ⟨b,u,e,c,src,recv,job,done,change⟩ := success tr line last lt hit full
  have pub : tr.Posted b e := Stage.Index.event_iff.mpr src.actual
  have sent := base.send b (src.before.trans lt) _ pub
  have one := serial tr line (src.before.trans lt) last e
  refine ⟨b,u,e,c,src,recv,invoice p tr pub sent one job,change,?_⟩
  dsimp only
  intro authentic valid
  rw [parsed tr pub sent.sent.frame x authentic valid q]
  exact done

def Delivery (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word)
    (group : Word) (main : Meta.Tags M) (q : Fin Q) (a : Fin M) (j : ℕ) (x : Fin M) : Prop :=
  match (tr.idx q).state.index a j with
  | none => HotWire.Refused tr q ∧ storeAt tr (q.val+1) x = storeAt tr q.val x
  | some i => ∃ b u e,
      Home.Origin tr q.val i b u e ∧ (a,j) = (e.author,Home.address tr b e) ∧
      HotWire.Published p tr X k group main b e ∧
      let auth := Meta.tagAt tr main b e
      let out := Meta.submit p tr X b e k group auth
      ∀ authentic : Meta.Auth M,
        authentic e.author (Meta.signed x (Meta.message tr W b e k group auth)) auth = true →
        let y := probe tr q b e x authentic group k out.value
        (y.isSome = true ↔ Home.Ordinary tr q x i) ∧ Outcome tr q b x i e y

theorem delivery {j : ℕ} (base : HotWire.Prefix p tr X k n group main aux)
    (line : Chain tr n) (last : n ≤ Q) (lt : q.val < n)
    (cmd : tr.cmd q = .inr (.deliver a j x)) :
    Delivery p tr X k group main q a j x := by
  unfold Delivery
  cases idx : (tr.idx q).state.index a j with
  | none =>
    have no := HotWire.unknown tr cmd idx
    exact ⟨no,skipped tr no.1 x⟩
  | some i =>
    obtain ⟨b,u,e,src,eq⟩ := Home.at_index tr idx
    have pub : tr.Posted b e := Stage.Index.event_iff.mpr src.actual
    have sent := base.send b (src.before.trans lt) e pub
    refine ⟨b,u,e,src,eq,sent,?_⟩
    dsimp only
    intro authentic valid
    have all := direct tr (back tr line lt.le last) q.isLt.le
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [parsed tr pub sent.sent.frame x authentic valid q]
    exact ⟨selected tr all src x,exact_run tr line last lt src cmd⟩

end Proofs.BeeKEM.Variants.C1.ChainMaterial
