module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialTransfer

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

def Delivery (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word) (B : ℕ)
    (group : Word) (main : Meta.Tags M) (q : Fin Q) (a : Fin M) (j : ℕ) (x : Fin M) : Prop :=
  match (tr.idx q).state.index a j with
  | none => HotWire.Refused tr q ∧ store tr (q.val+1) x = store tr q.val x
  | some i => ∃ b u e,
      Home.Origin tr q.val i b u e ∧ (a,j) = (e.author,Home.address tr b e) ∧
      HotWire.Published p tr X k group main b e ∧
      (∀ cache,
        let seen := D1Paid.received (tr.base q.val).state x
        let read (rs : List (Material.Report M)) :=
          HotWire.indexed (Meta.causal tr b e) (D1Paid.done seen)
            (Material.press B (Material.device B rs) seen) cache
        read (trial tr q.val x b e) = read (Material.bundle tr q.val x b e)) ∧
      (Bare (Meta.causal tr b e) → Home.Ordinary tr q x i →
        (tr.idx q).plan (tr.cmd q) = .receive x i →
        Ordinary p tr X k B group main q b x i e) ∧
      let auth := Meta.tagAt tr main b e
      let out := Meta.submit p tr X b e k group auth
      ∀ authentic : Meta.Auth M,
        authentic e.author (Meta.signed x (Meta.message tr W b e k group auth)) auth = true →
        let y := probe tr q b e x authentic group k out.value
        (y.isSome = true ↔ Bare (Meta.causal tr b e) ∧ Home.Ordinary tr q x i) ∧
        Outcome tr q b x i e y

theorem delivery (wide : 0 < B) (base : HotWire.Prefix p tr X k n group main aux)
    (lt : q.val < n) (cmd : tr.cmd q = .inr (.deliver a j x)) :
    Delivery p tr X k B group main q a j x := by
  unfold Delivery
  cases idx : (tr.idx q).state.index a j with
  | none =>
    have no := HotWire.unknown tr cmd idx
    exact ⟨no,skipped tr no.1 x⟩
  | some i =>
    obtain ⟨b,u,e,src,eq⟩ := Home.at_index tr idx
    have pub : tr.Posted b e := Stage.Index.event_iff.mpr src.actual
    have sent := base.send b (src.before.trans lt) e pub
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨b,u,e,src,rfl,sent,preview tr wide pub src.before q.isLt.le x,
      fun clean full hit ↦ ordinary p tr wide src sent cmd hit full clean,?_⟩
    dsimp only
    intro authentic valid
    rw [parsed tr pub sent.sent.frame x authentic valid q]
    exact ⟨selected tr src x,exact_run tr src cmd⟩

theorem received (wide : 0 < B) (base : HotWire.Prefix p tr X k n group main aux)
    (lt : q.val < n) (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (full : Home.Ordinary tr q x i) :
    ∃ b u e, Home.Origin tr q.val i b u e ∧
      tr.cmd q = .inr (.deliver e.author (Home.address tr b e) x) ∧
      (Bare (Meta.causal tr b e) → Ordinary p tr X k B group main q b x i e) ∧
      (¬forked tr b e → Ordinary p tr X k B group main q b x i e) := by
  obtain ⟨b,u,e,src,cmd,_⟩ := Home.receive_source tr hit
  have pub := Stage.Index.event_iff.mpr src.actual
  have sent := base.send b (src.before.trans lt) e pub
  have make := ordinary p tr wide src sent cmd hit full
  exact ⟨b,u,e,src,cmd,make,fun single ↦ make (bare tr single)⟩

end Local

end Proofs.BeeKEM.Variants.C1.ChainMaterial
