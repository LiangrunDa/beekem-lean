module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialPrice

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

variable {r₀ : Request (Fin M)} {group auth : Word} {out : Work Word}

def serve (d : Depot M) (x : Fin M) (want : Name (Fin M))
    (authentic : Meta.Auth M) (group : Word) (k : Code Word) (sz : ℕ) (u : Word)
    (width : ℕ) (rows : List Permit.Row) : Option (Result M) := do
  let data ← Meta.unpack x authentic group k sz u
  let f ← Stamp.extract data.1
  attempt d x want data.1.header f width rows

def probe (q b : Fin Q) (e : Event (Fin M)) (x : Fin M) (authentic : Meta.Auth M)
    (group : Word) (k : Code Word) (u : Word) :=
  let f := Stamp.fields tr b e
  serve (storeAt tr q.val x) x f.name authentic group k (bits z) u
    (Home.cache tr q.val x).tally.size ((Stamp.visits x f).map (Home.rows tr q x))

theorem parsed (pub : tr.Posted b e) (frame : Meta.Publication (S := S) tr W b e k group auth out)
    (x : Fin M) (authentic : Meta.Auth M)
    (valid : authentic e.author (Meta.signed x (Meta.message tr W b e k group auth)) auth = true)
    (q : Fin Q) : probe tr q b e x authentic group k out.value = run tr q b e x := by
  simp only [probe,serve,frame.read x authentic valid,Option.bind_eq_bind,Option.bind_some,
    Meta.info,Stamp.extract_record tr pub]
  rfl

theorem price (frame : Meta.Publication (S := S) tr W b e k group auth out)
    (job : Charge tr q x (Meta.causal tr b e)) :
    let steps := ((storeAt tr q.val x).dispatch (.real (Meta.causal tr b e))).frames
    steps ≤ 50 * Meta.metadataBits tr.anchor (Meta.info tr b e k) + 4 ∧
    steps ≤ 50 * out.value.length + 4 := by
  let v := Meta.message tr W b e k group auth
  have le : Directory.wireBits (.real (Sig := Unit) (Meta.causal tr b e)) ≤
      Meta.metadataBits tr.anchor (Meta.info tr b e k) :=
    Directory.Wire.metadata tr.anchor v
  have len : Directory.wireBits (.real (Sig := Unit) (Meta.causal tr b e)) ≤ out.value.length := by
    rw [frame.encoded]
    exact Directory.Wire.packet_bits tr.anchor v
  exact ⟨job.steps.2.2.trans (by omega),job.steps.2.2.trans (by omega)⟩

theorem probe_iff (all : Direct tr q.val) (src : Home.Origin tr q.val i b r₀ e)
    (frame : Meta.Publication (S := S) tr W b e k group auth out)
    (x : Fin M) (authentic : Meta.Auth M)
    (valid : authentic e.author (Meta.signed x (Meta.message tr W b e k group auth)) auth = true) :
    (probe tr q b e x authentic group k out.value).isSome = true ↔ Home.Ordinary tr q x i := by
  have sent : tr.Posted b e := Stage.Index.event_iff.mpr src.actual
  rw [parsed tr sent frame x authentic valid q]
  exact selected tr all src x

end Proofs.BeeKEM.Variants.C1.ChainMaterial
