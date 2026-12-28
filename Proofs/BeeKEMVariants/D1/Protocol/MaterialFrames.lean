module

public import Proofs.BeeKEMVariants.D1.Protocol.MaterialFlow

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open BeeKEMVariants Security Head.LocalName
open Head.Relay
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M z : ℕ} {q b : Fin Q} {a x : Fin M} {e : Event (Fin M)} {i n : ℕ}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

open BeeKEMVariants.Dynamic.Directory (wireBits)
open BeeKEMVariants.Dynamic.Directory.Archive (charged)

theorem relations (ps : List (Note (Fin M) Unit)) :
    ps.length + (names ps).length ≤ charged (ps.map Packet.aux) := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have one := Directory.Archive.refs_le (Packet.aux p)
    rw [Packet.refs,List.length_map] at one
    have le : (p.body.filterMap Sum.getLeft?).length ≤ p.body.length :=
      List.length_filterMap_le ..
    rw [List.length_cons,names,List.flatMap_cons,List.length_append,List.map_cons,
      charged,List.map_cons,List.sum_cons]
    unfold charged names at ih
    omega

def volume (x : Fin M) (vs : List (Meta.Frame (Fin M))) :=
  (vs.map fun v ↦ Meta.metadataBits x v.info).sum

theorem measured (x : Fin M) (vs : List (Meta.Frame (Fin M))) :
    charged (vs.map Meta.cachePacket) ≤ volume x vs ∧
    volume x vs ≤ ((vs.map (Meta.encode x)).map List.length).sum := by
  induction vs with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons v vs ih =>
    simp only [charged,volume,List.map_cons,List.sum_cons]
    exact ⟨Nat.add_le_add (Directory.Wire.metadata x v) ih.1,Nat.add_le_add
      (by rw [Meta.length_exact]; omega) ih.2⟩
def Budget (W : Wire P) (n : ℕ) (k : Code Word) (group : Word) (main aux : Meta.Tags M)
    (ps : List (Meta.Item M)) : Prop :=
  ∃ vs : List (Meta.Frame (Fin M)),
    vs.map Meta.cachePacket = ps ∧ (∀ v ∈ vs, Meta.Produced tr W n k group main aux v) ∧
    ∀ x, charged ps ≤ volume x vs ∧
      volume x vs ≤ ((vs.map (Meta.encode x)).map List.length).sum ∧
      ∀ authentic : Meta.Auth M,
        (∀ v ∈ vs, authentic v.info.header.name.1 (Meta.signed x v) v.auth = true) →
        Meta.intake x authentic group (vs.map (Meta.encode x)) = some ps

theorem budget {group : Word} {main aux : Meta.Tags M} {ps : List (Meta.Item M)}
    (frames : HotWire.Frames tr W n k group main aux ps) :
    Budget tr W n k group main aux ps := by
  obtain ⟨vs,rfl,made,verify⟩ := frames
  exact ⟨vs,rfl,made,fun x ↦ ⟨(measured x vs).1,(measured x vs).2,verify x⟩⟩
variable {B : ℕ} {group auth : Word} {out : Work Word}
    {xs : List (Meta.Item M)} {db : Cache (Fin M)} {want : Name (Fin M)}

def evaluate (B : ℕ) (q : Fin Q) (x : Fin M) (authentic : Meta.Auth M)
    (group : Word) (k : Code Word) (out : Work Word) (want : Name (Fin M))
    (xs : List (Meta.Item M)) (db : Cache (Fin M)) :=
  let seen := D1Paid.received (tr.base q.val).state x
  let zt := machine tr B (q.val+1) x
  HotWire.intake x authentic group k (bits z) out.value want
    (D1Paid.done seen) (press B zt seen) (HotWire.join db (HotWire.prepared tr q.val x xs).values)

def Decoded (W : Wire P) (B : ℕ) (q b : Fin Q) (e : Event (Fin M)) (x : Fin M)
    (k : Code Word) (group auth : Word) (out : Work Word) (want : Name (Fin M))
    (xs : List (Meta.Item M)) (db : Cache (Fin M)) : Prop :=
  ∀ authentic : Meta.Auth M,
    authentic e.author (Meta.signed x (Meta.message tr W b e k group auth)) auth = true →
    let result := evaluate tr B q x authentic group k out want xs db
    result = some (Stamp.fields tr b e,HotWire.cells tr q.val b e x xs db) ∧
    result.map (HotWire.dispatch x (Home.cache tr q.val x).pending) =
      some (HotWire.stage tr q b e x xs db)
theorem decoded (pub : tr.Posted b e) (facts : Bill tr B q b e x xs db)
    (frame : Meta.Publication (S := S) tr W b e k group auth out)
    (name : want = (e.author,Home.address tr b e)) :
    Decoded tr W B q b e x k group auth out want xs db := by
  intro authentic valid
  dsimp only
  have yes : evaluate tr B q x authentic group k out want xs db =
      some (Stamp.fields tr b e,HotWire.cells tr q.val b e x xs db) := by
    have done : (Stamp.fields tr b e).name = want := name.symm
    simp only [evaluate,HotWire.intake,frame.read x authentic valid,Option.bind_eq_bind,
      Option.bind_some,Meta.info,Stamp.extract_record tr pub,done,ite_true]
    rw [Meta.record,facts.hot]
  rw [yes]
  exact ⟨rfl,rfl⟩
end Proofs.BeeKEM.Variants.C1.Material
