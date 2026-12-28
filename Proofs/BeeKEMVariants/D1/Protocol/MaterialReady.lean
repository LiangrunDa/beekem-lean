module

public import Proofs.BeeKEMVariants.D1.Protocol.MaterialDirectory

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open Security Head.LocalName
open Head.Relay
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

open BeeKEMVariants.Dynamic.Directory (Archive wireBits)

def paid (s : Archive M Unit) (xs : List (Meta.Item M))
    (h : Header (Fin M)) (db : Cache (Fin M)) : Prop :=
  ∃ copy,
    (s.applyAll xs).1 = some copy ∧ copy.Valid ∧ s.book.Extends copy.book ∧ copy.cache = db ∧
    (s.applyAll xs).2 ≤ 54*(xs.map wireBits).sum + 1 ∧
    let p : Meta.Item M := .real h
    let saved := copy.register p
    let release := saved.state.release saved.slot
    saved.saved.packet = p ∧ saved.frames ≤ 50*wireBits p ∧
    release.success = true ∧ release.frames ≤ h.refs.length + 2 ∧
    Directory.Archive.Reflects saved.state p release

def lookup (n : ℕ) (rs : List (Report M)) (xs : List (Meta.Item M))
    (h : Header (Fin M)) (db : Cache (Fin M)) : Prop :=
  let docs := packets rs
  let out := directory docs
  let empty := Directory.Archive.empty M Unit
  Confirmed tr n out.state docs ∧ Directory.Archive.Census empty docs out ∧
    (empty.newDocs docs).length = (docs.map Packet.id).toFinset.card ∧
    paid out.state xs h db
theorem ready {xs : List (Meta.Item M)} {db : Cache (Fin M)}
    (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q) (x : Fin M)
    (sup : HotWire.Supply tr n b e xs db) :
    lookup tr n (bundle tr n x b e) xs (Meta.causal tr b e) db := by
  let docs := packets (bundle tr n x b e)
  have source := signed tr pub prior bound x
  have ok := Directory.Archive.valid_empty M Unit
  have facts := Directory.Archive.census ok docs
  have law := consistent tr bound
  have need : Meta.pool tr n (.real (Meta.causal tr b e)) := by
    rw [← Meta.causal_stable tr pub prior bound]
    exact .main (D1Paid.issued_archive tr pub prior bound)
  have keep : Directory.Archive.Origin (Meta.pool tr n) (directory docs).state :=
    origin tr ok (Directory.Archive.origin_empty _) docs source
  obtain ⟨copy,finish,legal,orig,ext,eq,cost⟩ :=
    Directory.Archive.applyAll_spec sup.path facts.valid facts.cache keep law
  have reg := Directory.Archive.register_spec legal (.real (Meta.causal tr b e))
  have same := reg.actual orig need law
  have opened := Directory.Archive.release_spec reg.valid reg.saved
  rw [same] at opened
  have yes := opened.ready.mpr (by rw [reg.cache,eq]; exact sup.ready)
  refine ⟨confirmed tr bound docs source,facts,Directory.Archive.distinct _,copy,finish,
    legal,ext,eq,cost,same,reg.charge,yes,?_,opened⟩
  simpa only [Packet.refs,List.length_map] using opened.cost
end Proofs.BeeKEM.Variants.C1.Material
