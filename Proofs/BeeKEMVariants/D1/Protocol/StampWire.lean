module

public import Proofs.BeeKEMVariants.D1.Protocol.StampRoute

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Stamp

open BeeKEMVariants Security
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M z : ℕ} {q b : Fin Q} {a x : Fin M} {e : Event (Fin M)} {i n : ℕ}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

def project (x : Fin M) (authentic : Meta.Auth M) (group : Word) (k : Code Word)
    (sz : ℕ) (u : Word) : Option (Fields (Fin M)) :=
  (Meta.unpack x authentic group k sz u).bind fun v ↦ extract v.1

theorem project_aux (x : Fin M) (authentic : Meta.Auth M) (group : Word) (k : Code Word)
    (sz : ℕ) (s : Ledger.State (Fin M)) (h : Head.Note (Fin M) Unit) (auth : Word)
    (ok : authentic h.signer (Meta.signed x (Meta.attach s h group auth)) auth = true) :
    project x authentic group k sz (Meta.encode x (Meta.attach s h group auth)) = none := by
  rw [project, Meta.unpack_attach x authentic group k sz s h auth ok]
  rfl

structure Broadcast (W : Wire P) (q : Fin Q) (e : Event (Fin M)) (k : Code Word)
    (group auth : Word) (out : Work Word) : Prop where
  frame : Meta.Publication (S := S) tr W q e k group auth out
  send : ∃ u, Sender tr q u (fields tr q e)
  read : ∀ y (authentic : Meta.Auth M),
    authentic e.author (Meta.signed y (Meta.message tr W q e k group auth)) auth = true →
    project y authentic group k (bits z) out.value = some (fields tr q e)
  eligibility : (fields tr q e).packet = Home.issued tr q e

theorem broadcast (pub : tr.Posted q e) {group auth : Word} {out : Work Word}
    (frame : Meta.Publication (S := S) tr W q e k group auth out) :
    Broadcast (S := S) tr W q e k group auth out := by
  refine ⟨frame,published tr pub,?_,packet tr q e⟩
  intro y authentic ok
  rw [project,frame.read y authentic ok]
  exact extract_record tr pub _

theorem submit (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q e)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (group auth : Word) :
    Broadcast (S := S) tr W q e k group auth (Meta.submit p tr X q e k group auth) :=
  broadcast tr pub (Meta.deliver p tr ordinary honest pub raw ok group auth)

def fromMessage (x : Fin M) (authentic : Meta.Auth M) (group : Word) (k : Code Word)
    (sz : ℕ) (u : Word) (name : Head.LocalName.Name (Fin M)) (done : Bool)
    (width : ℕ) (args : List Permit.Row) : Option (Option (Permit.Change (Fin M))) :=
  (project x authentic group k sz u).map fun f ↦ receive x name f done width args

theorem actual (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (full : Home.Ordinary tr q x i) (group auth : Word) :
    ∃ b u ev, Home.Origin tr q.val i b u ev ∧
      let out := Meta.submit p tr X b ev k group auth
      let f := fields tr b ev
      Broadcast (S := S) tr W b ev k group auth out ∧
      Receiver tr q x i f false ∧
      ∀ authentic : Meta.Auth M,
        authentic ev.author (Meta.signed x (Meta.message tr W b ev k group auth)) auth = true →
        ∃ d, fromMessage x authentic group k (bits z) out.value f.name false
            (Home.cache tr q.val x).tally.size ((visits x f).map (Home.rows tr q x)) =
              some (some d) ∧
          Home.cache tr (q.val+1) = Function.update (Home.cache tr q.val) x
            (Permit.write (Home.cache tr q.val x) d) := by
  obtain ⟨b,u,ev,src,_,recv,d,yes,after⟩ := accepted tr hit full
  have pub : tr.Posted b ev := Index.event_iff.mpr src.actual
  have bc := submit p tr ordinary honest pub raw ok group auth
  refine ⟨b,u,ev,src,bc,recv,?_⟩
  intro authentic valid
  refine ⟨d,?_,after⟩
  rw [fromMessage,bc.read x authentic valid,Option.map_some,yes]

end Proofs.BeeKEM.Variants.C1.Stamp
