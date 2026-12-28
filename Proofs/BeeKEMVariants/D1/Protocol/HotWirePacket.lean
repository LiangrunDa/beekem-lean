module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWireArchive

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open BeeKEMVariants Security Head.LocalName
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M z : ℕ} {q b : Fin Q} {a x : Fin M} {e : Event (Fin M)} {i n : ℕ}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

def intake (x : Fin M) (authentic : Meta.Auth M) (group : Word) (k : Code Word)
    (sz : ℕ) (u : Word) (want : Name (Fin M)) (seen : Name (Fin M) → Bool)
    (settled : Fin M → ℕ → Bool) (cached : Ptr (Fin M) → Option Bool) :
    Option (Stamp.Fields (Fin M) × List Cell) := do
  let (info,_,_) ← Meta.unpack x authentic group k sz u
  let f ← Stamp.extract info
  if f.name = want then
    some (f,indexed info.header seen settled cached)
  else none

def dispatch (x : Fin M) (pending : Bool) (triple : Stamp.Fields (Fin M) × List Cell) :=
  mode x triple.1 pending (inspect triple.2)

def fetch (n : ℕ) (x : Fin M) (authentic : Meta.Auth M)
    (group : Word) (k : Code Word) (out : Work Word) (want : Name (Fin M))
    (xs : List (Meta.Item M)) (db : Cache (Fin M)) :=
  intake x authentic group k (bits z) out.value want
    (D1Paid.done (D1Paid.received (tr.base n).state x))
    (balance (archive tr n) (D1Paid.received (tr.base n).state x))
    (join db (prepared tr n x xs).values)

variable {group auth : Word} {out : Work Word}
    {xs : List (Meta.Item M)} {db : Cache (Fin M)} {want : Name (Fin M)}

def Decoded (W : Wire P) (q b : Fin Q) (e : Event (Fin M)) (x : Fin M)
    (k : Code Word) (group auth : Word) (out : Work Word) (want : Name (Fin M))
    (xs : List (Meta.Item M)) (db : Cache (Fin M)) : Prop :=
  ∀ authentic : Meta.Auth M,
    authentic e.author (Meta.signed x (Meta.message tr W b e k group auth)) auth = true →
    let result := fetch tr q.val x authentic group k out want xs db
    result = some (Stamp.fields tr b e,cells tr q.val b e x xs db) ∧
    result.map (dispatch x (Home.cache tr q.val x).pending) = some (stage tr q b e x xs db)

theorem decoded (pub : tr.Posted b e) (prior : b.val < q.val) (sup : Supply tr q.val b e xs db)
    (frame : Meta.Publication (S := S) tr W b e k group auth out)
    (name : want = (e.author,Home.address tr b e)) :
    Decoded tr W q b e x k group auth out want xs db := by
  intro authentic valid
  dsimp only
  have yes : fetch tr q.val x authentic group k out want xs db =
      some (Stamp.fields tr b e,cells tr q.val b e x xs db) := by
    have done : (Stamp.fields tr b e).name = want := name.symm
    simp only [fetch,intake,frame.read x authentic valid,Option.bind_eq_bind,Option.bind_some,
      Meta.info,Stamp.extract_record tr pub,done,ite_true]
    rw [Meta.record,indexed_eq tr pub prior.le q.isLt.le x,use_prepared tr sup x]
  rw [yes]
  exact ⟨rfl,rfl⟩
end Proofs.BeeKEM.Variants.C1.HotWire
