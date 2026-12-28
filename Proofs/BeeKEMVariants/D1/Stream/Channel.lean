module

public import Proofs.BeeKEMVariants.D1.Operation.Correctness
public import Proofs.BeeKEMVariants.D1.Wire.WireCodec

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

abbrev ViewState (Q M : ℕ) := Stage.Public Q M Word Word

section Map
variable (S : Setup P bits) (W : Wire P) (z : ℕ)

def publicPart (s : Stage.Public Q M (P z).PK (Bits (bits z))) : ViewState Q M :=
  ⟨s.idx,fun i ↦ D1Wire.represent (W.pk z) List.ofFn (s.messages i)⟩

def wallet (xs : Held (P z).SK) : Held Word :=
  xs.map fun i ↦ (i.1, i.2.map (PPT.message S z))

def entry (e : Entry M (P z).PK (Bits (bits z))) : Entry M Word Word :=
  ⟨e.id,e.event,e.past,D1Wire.represent (W.pk z) List.ofFn e.patch⟩

def picture (v : Snapshot M (P z).PK (P z).SK (Bits (bits z))) :
    Snapshot M Word Word Word :=
  ⟨v.seen,v.count,v.history.map (entry W z),wallet S z v.held⟩

def responseWord : Reply M (P z).PK (P z).SK (Bits (bits z)) → Reply M Word Word Word
  | .ready => .ready
  | .denied => .denied
  | .created x => .created x
  | .delivered i => .delivered i
  | .published i e => .published i (entry W z e)
  | .snapshot v => .snapshot (picture S W z v)
  | .read a => .read (a.map List.ofFn)

theorem public_init (x : Fin M) :
    publicPart (bits := bits) W z (Stage.Public.init (Q := Q) x) = Stage.Public.init x := rfl

theorem snapshot_eq (s : Stage.Public Q M (P z).PK (Bits (bits z))) (x : Fin M)
    (xs : Held (P z).SK) :
    picture S W z (s.snapshot x xs) = (publicPart W z s).snapshot x (wallet S z xs) := by
  simp only [picture,Stage.Public.snapshot,List.map_map]
  rfl

theorem public_next (s : Stage.Public Q M (P z).PK (Bits (bits z)))
    (q : Fin Q) (a : Command M) (v : Patch (P z).PK (Bits (bits z))) :
    publicPart W z (s.next q a v) =
      (publicPart W z s).next q a (D1Wire.represent (W.pk z) List.ofFn v) := by
  simp only [publicPart,Stage.Public.next]
  congr 1
  funext i
  by_cases test : (s.idx.event a).isSome <;> by_cases eq : i = s.idx.state.hist.rank <;>
    simp [test,eq]

theorem reply_eq (s : Stage.Public Q M (P z).PK (Bits (bits z)))
    (a : Command M) (v : Patch (P z).PK (Bits (bits z))) (xs : Held (P z).SK)
    (d : Option (Bits (bits z))) :
    responseWord S W z (response s a v xs d) =
      response (publicPart W z s) a (D1Wire.represent (W.pk z) List.ofFn v)
        (wallet S z xs) (d.map List.ofFn) := by
  unfold response
  rw [show (publicPart W z s).idx = s.idx from rfl]
  cases s.idx.plan a with
  | expose x => exact congrArg Reply.snapshot (snapshot_eq S W z s x xs)
  | deny =>
    cases a with
    | inl => rfl
    | inr req => cases req <;> rfl
  | _ => rfl

end Map

end BeeKEMVariants.Dynamic.Stream
end
