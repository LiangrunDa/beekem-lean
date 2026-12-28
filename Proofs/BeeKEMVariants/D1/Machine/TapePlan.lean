module

public import Proofs.BeeKEMVariants.D1.Machine.TapeActual

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Tape

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT D1Wire D1Wire.Entropy

variable {d : Finset ℕ} {live : Bool} {n b : ℕ}

open Stage

structure Plan where
  live : Bool
  count : ℕ
  change : Option Change

def compact : Option Change → Meta.Edit Unit
  | none => .inr []
  | some c => .inl c

def Plan.run (p : Plan) (n b : ℕ) (u : ℕ → Bool) : Read Batch :=
  prepare n b p.live p.count (compact p.change) u

variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} (tr : Trace Q M α β γ A)

def current (idx : Stage.Index Q M) (q : Fin Q) (cmd : Command M)
    (a : Variants.C1.Event (Fin M)) : Plan :=
  ⟨a.row.isSome,(idx.work q cmd).n,
   (sourceVersion idx.book idx.state.hist a.author).map fun v ↦ action idx.state.hist v a⟩

theorem same_order (q : Fin Q) (a : Variants.C1.Event (Fin M)) :
    let p := current (tr.idx q) q (tr.cmd q) a
    Codec.ordered p.count (compact p.change) =
      Codec.ordered (tr.frame q).n (Meta.actionData tr q a) := by
  simp only [current,Trace.frame,Meta.actionData,Meta.source]
  cases sourceVersion (tr.idx q).book (tr.idx q).state.hist a.author with
  | none => rfl
  | some v =>
    simp only [Option.map_some,compact]
    cases action (tr.idx q).state.hist v a <;> rfl

theorem run_prepared (q : Fin Q) (a : Variants.C1.Event (Fin M)) (n b : ℕ) (u : ℕ → Bool) :
    (current (tr.idx q) q (tr.cmd q) a).run n b u =
      prepare n b a.row.isSome (tr.frame q).n (Meta.actionData tr q a) u := by
  dsimp only [Plan.run,prepare]
  rw [same_order tr q a]
  rfl

theorem run_ready (pub : tr.Posted q a) (n b : ℕ) (u : ℕ → Bool) :
    Ready (dirty (tr.idx q).state.hist a) a.row.isSome n b u
      ((current (tr.idx q) q (tr.cmd q) a).run n b u) := by
  rw [run_prepared]
  exact prepared tr pub n b u

def idle : Read Batch := ⟨⟨[],[],[],[]⟩,0,1⟩

def drive (p : Option Plan) (n b : ℕ) (u : ℕ → Bool) : Read Batch :=
  match p with
  | none => idle
  | some p => p.run n b u

def route (d : Client M Word Word Word A) (q : Fin Q) (y : Stream.Frame Q M A) :=
  (Stream.decided d y).map (current y.pub.idx q (d.move y.memory))

theorem skip {d : Client M Word Word Word A} {y : Stream.Frame Q M A}
    (none : Stream.decided d y = Option.none) (q : Fin Q)
    (C : Local) (z n b : ℕ) (u : ℕ → Bool) :
    drive (route d q y) n b u = idle ∧
      Stream.issue d C z n b y u = D1Wire.done (Stream.silent b) ∧
      Stream.consume d n b y = 0 := by
  simp [route,none,drive,Stream.issue,Stream.consume]

end BeeKEMVariants.Dynamic.D1Tape
