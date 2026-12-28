module

public import Proofs.BeeKEMVariants.D1.Transport.FanBill

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Fan

open Security

variable {U Sig : Type} {q : State U Sig}
  {y : U} {s : Ledger.State U} {r : Request U}

def aux : Link → Option ℕ
  | .real _ => none
  | .note k => some k

def Last (n : ℕ) (xs : List Link) : Prop :=
  xs.filterMap aux = [] ∨ ∃ k, n = k + 1 ∧ xs.filterMap aux = [k]

inductive Line : Archive U Sig → Prop
  | nil : Line []
  | cons {p : Note U Sig} {ps : Archive U Sig} (prior : Line ps) (order : p.seq = ps.length)
      (last : Last ps.length p.body) : Line (p :: ps)

structure Aligned (q : State U Sig) : Prop where
  papers : Line q.files
  tip : Last q.files.length q.top.z

theorem start : Aligned (State.empty : State U Sig) := ⟨.nil, .inl rfl⟩

theorem Aligned.compact (old : Aligned q) (sign : Sign U Sig) (y : U) :
    Aligned (q.compact sign y) := by
  unfold State.compact
  split
  · exact old
  · exact ⟨.cons old.papers rfl old.tip, .inr ⟨q.files.length, rfl, rfl⟩⟩

variable [LinearOrder U]

theorem row_aux (b : Frame U) (w : Finset U) : (b.rows w).filterMap aux = [] := by
  simp [Frame.rows, List.filterMap_eq_nil_iff, aux]

theorem Aligned.wire (old : Aligned q) : Last q.files.length q.top.wire := by
  rw [Last, Frame.wire, List.filterMap_append, row_aux, List.nil_append]
  exact old.tip

theorem Aligned.prepare (old : Aligned q) (g : History U) (s : View) (i : ℕ) :
    Aligned (q.prepare g s i) := by
  let r := q.top.basis g s i
  have head : Last q.files.length r.z := by
    unfold r Frame.basis
    split
    · exact .inl rfl
    · rw [Last, Frame.shift]
      simp only [List.filterMap_append, row_aux, List.append_nil]
      exact old.tip
  refine ⟨old.papers, ?_⟩
  change Last q.files.length (r.add g (joined g s i) i).z
  unfold Frame.add
  dsimp only
  split
  · exact head
  · exact head

theorem Aligned.step (old : Aligned q) (sign : Sign U Sig) (y : U)
    (s : Ledger.State U) (r : Request U) :
    Aligned (Trace.advance sign y s r q) := by
  unfold Trace.advance
  cases Trace.touch s r y with
  | none => exact old
  | some i => exact (old.prepare _ _ _).compact sign y

theorem Aligned.drive (old : Aligned q) (sign : Sign U Sig) (y : U)
    (s : Ledger.State U) (rs : List (Request U)) :
    Aligned (Trace.drive sign y s q rs) := by
  induction rs generalizing q s with
  | nil => exact old
  | cons r rs ih => exact ih (old.step _ _ _ _) _

theorem history (sign : Sign U Sig) (y anchor : U) (rs : List (Request U)) :
    Aligned (Trace.endpoint sign y anchor rs) := start.drive sign y (Ledger.init anchor) rs

end Proofs.BeeKEM.Variants.C1.Head.Fan
