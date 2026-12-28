module

public import Proofs.BeeKEM.Security.OracleDialogue

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle

open MeasureTheory
open scoped ENNReal

variable {P : Suite} {W : Type} {r : Nat}

abbrev Name (r : Nat) := Option (Fin r)

inductive KeyQuestion (r : Nat) where
  | enroll (user : Name r)
  | test (ticket : Fin r) (a b : Name r)

def KeyReply (P : Suite) : KeyQuestion r → Type
  | .enroll _ => P.PK
  | .test .. => P.DK

abbrev KeyTree (P : Suite) (r : Nat) := Dialogue (KeyQuestion r) (KeyReply P)

def distinct : KeyQuestion r → KeyQuestion r → Prop
  | .enroll u, .enroll v => u ≠ v
  | .enroll _, .test .. => True
  | .test _ a b, .enroll u => a ≠ u ∧ b ≠ u
  | .test s a b, .test t c d =>
    s ≠ t ∧ ¬(a = c ∧ b = d) ∧ ¬(a = d ∧ b = c)

def KeyLog (qs : List (KeyQuestion r)) : Prop :=
  qs.Pairwise distinct ∧ ∀ s a b, KeyQuestion.test s a b ∈ qs →
    a ≠ b ∧ .enroll a ∈ qs ∧ .enroll b ∈ qs

structure KeyProgram (P : Suite) (W : Type) where
  width : Nat
  start : W → (Fin width → P.Coins) → KeyTree P width

def KeyProgram.Legal (B : KeyProgram P W) :=
  ∀ w coins answer, KeyLog ((B.start w coins).run answer).1

def registration (t : Batch.Tape P W r) : Name r → Batch.Pair P
  | none => t.2.1.1
  | some i => t.2.1.2 i

def keyAnswer (t : Batch.Tape P W r) (b : Bool) : ∀ q : KeyQuestion r, KeyReply P q
  | .enroll u => (registration t u).1
  | .test i u v =>
    if b then P.share (registration t v).1 (registration t u).2 else t.2.2.1 i

def KeyProgram.run (B : KeyProgram P W) (b : Bool) (t : Batch.Tape P W B.width) : Bool :=
  ((B.start t.1 t.2.2.2).run (keyAnswer t b)).2

def keyList (r : Nat) : List (KeyQuestion r) :=
  .enroll none :: (List.ofFn (fun i : Fin r ↦ KeyQuestion.enroll (some i)) ++
    List.ofFn (fun i : Fin r ↦ KeyQuestion.test i none (some i)))

theorem keyList_legal (r : Nat) : KeyLog (keyList r) := by
  rw [KeyLog, keyList]
  constructor
  · rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, List.pairwise_ofFn.mpr ?_, List.pairwise_ofFn.mpr ?_, ?_⟩
    · intro a mem
      rcases List.mem_append.mp mem with left | right
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp left
        exact nofun
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp right
        trivial
    · intro i j lt
      exact fun eq ↦ lt.ne (Option.some.inj eq)
    · intro i j lt
      exact ⟨lt.ne, fun eq ↦ lt.ne (Option.some.inj eq.2), fun h ↦ nomatch h.1⟩
    · intro a ha b hb
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
      trivial
  · intro s a b mem
    simp only [List.mem_cons, List.mem_append, List.mem_ofFn] at mem
    rcases mem with x | ⟨_,x⟩ | ⟨i,x⟩
    · contradiction
    · contradiction
    · cases x
      exact ⟨nofun, List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_append.mpr
        (.inl (List.mem_ofFn.mpr ⟨s,rfl⟩)))⟩

theorem keyList_length (r : Nat) : (keyList r).length = 2*r+1 := by
  simp [keyList, two_mul]

end Proofs.BeeKEM.Security.Oracle
