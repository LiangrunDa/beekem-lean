module

public import Proofs.BeeKEM.Security.OracleDialogue

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle

open MeasureTheory
open scoped ENNReal

variable {P : Suite} {W : Type} {r : Nat}

structure CipherQuestion (P : Suite) (r : Nat) where
  user : Fin r
  left : P.SK
  right : P.SK

abbrev CipherTree (P : Suite) (r : Nat) := Dialogue (CipherQuestion P r) (fun _ ↦ P.CT)

def CipherLog (len : P.SK → Nat) (qs : List (CipherQuestion P r)) : Prop :=
  qs.Pairwise (fun a b ↦ a.user ≠ b.user) ∧ ∀ t ∈ qs, len t.left = len t.right

structure CipherProgram (P : Suite) (W : Type) where
  width : Nat
  start : W → Batch.Public P width → CipherTree P width

def CipherProgram.Legal (B : CipherProgram P W) (len : P.SK → Nat) :=
  ∀ w pub answer, CipherLog len ((B.start w pub).run answer).1

def cipherAnswer (t : Batch.Tape P W r) (b : Bool) (q : CipherQuestion P r) : P.CT :=
  P.enc (t.2.2.1 q.user) (if b then q.left else q.right) (t.2.2.2 q.user)

def CipherProgram.run (B : CipherProgram P W) (b : Bool) (t : Batch.Tape P W B.width) : Bool :=
  ((B.start t.1 (Batch.view t)).run (cipherAnswer t b)).2

variable (C : Batch.CPA P W)

def request (w : W) (p : Batch.Public P C.count) (j : Fin C.count) : CipherQuestion P C.count :=
  ⟨j,C.choose w p true,C.choose w p false⟩

def compileCipher : CipherProgram P W where
  width := C.count
  start w p :=
    Dialogue.collect C.count (request C w p) (fun _ ↦ id) fun ciphers ↦
      .stop (C.finish w p ciphers)

theorem cipher_trace (w : W) (p : Batch.Public P C.count)
    (ans : CipherQuestion P C.count → P.CT) :
    ((compileCipher C).start w p).run ans =
      (List.ofFn (request C w p), C.finish w p (fun i ↦ ans (request C w p i))) := by
  simp only [compileCipher]
  erw [Dialogue.collect_run ans C.count (request C w p) (X := P.CT) (fun _ ↦ id)]
  simp only [Dialogue.run, List.append_nil, id_eq]

theorem cipher_legal {len : P.SK → Nat} (same : C.EqualLength len) :
    (compileCipher C).Legal len := by
  intro w p ans
  erw [cipher_trace C w p ans]
  refine ⟨List.pairwise_ofFn.mpr (fun _ _ h ↦ h.ne), ?_⟩
  intro a mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact same w p

theorem cipher_calls (w : W) (p : Batch.Public P C.count)
    (ans : CipherQuestion P C.count → P.CT) :
    (((compileCipher C).start w p).run ans).1.length = C.count := by
  rw [cipher_trace]
  exact List.length_ofFn

theorem cipher_run (b : Bool) (t : Batch.Tape P W C.count) :
    (compileCipher C).run b t = C.run b t := by
  unfold CipherProgram.run
  erw [cipher_trace C t.1 (Batch.view t) (cipherAnswer t b)]
  cases b <;> rfl

end Proofs.BeeKEM.Security.Oracle
