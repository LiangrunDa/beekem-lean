module

public import Proofs.BeeKEM.Security.OracleKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle

open MeasureTheory
open scoped ENNReal

variable {P : Suite} {W : Type} {r : Nat}

def issue (i : Fin r) := KeyQuestion.enroll (some i)
def pairTest (i : Fin r) := KeyQuestion.test i none (some i)

def compileKey (B : Batch.HKR P W) : KeyProgram P W where
  width := B.count
  start w coins := .ask (.enroll none) fun focus ↦
    Dialogue.collect B.count issue (fun _ ↦ id) fun peers ↦
      Dialogue.collect B.count pairTest (fun _ ↦ id) fun replies ↦
        .stop (B.finish w ⟨focus,peers⟩ coins replies)

theorem key_trace (B : Batch.HKR P W) (w : W) (coins : Fin B.count → P.Coins)
    (ans : ∀ q : KeyQuestion B.count, KeyReply P q) :
    ((compileKey B).start w coins).run ans =
      (keyList B.count, B.finish w ⟨ans (.enroll none), fun i ↦ ans (issue i)⟩ coins
        (fun i ↦ ans (pairTest i))) := by
  simp only [compileKey, Dialogue.run]
  erw [Dialogue.collect_run ans B.count issue (X := P.PK) (fun _ ↦ id),
    Dialogue.collect_run ans B.count pairTest (X := P.DK) (fun _ ↦ id)]
  simp only [Dialogue.run, List.append_nil]
  rfl

theorem key_legal (B : Batch.HKR P W) : (compileKey B).Legal := by
  intro w coins ans
  erw [key_trace B w coins ans]
  exact keyList_legal _

theorem key_calls (B : Batch.HKR P W) (w : W) (coins : Fin B.count → P.Coins)
    (ans : ∀ q : KeyQuestion B.count, KeyReply P q) :
    (((compileKey B).start w coins).run ans).1.length = 2*B.count+1 := by
  rw [key_trace]
  exact keyList_length _

theorem key_run (B : Batch.HKR P W) (b : Bool) (t : Batch.Tape P W B.count) :
    (compileKey B).run b t = B.run b t := by
  unfold KeyProgram.run
  erw [key_trace B t.1 t.2.2.2 (keyAnswer t b)]
  cases b <;> rfl

end Proofs.BeeKEM.Security.Oracle
