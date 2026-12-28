module

public import Proofs.BeeKEM.Security.OracleFamily
public import Proofs.BeeKEM.Security.PoolRefresh
public import Proofs.BeeKEM.Security.PositionUniform

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Single

variable {P : Suite} {W : Type} {r : Nat}

structure Query (P : Suite) where
  left : P.SK
  right : P.SK
  finish : P.CT → Bool

structure Program (P : Suite) (W : Type) where
  width : Nat
  budget : Nat
  start : Nat → CipherSample P W width → Option (Query P)

def Program.Legal (A : Program P W) (len : P.SK → Nat) : Prop :=
  ∀ i t z, A.start i t = some z → len z.left = len z.right

abbrev Sample (P : Suite) (W : Type) (r : Nat) := CipherSample P W r × P.DK × P.Coins

def Program.play (A : Program P W) (i : Nat) (b : Bool) (x : Sample P W A.width) : Bool :=
  if i < A.budget then
    match A.start i x.1 with
    | none => false
    | some z => z.finish (P.enc x.2.1 (if b then z.left else z.right) x.2.2)
  else false

def publicView (x : CipherSample P W r) : Batch.Public P r := ⟨x.1.2.1,x.1.2.2⟩

def refresh (i : Fin r) (x : Sample P W r) : CipherSample P W r :=
  (x.1.1, Function.update x.1.2.1 i x.2.1, Function.update x.1.2.2 i x.2.2)

variable (C : Batch.CPA P W)

def stage (cut : Nat) (t : CipherSample P W C.count) : Bool :=
  let p := publicView t
  C.finish t.1.1 p (fun j ↦ P.enc (t.2.1 j)
    (C.choose t.1.1 p (decide (cut ≤ j.val))) (t.2.2 j))

theorem stage_zero (t : CipherSample P W C.count) :
    stage C 0 t = (compileCipher C).play true t := by
  unfold CipherProgram.play
  erw [cipher_trace C t.1.1 (publicView t) (cipherOracle t.2.1 t.2.2 true)]
  simp only [stage, Nat.zero_le, decide_true]
  rfl

theorem stage_last {cut : Nat} (le : C.count ≤ cut) (t : CipherSample P W C.count) :
    stage C cut t = (compileCipher C).play false t := by
  unfold CipherProgram.play
  erw [cipher_trace C t.1.1 (publicView t) (cipherOracle t.2.1 t.2.2 false)]
  have tail : ∀ j : Fin C.count, decide (cut ≤ j.val) = false :=
    fun j ↦ decide_eq_false (not_le_of_gt (j.isLt.trans_le le))
  simp only [stage, tail]
  rfl

def request (i : Fin C.count) (t : CipherSample P W C.count) : Query P :=
  let p := publicView t
  let left := C.choose t.1.1 p true
  let right := C.choose t.1.1 p false
  ⟨left, right, fun ct ↦ C.finish t.1.1 p (fun j ↦ if j = i then ct else
    P.enc (t.2.1 j) (if i.val ≤ j.val then left else right) (t.2.2 j))⟩

def compile (q : Nat) : Program P W where
  width := C.count
  budget := q
  start i t := if hi : i < C.count then some (request C ⟨i,hi⟩ t) else none

theorem legal {len : P.SK → Nat} (equal : C.EqualLength len) (q : Nat) :
    (compile C q).Legal len := by
  intro i t z eq
  simp only [compile] at eq
  split at eq
  · cases eq
    exact equal t.1.1 (publicView t)
  · contradiction

theorem reject {q i : Nat} (past : C.count ≤ i) (b : Bool) (x : Sample P W C.count) :
    (compile C q).play i b x = false := by
  simp [Program.play, compile, Nat.not_lt.mpr past]

theorem simulate {q : Nat} (i : Fin C.count) (live : i.val < q) (b : Bool)
    (x : Sample P W C.count) :
    (compile C q).play i.val b x = stage C (if b then i.val else i.val+1) (refresh i x) := by
  simp only [Program.play, compile, live, i.isLt, ↓reduceDIte, ↓reduceIte, request, stage, refresh, publicView]
  congr 1
  funext j
  by_cases eq : j = i
  · subst j
    cases b <;> simp
  · have ne := mt Fin.ext eq
    have same : (if b then i.val else i.val+1) ≤ j.val ↔ i.val ≤ j.val := by split <;> omega
    simp only [ite_eq_right eq, Function.update_of_ne eq, same]
    split
    · rename_i le
      rw [decide_eq_true le]
    · rename_i lt
      rw [decide_eq_false lt]

end Proofs.BeeKEM.Security.Oracle.Single
