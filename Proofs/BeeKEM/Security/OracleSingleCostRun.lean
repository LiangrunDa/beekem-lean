module

public import Proofs.BeeKEM.Security.OracleSingleCost

@[expose] public section

namespace Proofs.BeeKEM.Security

open Cost (Tick)
open Oracle (KeyQuestion CipherSample compileKey key_trace)
open Oracle.Single (publicView)
open Oracle.Single.Meter (Answers askKeys askKeys_value askKeys_steps keyOverhead Once
  prepare prepare_legal serve serve_value serve_steps overhead challenge trial_eq)
open Flex.Machine (Address target answer)
open Wave.Machine (receive)

namespace Raw.Machine

variable {P : Suite} {W : Type} {n h N Q p : Nat} {D : Cells P W n h N Q}
    (V : Code D) (a : Address) (s : Private P W n h N)
    (coins : Fin N → P.Coins) (ans : Answers P N)

def queryKeys : Tick (List (KeyQuestion N) × Bool) :=
  match target Q h a with
  | none => ⟨([], false), 10⟩
  | some _ => askKeys (fun y keys ↦ hk V a s y coins keys) ans

theorem queryKeys_value :
    (queryKeys V a s coins ans).value =
      match target Q h a with
      | none => ([], false)
      | some t =>
        let z := ((compileKey ((D t.index t.branch).nike t.layer)).start s coins).run ans
        (z.1, answer t.branch z.2) := by
  unfold queryKeys
  cases eq : target Q h a with
  | none => rfl
  | some t =>
    rw [askKeys_value]
    dsimp only
    erw [key_trace ((D t.index t.branch).nike t.layer) s coins ans]
    simp only [hk, eq]
    exact congrArg (fun b ↦ (Oracle.keyList N, answer t.branch b)) (hkr_value _ _ _ _ _ _)

theorem queryKeys_steps (budget : Limited V p) :
    (queryKeys V a s coins ans).steps ≤ limit h N p + keyOverhead N := by
  unfold queryKeys
  split
  · change 10 ≤ _
    unfold keyOverhead
    omega
  · exact askKeys_steps _ ans fun _ _ ↦ hk_steps budget a s _ coins _

variable (i : Nat) (t : CipherSample P (Private P W n h N) N)

def queryCipher : Tick (Once P) :=
  prepare i t (execute D a (fun _ _ ↦ false)) (se V a t.1.1 (publicView t))

theorem queryCipher_legal (len : P.SK → Nat) (fixed : ∀ l r, len l = len r) :
    ∀ l r f, (queryCipher V a i t).value = .ask l r f → len l = len r :=
  prepare_legal i t _ _ (legal V len fixed a _ _)

theorem queryCipher_value (b : Bool) (x : Oracle.Single.Sample P (Private P W n h N) N) :
    (serve (queryCipher V a i x.1) (challenge (P := P) b x.2.1 x.2.2)).value =
      execute D a fun C j ↦ (Oracle.Single.compile (C.se j) N).play i b x := by
  rw [queryCipher, serve_value]
  simp only [se, execute]
  cases eq : target Q h a with
  | none => split <;> rfl
  | some t =>
    dsimp only
    erw [trial_eq i ((D t.index t.branch).se t.layer) b x]
    change _ = answer t.branch (if i < N then _ else false)
    split
    · simp only [receive, messages_value, cpa_value]
      rfl
    · rfl

theorem queryCipher_steps (budget : Limited V p) (send : P.SK → P.SK → P.CT) :
    (serve (queryCipher V a i t) send).steps ≤ limit h N p + overhead N :=
  (serve_steps i t _ _ send).trans
    (Nat.add_le_add_right (se_steps budget a _ _ _) _)

def QueryTime (unit bound : Nat) :=
  ∀ a s coins ans, (queryKeys V a s coins ans).steps * unit ≤ bound

def SingleTime (unit bound : Nat) :=
  ∀ a i t send, (serve (queryCipher V a i t) send).steps * unit ≤ bound

theorem oracle_time (budget : Limited V p) (unit : Nat) :
    QueryTime V unit ((limit h N p + keyOverhead N) * unit) ∧
      SingleTime V unit ((limit h N p + overhead N) * unit) :=
  ⟨fun _ _ _ _ ↦ Nat.mul_le_mul_right _ (queryKeys_steps V _ _ _ _ budget),
    fun _ _ _ _ ↦ Nat.mul_le_mul_right _ (queryCipher_steps V _ _ _ budget _)⟩

end Raw.Machine

namespace Flex.Machine

variable {P : Suite} {W : Type} {n h N Q p : Nat} {D : Cells P W n h N Q}
    (V : Code D) (a : Address) (s : Private P W n h N)
    (coins : Fin (N+1) → P.Coins) (ans : Answers P (N+1))

def queryKeys : Tick (List (KeyQuestion (N+1)) × Bool) :=
  match target Q h a with
  | none => ⟨([], false), 10⟩
  | some _ => askKeys (fun y keys ↦ hk V a s y coins keys) ans

theorem queryKeys_value :
    (queryKeys V a s coins ans).value =
      match target Q h a with
      | none => ([], false)
      | some t =>
        let z := ((compileKey ((D t.index t.branch).nike t.layer)).start s coins).run ans
        (z.1, answer t.branch z.2) := by
  unfold queryKeys
  cases eq : target Q h a with
  | none => rfl
  | some t =>
    rw [askKeys_value]
    dsimp only
    erw [key_trace ((D t.index t.branch).nike t.layer) s coins ans]
    simp only [hk, eq]
    exact congrArg (fun b ↦ (Oracle.keyList (N+1), answer t.branch b)) (hkr_value _ _ _ _ _ _)

theorem queryKeys_steps (budget : Limited V p) :
    (queryKeys V a s coins ans).steps ≤ limit h N p + keyOverhead (N+1) := by
  unfold queryKeys
  split
  · change 10 ≤ _
    unfold keyOverhead
    omega
  · exact askKeys_steps _ ans fun _ _ ↦ hk_steps budget a s _ coins _

variable (i : Nat) (t : CipherSample P (Private P W n h N) N)

def queryCipher : Tick (Once P) :=
  prepare i t (execute D a (fun _ _ ↦ false)) (se V a t.1.1 (publicView t))

theorem queryCipher_legal (len : P.SK → Nat) (fixed : ∀ l r, len l = len r) :
    ∀ l r f, (queryCipher V a i t).value = .ask l r f → len l = len r :=
  prepare_legal i t _ _ (legal V len fixed a _ _)

theorem queryCipher_value (b : Bool) (x : Oracle.Single.Sample P (Private P W n h N) N) :
    (serve (queryCipher V a i x.1) (challenge (P := P) b x.2.1 x.2.2)).value =
      execute D a fun C j ↦ (Oracle.Single.compile (C.se j) N).play i b x := by
  rw [queryCipher, serve_value]
  simp only [se, execute]
  cases eq : target Q h a with
  | none => split <;> rfl
  | some t =>
    dsimp only
    erw [trial_eq i ((D t.index t.branch).se t.layer) b x]
    change _ = answer t.branch (if i < N then _ else false)
    split
    · simp only [receive, messages_value, cpa_value]
      rfl
    · rfl

theorem queryCipher_steps (budget : Limited V p) (send : P.SK → P.SK → P.CT) :
    (serve (queryCipher V a i t) send).steps ≤ limit h N p + overhead N :=
  (serve_steps i t _ _ send).trans
    (Nat.add_le_add_right (se_steps budget a _ _ _) _)

def QueryTime (unit bound : Nat) :=
  ∀ a s coins ans, (queryKeys V a s coins ans).steps * unit ≤ bound

def SingleTime (unit bound : Nat) :=
  ∀ a i t send, (serve (queryCipher V a i t) send).steps * unit ≤ bound

theorem oracle_time (budget : Limited V p) (unit : Nat) :
    QueryTime V unit ((limit h N p + keyOverhead (N+1)) * unit) ∧
      SingleTime V unit ((limit h N p + overhead N) * unit) :=
  ⟨fun _ _ _ _ ↦ Nat.mul_le_mul_right _ (queryKeys_steps V _ _ _ _ budget),
    fun _ _ _ _ ↦ Nat.mul_le_mul_right _ (queryCipher_steps V _ _ _ budget _)⟩

end Flex.Machine

end Proofs.BeeKEM.Security
