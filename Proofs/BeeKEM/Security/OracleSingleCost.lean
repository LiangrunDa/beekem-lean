module

public import Proofs.BeeKEM.Security.OracleSingleFamily
public import Proofs.BeeKEM.Security.RawEfficient
public import Proofs.BeeKEM.Security.FlexEfficient

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Single.Meter

open Cost (Tick)
open Cost.Path (table table_steps table_value)
open _root_.Proofs.BeeKEM.Security.Wave.Machine (receive)

variable {P : Suite} {W : Type} {N : Nat}

abbrev Answers (P : Suite) (N : Nat) := ∀ q : KeyQuestion N, KeyReply P q

def askKeys (finish : Batch.Public P N → (Fin N → P.DK) → Tick Bool)
    (ans : Answers P N) : Tick (List (KeyQuestion N) × Bool) :=
  let pk := ans (.enroll none)
  let peers := table (fun i ↦ (⟨ans (issue i), 4⟩ : Tick P.PK))
  let keys := table (fun i ↦ (⟨ans (pairTest i), 5⟩ : Tick P.DK))
  let out := finish ⟨pk, peers.value⟩ keys.value
  ⟨(keyList N, out.value), out.steps + peers.steps + keys.steps + 5*N + 12⟩

theorem askKeys_value (finish : Batch.Public P N → (Fin N → P.DK) → Tick Bool)
    (ans : Answers P N) :
    (askKeys finish ans).value =
      (keyList N, (finish ⟨ans (.enroll none), fun i ↦ ans (issue i)⟩
        (fun i ↦ ans (pairTest i))).value) := by
  simp only [askKeys, table_value]

def keyOverhead (N : Nat) := N*7+2 + (N*8+2) + 5*N + 12

theorem askKeys_steps (finish : Batch.Public P N → (Fin N → P.DK) → Tick Bool)
    (ans : Answers P N) {p : Nat} (bound : ∀ y keys, (finish y keys).steps ≤ p) :
    (askKeys finish ans).steps ≤ p + keyOverhead N := by
  rw [keyOverhead, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
  apply Nat.add_le_add_right _ 12
  apply Nat.add_le_add_right _ (5*N)
  apply Nat.add_le_add
  · apply Nat.add_le_add (bound _ _)
    exact table_steps (p := 4) fun _ ↦ le_rfl
  · exact table_steps (p := 5) fun _ ↦ le_rfl

theorem keyOverhead_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ keyOverhead (N z)) :=
  let p := (pn.mul (PolyBound.const 7)).add (PolyBound.const 2)
  let q := (pn.mul (PolyBound.const 8)).add (PolyBound.const 2)
  ((p.add q).add ((PolyBound.const 5).mul pn)).add (PolyBound.const 12)

inductive Once (P : Suite) where
  | stop (b : Bool)
  | ask (l r : P.SK) (finish : P.CT → Tick Bool)

def serve (u : Tick (Once P)) (send : P.SK → P.SK → P.CT) : Tick Bool :=
  match u.value with
  | .stop b => ⟨b, u.steps + 1⟩
  | .ask l r finish =>
    let out := finish (send l r)
    ⟨out.value, u.steps + 2 + out.steps⟩

abbrev BatchAsk (P : Suite) (N : Nat) :=
  Tick (Option (_root_.Proofs.BeeKEM.Security.Wave.Machine.Query P N))

variable (i : Nat) (t : CipherSample P W N)

def boxes (l r : P.SK) (ct : P.CT) : Tick (Fin N → P.CT) :=
  table fun j ↦
    ⟨if j.val = i then ct else
      P.enc (t.2.1 j) (if i ≤ j.val then l else r) (t.2.2 j), 7⟩

theorem boxes_value (l r : P.SK) (ct : P.CT) :
    (boxes i t l r ct).value = fun j ↦ if j.val = i then ct else
      P.enc (t.2.1 j) (if i ≤ j.val then l else r) (t.2.2 j) :=
  table_value _

theorem boxes_steps (l r : P.SK) (ct : P.CT) :
    (boxes i t l r ct).steps ≤ N*10+2 :=
  table_steps (p := 7) fun _ ↦ le_rfl

def setup (N : Nat) := 3*(1 + (N+1) + N + N) + 12

def prepare (empty : Bool) (x : BatchAsk P N) : Tick (Once P) :=
  if i < N then
    match x.value with
    | none => ⟨.stop false, x.steps + setup N⟩
    | some z =>
      let finish ct :=
        let all := boxes i t z.left z.right ct
        let out := z.finish all.value
        (⟨out.value, all.steps + out.steps + 3⟩ : Tick Bool)
      ⟨.ask z.left z.right finish, x.steps + setup N⟩
  else ⟨.stop empty, setup N⟩

theorem prepare_legal (empty : Bool) (x : BatchAsk P N) {len : P.SK → Nat}
    (ok : ∀ z, x.value = some z → len z.left = len z.right) :
    ∀ l r f, (prepare i t empty x).value = .ask l r f → len l = len r := by
  intro l r f eq
  unfold prepare at eq
  split at eq
  · split at eq
    · contradiction
    · rename_i z hz
      cases eq
      exact ok z hz
  · contradiction

variable (empty : Bool) (x : BatchAsk P N) (send : P.SK → P.SK → P.CT)

def respond (l r : P.SK) := (boxes i t l r (send l r)).value

theorem serve_value :
    (serve (prepare i t empty x) send).value =
      if i < N then (receive x (respond i t send)).value else empty := by
  unfold prepare
  split
  · cases hx : x.value <;> simp only [serve, receive, hx, respond]
  · rfl

def overhead (N : Nat) := setup N + (N*10+2) + 5

theorem serve_steps :
    (serve (prepare i t empty x) send).steps ≤
      (receive x (respond i t send)).steps + overhead N := by
  unfold prepare overhead
  split
  · cases hx : x.value with
    | none =>
      simp only [serve, receive, hx]
      omega
    | some z =>
      have bound := boxes_steps i t z.left z.right (send z.left z.right)
      simp only [serve, receive, hx, respond]
      omega
  · simp only [serve]
    omega

theorem overhead_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ overhead (N z)) :=
  let one := PolyBound.const 1
  let count := ((one.add (pn.add one)).add pn).add pn
  let init := ((PolyBound.const 3).mul count).add (PolyBound.const 12)
  (init.add ((pn.mul (PolyBound.const 10)).add (PolyBound.const 2))).add (PolyBound.const 5)

def challenge (b : Bool) (key : P.DK) (coins : P.Coins) (l r : P.SK) : P.CT :=
  P.enc key (if b then l else r) coins

theorem trial_eq (C : Batch.CPA P W) (b : Bool) (x : Sample P W C.count) :
    (compile C C.count).play i b x =
      if i < C.count then C.finish x.1.1.1 (publicView x.1)
        (respond i x.1 (challenge (P := P) b x.2.1 x.2.2)
          (C.choose x.1.1.1 (publicView x.1) true) (C.choose x.1.1.1 (publicView x.1) false))
      else false := by
  by_cases hi : i < C.count
  · simp only [Program.play, compile, hi, ↓reduceIte, ↓reduceDIte, request, respond,
      boxes_value, challenge, Fin.ext_iff]
  · simp [Program.play, compile, hi]

end Proofs.BeeKEM.Security.Oracle.Single.Meter
