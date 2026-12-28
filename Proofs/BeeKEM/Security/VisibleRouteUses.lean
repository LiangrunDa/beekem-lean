module

public import Proofs.BeeKEM.Security.SelectLevelsRedactBlind

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

namespace Redact

open Agreement
open Wide.Select.Meter (Actor)

variable {U σ : Type} {P : Suite} {n q d j : Nat}

def Uses (C : Actor U (Response U P n) σ) (q : Nat) (fill : P.SK) (p : Veil.Plan U) : Prop :=
  ∀ d s, C.Reached d s → d < q → ∀ x, (C.move s).value = .inr (.compromise x) →
    ∀ v : Snapshot U P,
      (C.resume s (deliver fill p d (.compromise x) (.inl (.snapshot v)))).value =
        (C.resume s (.inl (.snapshot v))).value

variable {C : Actor U (Response U P n) σ} {fill : P.SK} {p : Veil.Plan U}
    {s : σ} {r : Request U}

private theorem Uses.response (ok : Uses C q fill p) (reach : C.Reached d s)
    (lt : d < q) (go : (C.move s).value = .inr r) (y : Response U P n) :
    (C.resume s (deliver fill p d r y)).value = (C.resume s y).value := by
  cases r with
  | compromise x =>
    rcases y with msg|_
    · cases msg with
      | snapshot v => exact ok d s reach lt x go v
      | _ => rfl
    rfl
  | _ => rfl

private theorem Uses.compile (ok : Uses C q fill p) (reach : C.Reached d s)
    (room : d+j ≤ q) : adapt fill p d (C.compile j s) = C.compile j s := by
  induction j generalizing d s with
  | zero => rfl
  | succ j ih =>
    rw [Actor.compile]
    cases go : (C.move s).value with
    | inl => rfl
    | inr r =>
      dsimp only [adapt]
      congr 1
      funext y
      rw [ok.response reach (by omega) go]
      exact ih (.after reach go y) (by omega)

theorem Uses.same (ok : Uses C q fill p) : player fill p (C.player q) = C.player q :=
  funext fun y ↦ ok.compile (.start y) (Nat.zero_add q).le

end Redact

namespace Family.Disclosure.Reads.Wallet

open Phase.Private

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {fill : ∀ z, (P z).SK} {u : Policy m}

def FlexUses (T : Tagged P bits m q σ r) (fill : ∀ z, (P z).SK) (u : Policy m) : Prop :=
  ∀ z j ids, Redact.Uses ((T z j).value ids).value (q z+1) (fill z) (u.plan z)

def RawUses (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r)
    (fill : ∀ z, (P z).SK) (u : Policy m) : Prop :=
  ∀ z j, Redact.Uses (A z j).value (q z+1) (fill z) (u.plan z)

theorem FlexUses.same (ok : FlexUses T fill u) (z j : Nat) (ids : Slot (q z) → (P z).PK) :
    Redact.player (fill z) (u.plan z) (flexPlayer T j z ids) = flexPlayer T j z ids :=
  (ok z _ ids).same

theorem RawUses.same (ok : RawUses q A fill u) (z j : Nat) :
    Redact.player (fill z) (u.plan z) (rawPlayer q A j z) = rawPlayer q A j z :=
  (ok z _).same

end Family.Disclosure.Reads.Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
