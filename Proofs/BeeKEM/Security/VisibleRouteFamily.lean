module

public import Proofs.BeeKEM.Security.VisibleRouteActor
public import Proofs.BeeKEM.Security.VisibleRouteRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute

open Agreement IdealSecret SingleChallenge Batch.Path MeasureTheory
open Wide.Select.Meter (Actor)

section

variable {U σ Ω : Type} {P : Suite} {n q j d m : Nat}
    {C : Actor U (Response U P n) σ}

def Stable (C : Actor U (Response U P n) σ) (q : Nat) : Prop :=
  ∀ d s, C.Reached d s → d < q → ∀ x, (C.move s).value = .inr (.compromise x) →
    ∀ v : Snapshot U P, lit v = false →
      (C.resume s (.inl (.snapshot {v with held := []}))).value =
        (C.resume s (.inl (.snapshot v))).value

theorem Stable.response (ok : Stable C q) {s : σ} {r : Request U} (reach : C.Reached d s)
    (lt : d < q) (go : (C.move s).value = .inr r) (y : Response U P n) :
    (C.resume s (strip r y)).value = (C.resume s y).value := by
  cases r with
  | compromise x =>
    rcases y with y|_
    · cases y with
      | snapshot v =>
        rw [strip]
        split
        · rfl
        rename_i dark
        exact ok d s reach lt x go v (Bool.eq_false_iff.mpr dark)
      | _ => rfl
    · rfl
  | _ => rfl

theorem Stable.compile (ok : Stable C q) {s : σ} (reach : C.Reached d s) (room : d+j ≤ q) :
    cap (C.compile j s) = C.compile j s := by
  induction j generalizing d s with
  | zero => rfl
  | succ j ih =>
    rw [Actor.compile]
    cases go : (C.move s).value with
    | inl => rfl
    | inr r =>
      dsimp only [cap]
      congr 1
      funext y
      rw [ok.response reach (by omega) go]
      exact ih (.after reach go y) (by omega)

theorem Stable.player (ok : Stable C q) : limit (C.player q) = C.player q :=
  funext fun y ↦ ok.compile (.start y) (Nat.zero_add q).le

theorem endpoint (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (k : Nat) (b : Bool) (ω : Coins Ω (Bits n)) :
    Endpoint.run D f (fun x ↦ run (B x)) k b ω =
      project (Endpoint.run D f (fun x ↦ limit (B x)) k b ω) := by
  simp only [Endpoint.run,actual]
  rfl

theorem event [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    (B : Ω → Veil.Player U P n) (k : Nat) (b : Bool) :
    D.derivedEvent f (fun x ↦ run (B x)) k b =
      D.derivedEvent f (fun x ↦ limit (B x)) k b := by
  ext ω
  exact score D f k ω (fun _ ↦ b) (B ω.1) true

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    {h : Nat} (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK) (A : Derived.Tagged P n m q)
    (k : Nat) :
    Derived.rate hh K e enc decode S (fun ids ↦ run (A ids)) k =
      Derived.rate hh K e enc decode S (fun ids ↦ limit (A ids)) k := by
  funext b
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (event (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) k b)

theorem raw_rate (q : Nat) (A : Player P n m) (k : Nat) :
    Plain.rate (q := q) hh K e S (run A) k = Plain.rate (q := q) hh K e S (limit A) k := by
  funext b
  have eq := event (generate m q h hh K e) Data.unchanged (fun _ ↦ A) k b
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

end

open Phase.Private
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Residual (Amount)
open Lottery.Retry (mean)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

abbrev Memory (P : Nat → Suite) (m : Nat → Nat) (σ : Nat → Type) :=
  fun z ↦ Veil.State (User (m z)) (P z) (σ z)

def flex (T : Tagged P bits m q σ r) : Tagged P bits m q (Memory P m σ) r :=
  fun z j ↦ ⟨tagged (T z j).value,(T z j).steps+2⟩

def raw (A : Phase.Private.Original P bits m σ r) :
    Phase.Private.Original P bits m (Memory P m σ) r :=
  fun z j ↦ ⟨machine (A z j).value,(A z j).steps+2⟩

theorem flex_player (T : Tagged P bits m q σ r) (j z : Nat) :
    flexPlayer (flex T) j z = fun ids ↦ run (flexPlayer T j z ids) :=
  funext fun ids ↦ select (fix T j z) ids

theorem raw_player (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) (j z : Nat) :
    rawPlayer q (raw A) j z = run (rawPlayer q A j z) :=
  realizes (fix A j z) (q z+1)

theorem flex_fast (pq : PolyBound q) (ok : FlexFast T) : FlexFast (flex T) := by
  obtain ⟨⟨p,pp,start⟩,a,pa,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,price_poly (pq.add (PolyBound.const 1)) pa,fun z j ↦ fits (old z j)⟩

theorem raw_fast (pq : PolyBound q) (ok : RawFast q A) : RawFast q (raw A) := by
  obtain ⟨⟨p,pp,start⟩,a,pa,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,price_poly (pq.add (PolyBound.const 1)) pa,fun z j ↦ within (old z j)⟩

def FlexStable (T : Tagged P bits m q σ r) : Prop :=
  ∀ z j ids, Stable ((T z j).value ids).value (q z+1)

def RawStable (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) : Prop :=
  ∀ z j, Stable (A z j).value (q z+1)

theorem FlexStable.eq (ok : FlexStable T) (j z : Nat) (ids : Slot (q z) → (P z).PK) :
    limit (flexPlayer T j z ids) = flexPlayer T j z ids :=
  (ok z _ ids).player

theorem RawStable.eq (ok : RawStable q A) (j z : Nat) :
    limit (rawPlayer q A j z) = rawPlayer q A j z :=
  (ok z _).player

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (S : Setup P bits)

theorem flex_total (ok : FlexStable T) : totalFlex hh S (flex T) = totalFlex hh S T := by
  funext z k
  unfold totalFlex Phase.Randomize.avg
  apply congrArg mean
  funext j
  dsimp only
  rw [Residual.flexTotal,flex_player,flex_rate]
  simp only [ok.eq]
  rfl

theorem raw_total (ok : RawStable q A) : totalRaw m q h hh S (raw A) = totalRaw m q h hh S A := by
  funext z k
  unfold totalRaw Phase.Randomize.avg
  apply congrArg mean
  funext j
  dsimp only
  rw [Residual.rawTotal,raw_player,raw_rate,ok.eq]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute
