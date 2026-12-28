module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsAudit
public import Proofs.BeeKEM.Security.LiveMonitorIdentity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows

open List
open Cost (Tick ViewBound)
open IdealSecret SingleChallenge Wide Wide.Select

variable {m q d k n : Nat} {g : DAG} {qs : List (Query (User m))}
    {t : Transcript (User m)}

open MeasureTheory

theorem latest_margin (pos : 0 < k) (le : k ≤ d) :
    latest d (margin k qs) = latest d qs := by
  have sub := latest_top (latest_pre d qs) ((latest_safe d qs).shorten pos le)
  have fits : latest d qs <+: margin k qs :=
    prefix_take_iff.mpr ⟨latest_pre d qs,sub.length_le.trans (Nat.le_succ _)⟩
  exact (latest_top ((latest_pre d (margin k qs)).trans (margin_pre k qs))
    (latest_safe d (margin k qs))).eq_of_length_le
      (latest_top fits (latest_safe d qs)).length_le

variable {P : Suite} {Ω : Type}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) (b : Bool)

theorem high_iff (lim : Game.QueryBound A (q+1)) (pos : 0 < k) :
    let t := (D.derived f).game.run A k w ω
    let z := (D.derived f).game.run ((protect (probe m q)).apply b A) k w ω
    Common.clear q (Common.all m) k t = true →
    (Live.Monitor.Early k t z ↔ ∃ d, k < d ∧ d ≤ q+2 ∧ ¬ Ready q d (latest d t.log)) := by
  intro t z ok
  refine (early_latest D f k ω w A b lim).trans ?_
  constructor
  · rintro ⟨d,_,small,bad⟩
    have lt : k < d := by
      apply Nat.lt_of_not_ge
      exact fun le ↦ bad ((final_iff D f k ω w A k q).mp ok _
        ((latest_pre d (margin k t.log)).trans (margin_pre k t.log)) d le)
    rw [latest_margin pos lt.le] at bad
    exact ⟨d,lt,small,bad⟩
  rintro ⟨d,lt,small,bad⟩
  exact ⟨d,pos.trans lt,small,by rw [latest_margin pos lt.le]; exact bad⟩

theorem high_unchanged (lim : Game.QueryBound A (q+1))
    (ok : Common.clear q (Common.all m) k ((D.derived f).game.run A k w ω) = true)
    (big : q+2 ≤ k) :
    (D.derived f).game.run ((protect (probe m q)).apply b A) k w ω =
      (D.derived f).game.run A k w ω := by
  apply (audit_run D f k ω w A b lim).mp
  apply (audit_iff _ _).mpr
  exact fun d _ le ↦ (final_iff D f k ω w A k q).mp ok _ (latest_pre d _) d (le.trans big)

def guarded (q : Nat) (A : Wide.Player P n m) (b : Bool) : Wide.Player P n m :=
  (protect (probe m q)).apply b A

def exceptional (q : Nat) : Set (Coins Ω (Bits n)) :=
  {x | (stopped q k ((D.derived f).game.run A k (fun _ ↦ false) x).log).value = true}

def omitted (q : Nat) (b : Bool) : Set (Coins Ω (Bits n)) :=
  {x | let t := (D.derived f).game.run A k (fun _ ↦ b) x
       (audit q t.log).value = false ∧ Game.Accept k true t}

theorem exceptional_eq (lim : Game.QueryBound A (q+1)) :
    exceptional D f k A q =
      Live.Monitor.exception (D.derived f).game A (guarded q A) k := by
  ext x
  exact stopped_iff D f k x (fun _ ↦ false) A true lim

theorem omitted_eq (lim : Game.QueryBound A (q+1)) :
    omitted D f k A q b =
      Live.Monitor.continued (D.derived f).game A (guarded q A) k b := by
  ext x
  let G := (D.derived f).game
  let t := G.run A k (fun _ ↦ b) x
  let z := G.run (guarded q A true) k (fun _ ↦ b) x
  change (audit q t.log).value = false ∧ Game.Accept k true t ↔
    z.log.length < t.log.length ∧ Game.Accept k true t
  apply and_congr_left'
  rw [← Bool.not_eq_true]
  have same : (audit q t.log).value = true ↔ z = t :=
    audit_run D f k x (fun _ ↦ b) A true lim
  rw [same]
  have cut : Live.Monitor.Stops G A (guarded q A) k := (protect _).stops G A k
  rcases cut b x with pass | ⟨_,short,_⟩
  · have eq : z = t := pass true
    rw [eq]
    simp
  exact ⟨fun _ ↦ short,fun less eq ↦ by rw [eq] at less; exact Nat.lt_irrefl _ less⟩

variable [MeasurableSpace Ω] (μ : Measure (Coins Ω (Bits n))) [IsProbabilityMeasure μ]

theorem ki (lim : Game.QueryBound A (q+1)) :
    let G := (D.derived f).game
    G.ki μ A k ≤ max (G.ki μ (guarded q A false) k) (G.ki μ (guarded q A true) k) +
      μ.real (exceptional D f k A q) := by
  rw [exceptional_eq D f k A lim]
  exact Live.Monitor.ki _ _ _ _ μ ((protect _).stops _ _ _)
    (Live.Monitor.derived D f A (guarded q A) k)

theorem partition (lim : Game.QueryBound A (q+1))
    (obs : ∀ b, MeasurableSet {x | (D.derived f).game.Scored (guarded q A false) k b x}) :
    let G := (D.derived f).game
    Live.Monitor.signed G μ A k -
      (μ.real (omitted D f k A q true) - μ.real (omitted D f k A q false)) =
      Live.Monitor.signed G μ (guarded q A false) k := by
  rw [omitted_eq D f k A true lim,omitted_eq D f k A false lim]
  exact Live.Monitor.Stops.partition μ
    (B := guarded q A) ((protect _).stops _ _ _) obs

end Observe.Windows

end Proofs.BeeKEM.Security.Live.Agreement
