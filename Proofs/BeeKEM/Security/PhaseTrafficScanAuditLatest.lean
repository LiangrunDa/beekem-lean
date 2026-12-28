module

public import Proofs.BeeKEM.Security.PhaseTrafficScanAuditClip
public import Proofs.BeeKEM.Security.LiveAgreementWindowsAudit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows.Audit

open Wide IdealSecret SingleChallenge
open Agreement.Observe (protect)
open List

variable {m q L W : Nat → Nat} (T : Family m q L W) (z : Nat)

open Agreement.Observe (protect_iff protect_early_iff stable_between)
open Agreement.Observe.Windows (latest latest_pre latest_top latest_safe margin margin_pre
  margin_safe restored)

def Good (xs : List (Query (User (m z)))) : Prop :=
  ∀ d, 0 < d → d ≤ q z+2 → Fits T z d (Agreement.Observe.Windows.entry (latest d xs))

variable {xs : List (Query (User (m z)))}
variable {P : Suite} {Ω : Type} {n : Nat}
    (D : Data (User (m z)) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n (m z)) (b : Bool)

theorem all_prefix (pre : xs <+: ((D.derived f).game.run A k w ω).log) :
    Good T z xs ↔
      ∀ front, front <+: xs → (probe T z (Agreement.replay front) front).value = true := by
  constructor
  · intro ok front sub
    apply (probe_iff T z (Agreement.Observe.Windows.entry front)).mpr
    intro d pos le safe
    obtain ⟨i,a⟩ := ok d pos le
    have last := (latest_pre d xs).trans pre
    exact ⟨i,earlier (restored D f k ω w A (sub.trans pre)) (restored D f k ω w A last)
      (stable_between D f k ω w A (latest_top sub safe) last) le_rfl a⟩
  intro checks d pos le
  exact (probe_iff T z (Agreement.Observe.Windows.entry (latest d xs))).mp (checks _ (latest_pre d xs)) d pos le
    (latest_safe d xs)

theorem refused (pre : xs <+: ((D.derived f).game.run A k w ω).log) :
    ¬Good T z xs ↔ ∃ front r, (front ++ [r]) <+: xs ∧
      (probe T z (Agreement.replay (front ++ [r])) (front ++ [r])).value = false := by
  rw [all_prefix T z D f k ω w A pre]
  constructor
  · intro bad
    push Not at bad
    obtain ⟨u,sub,no⟩ := bad
    have ne : u ≠ [] := by
      intro eq
      rw [eq,probe_nil] at no
      contradiction
    refine ⟨u.dropLast,u.getLast ne,?_⟩
    rw [dropLast_concat_getLast ne]
    exact ⟨sub,Bool.eq_false_iff.mpr no⟩
  rintro ⟨u,r,sub,bad⟩ ok
  exact Bool.eq_false_iff.mp bad (ok _ sub)

theorem unchanged :
    (D.derived f).game.run ((protect (probe T z)).apply b A) k w ω =
      (D.derived f).game.run A k w ω ↔ Good T z ((D.derived f).game.run A k w ω).log := by
  rw [protect_iff,all_prefix T z D f k ω w A (prefix_refl _)]
  constructor
  · intro ok front sub
    by_cases ne : front = []
    · rw [ne,probe_nil]
    exact ok front sub ne
  exact fun ok front sub _ ↦ ok front sub

theorem early :
    let t := (D.derived f).game.run A k w ω
    let v := (D.derived f).game.run ((protect (probe T z)).apply b A) k w ω
    Live.Monitor.Early k t v ↔ ¬ Good T z (margin k t.log) := by
  refine (protect_early_iff D f k ω w A (probe T z) b).trans ?_
  rw [refused T z D f k ω w A (margin_pre _ _)]
  simp only [margin_safe D f k ω w A,and_assoc]

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows.Audit
