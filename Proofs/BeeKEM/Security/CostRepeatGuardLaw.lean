module

public import Proofs.BeeKEM.Security.CostRepeatGuardProgram
public import Proofs.BeeKEM.Security.GuardBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat.Guard

open MeasureTheory Live IdealSecret Batch.Path
open _root_.Proofs.BeeKEM.Security.Live.Repeated

variable {P : Suite} {n q : Nat} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit)

noncomputable def coins (n q : Nat) : Measure (Triple (Branch (q := q) P n)) :=
  tripleLaw (fun (i : Slot q) _ ↦ branchLaw S n i)

instance (n q : Nat) : IsProbabilityMeasure (coins S n q) := by
  unfold coins
  infer_instance

noncomputable def publicCoins (e : P.SK ↪ Bits n) (q : Nat) (b : Bool) :
    Measure (Triple (Terminal (q := q) P n)) :=
  tripleLaw (fun (i : Slot q) _ ↦ terminalLaw S e b i)

instance (e : P.SK ↪ Bits n) (q : Nat) (b : Bool) :
    IsProbabilityMeasure (publicCoins S e q b) := by
  unfold publicCoins
  infer_instance

variable (e : P.SK ↪ Bits n) (fill : P.SK) (A : Game.Player Bool (Pair.Response P n))
    (k q : Nat)

noncomputable def probH (b : Bool) : ℝ :=
  (coins S n q).real {x | (runHK e fill A k b x).value = true}

noncomputable def probE (b : Bool) : ℝ :=
  (coins S n q).real {x | (runSE e fill A k b x).value = true}

noncomputable def probOut (b : Bool) : ℝ :=
  (publicCoins S e q b).real {x | (runOutput e fill A k x).value = true}

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem coins_uniform (i : Slot q) (u : Bool) (r : Slot q) :
    (coins S n q).real {x | x.1 = i ∧ x.2.1 = u ∧ x.2.2.1 = r} = 1 / Repeated.Guard.factor q :=
  uniform_triple (fun j _ ↦ branchLaw S n j) i u r

theorem public_uniform (b : Bool) (i : Slot q) (u : Bool) (r : Slot q) :
    (publicCoins S e q b).real {x | x.1 = i ∧ x.2.1 = u ∧ x.2.2.1 = r} =
      1 / Repeated.Guard.factor q :=
  uniform_triple (fun j _ ↦ terminalLaw S e b j) i u r

theorem hk_law (b : Bool) :
    probH S e fill A k q b =
      Repeated.Guard.average (Repeated.Guard.hk S (Repeated.Guard.programs e fill A k q)) b := by
  apply select_average (fun (i : Slot q) _ ↦ branchLaw S n i) (hkAt e fill A k b)
  intro i u r
  exact Path.hkr_law (viewer e u r fill A k) ((source S q).withPrefix n (i.val+1)) (width i) b

theorem se_law (b : Bool) :
    probE S e fill A k q b =
      Repeated.Guard.average (Repeated.Guard.se S (Repeated.Guard.programs e fill A k q)) b := by
  apply select_average (fun (i : Slot q) _ ↦ branchLaw S n i) (seAt e fill A k b)
  intro i u r
  exact Path.cpa_law (viewer e u r fill A k) ((source S q).withPrefix n (i.val+1)) (width i) b

theorem output_law (b : Bool) :
    probOut S e fill A k q b =
      Repeated.Guard.average (Repeated.Guard.out S (Repeated.Guard.programs e fill A k q)) b := by
  apply select_average (fun (i : Slot q) _ ↦ terminalLaw S e b i) (outAt e fill A k)
  intro i u r
  exact Path.output_law ((source S q).withPrefix n (i.val+1)) (viewer e u r fill A k)
    (width i) b

theorem expense_eq :
    expense (probH S e fill A k q) (probE S e fill A k q) (probOut S e fill A k q) =
      Repeated.Guard.cost S (Repeated.Guard.programs e fill A k q) := by
  simp only [Repeated.Guard.cost, expense, diff, hk_law, se_law, output_law]

variable {S e k q} {K : Keys P} {tail : Fork.Tail P n}

theorem identity (v : Two.Consistent S K) (ok : Series.PolicyOpen tail)
    (queries : Game.QueryBound (Series.player tail) (q+1))
    (prior : ∀ᵐ x ∂draws S q, Repeated.Guard.Ready K e k tail x) :
    let A := Series.player tail
    (generate q K e).controller.source.game.ki (SingleChallenge.law (draws S q) (uniform n)) A k =
      |Repeated.Guard.factor q *
        (4 * (diff (probH S e fill A k q) + diff (probE S e fill A k q)) +
          diff (probOut S e fill A k q))| := by
  intro A
  rw [Repeated.Guard.identity v (Repeated.Guard.realizes_ready v fill ok queries prior) ok queries]
  simp only [A, diff, hk_law, se_law, output_law]

theorem bound_ready (v : Two.Consistent S K) (ok : Series.PolicyOpen tail)
    (queries : Game.QueryBound (Series.player tail) (q+1))
    (prior : ∀ᵐ x ∂draws S q, Repeated.Guard.Ready K e k tail x) :
    let A := Series.player tail
    (generate q K e).controller.source.game.ki (SingleChallenge.law (draws S q) (uniform n)) A k ≤
      Repeated.Guard.factor q *
        expense (probH S e fill A k q) (probE S e fill A k q) (probOut S e fill A k q) := by
  intro A
  rw [expense_eq]
  exact Repeated.Guard.reduce v (Repeated.Guard.realizes_ready v fill ok queries prior)
    ok queries

theorem bound (v : Two.Consistent S K) (ok : Series.PolicyOpen tail)
    (queries : Game.QueryBound (Series.player tail) (q+1))
    (cover : ∀ u, Series.CoveredQueries u tail) (e : P.SK ↪ Bits n) (k : Nat) :
    let A := Series.player tail
    (generate q K e).controller.source.game.ki (SingleChallenge.law (draws S q) (uniform n)) A k ≤
      Repeated.Guard.factor q *
        expense (probH S e fill A k q) (probE S e fill A k q) (probOut S e fill A k q) := by
  intro A
  rw [expense_eq]
  exact Repeated.Guard.bound v fill ok queries cover e k

end Proofs.BeeKEM.Security.Cost.Repeat.Guard
