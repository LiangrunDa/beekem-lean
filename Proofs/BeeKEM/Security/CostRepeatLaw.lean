module

public import Proofs.BeeKEM.Security.CostRepeatProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat

open MeasureTheory Live IdealSecret
open _root_.Proofs.BeeKEM.Security.Live.Repeated

variable {P : Suite} {n q : Nat} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Batch.Path.Sources P Unit)

noncomputable def branchLaw (n : Nat) (i : Slot q) : Measure (Branch P n i) :=
  (Averaging.draw 1 2).prod (((source S q).withPrefix n (i.val + 1)).samples n (width i))

instance (n : Nat) (i : Slot q) : IsProbabilityMeasure (branchLaw S n i) := by
  unfold branchLaw
  infer_instance

noncomputable def terminalLaw (e : P.SK ↪ Bits n) (b : Bool) (i : Slot q) :
    Measure (Terminal P n i) :=
  ((Batch.Root.outputLaw S.root e b).prod ((source S q).withPrefix n (i.val+1)).side).prod
    (Measure.pi fun j ↦ Batch.Root.extras S.pairs S.keys S.coins (width i j))

instance (e : P.SK ↪ Bits n) (b : Bool) (i : Slot q) :
    IsProbabilityMeasure (terminalLaw S e b i) := by
  unfold terminalLaw Batch.Root.outputLaw Batch.Root.extras
  infer_instance

scoped instance sideSpace : ∀ i : Slot q, MeasurableSpace (Side P n i) :=
  fun _ ↦ inferInstance

noncomputable def coins (n q : Nat) : Measure (Choice (Branch (q := q) P n)) :=
  mix (fun (i : Slot q) _ ↦ branchLaw S n i)

instance (n q : Nat) : IsProbabilityMeasure (coins S n q) := by
  unfold coins
  infer_instance

noncomputable def publicCoins (e : P.SK ↪ Bits n) (q : Nat) (b : Bool) :
    Measure (Choice (Terminal (q := q) P n)) :=
  mix (fun (i : Slot q) _ ↦ terminalLaw S e b i)

instance (e : P.SK ↪ Bits n) (q : Nat) (b : Bool) :
    IsProbabilityMeasure (publicCoins S e q b) := by
  unfold publicCoins
  infer_instance

variable (e : P.SK ↪ Bits n) (fill : P.SK) (A : Game.Player Bool (Pair.Response P n)) (k q : Nat)

noncomputable def probH (b : Bool) : ℝ :=
  (coins S n q).real {x | (runHK e fill A k b x).value = true}

noncomputable def probE (b : Bool) : ℝ :=
  (coins S n q).real {x | (runSE e fill A k b x).value = true}

noncomputable def probOut (b : Bool) : ℝ :=
  (publicCoins S e q b).real {x | (runOutput e fill A k x).value = true}

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

scoped instance sideCountable : ∀ i : Slot q, Countable (Side P n i) :=
  fun _ ↦ inferInstance

scoped instance sideSingles : ∀ i : Slot q, MeasurableSingletonClass (Side P n i) :=
  fun _ ↦ inferInstance

theorem coins_uniform (i : Slot q) (u : Bool) :
    (coins S n q).real {x | x.1 = i ∧ x.2.1 = u} = 1 / (2 * ((q+1 : Nat) : ℝ)) :=
  uniform_position (fun j _ ↦ branchLaw S n j) i u

theorem public_uniform (b : Bool) (i : Slot q) (u : Bool) :
    (publicCoins S e q b).real {x | x.1 = i ∧ x.2.1 = u} = 1 / (2 * ((q+1 : Nat) : ℝ)) :=
  uniform_position (fun j _ ↦ terminalLaw S e b j) i u

theorem hk_law (b : Bool) :
    probH S e fill A k q b = average (hk S (programs e fill A k q)) b := by
  apply mix_average (fun (i : Slot q) _ ↦ branchLaw S n i) (runHK e fill A k)
  intro i u
  exact Path.hkr_law (viewer e fill A k i u) ((source S q).withPrefix n (i.val+1)) (width i) b

theorem se_law (b : Bool) :
    probE S e fill A k q b = average (se S (programs e fill A k q)) b := by
  apply mix_average (fun (i : Slot q) _ ↦ branchLaw S n i) (runSE e fill A k)
  intro i u
  exact Path.cpa_law (viewer e fill A k i u) ((source S q).withPrefix n (i.val+1)) (width i) b

theorem output_law (b : Bool) :
    probOut S e fill A k q b = average (out S (programs e fill A k q)) b := by
  apply mix_average (fun (i : Slot q) _ ↦ terminalLaw S e b i) (fun _ ↦ runOutput e fill A k)
  intro i u
  exact Path.output_law ((source S q).withPrefix n (i.val+1)) (viewer e fill A k i u)
    (width i) b

theorem expense_eq :
    expense (probH S e fill A k q) (probE S e fill A k q) (probOut S e fill A k q) =
      cost S (programs e fill A k q) := by
  rw [show probH S e fill A k q = _ from funext (hk_law S e fill A k q),
    show probE S e fill A k q = _ from funext (se_law S e fill A k q),
    show probOut S e fill A k q = _ from funext (output_law S e fill A k q)]
  rfl

end Proofs.BeeKEM.Security.Cost.Repeat
