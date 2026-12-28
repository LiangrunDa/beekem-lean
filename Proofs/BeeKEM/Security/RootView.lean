module

public import Proofs.BeeKEM.Security.Batch
public import Proofs.BeeKEM.Security.IdealSecret

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Root

open MeasureTheory IdealSecret

abbrev Origin (P : Suite) := P.PK × Pair P
abbrev Seed (P : Suite) (n : Nat) := Origin P × Bits n

variable {P : Suite} {n : Nat}

structure Test (P : Suite) (n : Nat) where
  count : Nat
  run : P.PK → P.PK → Bits n → Public P count → (Fin count → P.DK) →
    (Fin count → P.Coins) → Bool

def candidate (encode : P.SK ↪ Bits n) (b : Bool) (s : Seed P n) : Bits n :=
  if b then encode s.1.2.2 else s.2

def Test.accept (T : Test P n) (encode : P.SK ↪ Bits n) (b : Bool)
    (t : Tape P (Seed P n) T.count) : Bool :=
  T.run t.1.1.1 t.1.1.2.1 (candidate encode b t.1) (view t) t.2.2.1 t.2.2.2

structure Delivery (P : Suite) (n : Nat) where
  count : Nat
  encode : P.SK ↪ Bits n
  filler : P.SK
  observe : P.PK → Version P → Bits n → Bool

namespace Delivery

variable (D : Delivery P n)

def context (b : Bool) : Context P (Seed P n) where
  count := D.count
  parent s _ := s.1.2.1
  message s _ real := if real then s.1.2.2 else D.filler
  observe s _ v := D.observe s.1.1 v (candidate D.encode b s)

def test : Test P n where
  count := D.count
  run initial root z p keys coins :=
    D.observe initial (p.pack root (encrypt (P := P) keys D.filler coins)) z

theorem legal (length : P.SK → Nat) (fixed : ∀ x, length x = length D.filler) (b : Bool) :
    ((D.context b).nike true).count = D.count ∧ (D.context b).se.count = D.count ∧
    (D.context b).se.EqualLength length :=
  ⟨rfl, rfl, (D.context b).se_length _ (fun s _ ↦ fixed s.1.2.2)⟩

theorem public_only (b : Bool) (t : Tape P (Seed P n) D.count) :
    (D.context b).accept false false t = D.test.accept D.encode b t := rfl

end Delivery

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
  [MeasurableSpace P.Coins] (ν : ∀ r, Measure (Tape P (Seed P n) r))

noncomputable def game (encode : P.SK ↪ Bits n) (T : Test P n) (b : Bool) : ℝ :=
  (ν T.count).real {t | T.accept encode b t = true}

namespace Delivery

variable (D : Delivery P n)

noncomputable def cost (b : Bool) : ℝ :=
  Hybrid.gap (hkr ν) ((D.context b).nike true) + Hybrid.gap (cpa ν) (D.context b).se

theorem switch (b : Bool) :
    |outcome ν (D.context b) true true - game ν D.encode D.test b| ≤ D.cost ν b :=
  abs_sub_le _ (outcome ν (D.context b) false true) _

theorem bound :
    |outcome ν (D.context true) true true - outcome ν (D.context false) true true| ≤
      D.cost ν true + Hybrid.gap (game ν D.encode) D.test + D.cost ν false := by
  refine (abs_sub_le _ (game ν D.encode D.test false) _).trans (add_le_add ?_ ?_)
  · exact (abs_sub_le _ (game ν D.encode D.test true) _).trans
      (add_le_add (D.switch ν true) le_rfl)
  · rw [abs_sub_comm]
    exact D.switch ν false

end Delivery

end Proofs.BeeKEM.Security.Batch.Root
