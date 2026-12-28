module

public import Proofs.BeeKEM.Security.OracleUnaryCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

namespace Unary

abbrev Tests (A : Nat → Type) := ∀ z, Program (A z)

variable {A X : Nat → Type} {n : Nat → Nat}
    {M : ∀ z, Machine (A z) (X z)} {G : ∀ z, Generator (X z)}
    {v : Programs A} {H : Programs A → Prop}

def Efficient (price : ∀ z, A z → Nat → Prop) (t : Tests A) : Prop :=
  ∃ b, PolyBound b ∧ ∀ z, (t z).Within (price z) (b z)

def Secure (rate : ∀ z, Program (A z) → ℝ) (price : ∀ z, A z → Nat → Prop)
    (H : Tests A → Prop) : Prop :=
  ∀ a, H a → Efficient price a → Negligible (fun z ↦ ENNReal.ofReal (rate z (a z)))

def slice (v : Programs A) (n : Nat → Nat) (z : Nat) (i : Fin (n z)) : Program (A z) :=
  v z (i.val+1)

def translate (M : ∀ z, Machine (A z) (X z)) (G : ∀ z, Generator (X z))
    (pos : ∀ z, 0 < n z) (v : Programs A) : Tests A :=
  fun z ↦ (M z).single (slice v n z) (pos z) (G z)

def image (M : ∀ z, Machine (A z) (X z)) (G : ∀ z, Generator (X z))
    (pos : ∀ z, 0 < n z) (H : Programs A → Prop) : Tests A → Prop :=
  fun a ↦ ∃ v, H v ∧ Fast (fun z ↦ (M z).price) v ∧ a = translate M G pos v

theorem sample_fast (gen : Generator.Fast G) (pos : ∀ z, 0 < n z) (pn : PolyBound n)
    {w : Nat → Nat} (pw : PolyBound w) :
    Generator.Fast (fun z ↦ Machine.samples (pos z) (w z) (G z)) := by
  let idx : ∀ z, Generator (Fin (n z)) := fun z ↦ ⟨_,pos z,fun i ↦ ⟨i,1⟩⟩
  have cheap : Generator.Fast idx :=
    ⟨pn.clog_two,_,PolyBound.const 1,fun _ _ ↦ le_rfl⟩
  exact cheap.both (((bits_fast pw).both gen).both (bits_fast pw))

theorem efficient (gen : Generator.Fast G) (pos : ∀ z, 0 < n z) (pn : PolyBound n)
    (pm : PolyBound fun z ↦ (M z).fee) (ok : Fast (fun z ↦ (M z).price) v) :
    Efficient (fun z ↦ (M z).price) (translate M G pos v) := by
  obtain ⟨r,pr,cheap⟩ := ok
  have bound (z : Nat) (i : Fin (n z)) : (slice v n z i).Within (M z).price (r z) :=
    cheap z _ (Nat.succ_pos _)
  have pw : PolyBound (fun z ↦ budget (slice v n z)) :=
    Cost.poly_of_le pr fun z ↦ budget_le _ fun i ↦ (bound z i).1
  have hs := sample_fast gen pos pn pw
  obtain ⟨s,ps,atMost⟩ := hs.cost
  have p := ((PolyBound.const 8).mul hs.short).add
    ((ps.add (Machine.work_poly pn pr pm)).add (PolyBound.const 2))
  exact ⟨_, (p.add (PolyBound.const 8)).add ((pr.add pm).add pm),
    fun z ↦ (M z).single_within (bound z) (pos z) (atMost z)⟩

end Unary

end Proofs.BeeKEM.Security.Oracle.RandomBits
