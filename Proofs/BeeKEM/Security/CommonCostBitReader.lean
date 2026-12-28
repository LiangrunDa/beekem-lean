module

public import Proofs.BeeKEM.Security.SelectCostActorLayout
public import Proofs.BeeKEM.Security.LivePublicBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor

open Cost (Tick)
open IdealSecret

structure BitReader (U : Type) (n : Nat) (σ τ : Type) where
  start : σ → U → Nat → Tick τ
  query : τ → Tick (Option (Fin n))
  record : τ → Bool → Tick τ
  finish : τ → Tick (Bits n)

namespace BitReader

variable {U σ τ : Type} {n v : Nat} (V : BitReader U n σ τ)

structure Within (v : Nat) : Prop where
  start : ∀ s u c, (V.start s u c).steps ≤ v
  query : ∀ a, (V.query a).steps ≤ v
  record : ∀ a b, (V.record a b).steps ≤ v
  finish : ∀ a, (V.finish a).steps ≤ v

def read : Nat → τ → Bits n → Tick (Nat × τ)
  | 0, a, _ => ⟨(0,a),2⟩
  | d+1, a, z =>
    let q := V.query a
    match q.value with
    | none => ⟨(d+1,a),q.steps+4⟩
    | some j =>
      let b := V.record a (z j)
      let y := read d b.value z
      ⟨y.value,q.steps+b.steps+y.steps+8⟩

theorem support (d : Nat) (a : τ) (z : Bits n) :
    ∃ s : Finset (Fin n), s.card + (V.read d a z).value.1 ≤ d ∧
      ∀ w : Bits n, (∀ i ∈ s, w i = z i) → (V.read d a w).value = (V.read d a z).value := by
  induction d generalizing a with
  | zero => exact ⟨∅,le_rfl,fun _ _ ↦ rfl⟩
  | succ d ih =>
    cases eq : (V.query a).value with
    | none => exact ⟨∅,by simp only [read,eq,Finset.card_empty,Nat.zero_add,le_refl],
        fun w _ ↦ by simp only [read,eq]⟩
    | some j =>
      obtain ⟨s,small,fixed⟩ := ih (V.record a (z j)).value
      refine ⟨insert j s,?_,?_⟩
      · simp only [read,eq]
        have one := Finset.card_insert_le j s
        omega
      · intro w same
        simp only [read,eq,same j (Finset.mem_insert_self j s)]
        exact fixed w fun i hi ↦ same i (Finset.mem_insert_of_mem hi)

theorem left (d : Nat) (a : τ) (z : Bits n) : (V.read d a z).value.1 ≤ d := by
  obtain ⟨s,small,_⟩ := V.support d a z
  exact (Nat.le_add_left _ s.card).trans small

def cost (d v : Nat) := d*(v+v+8)+2

theorem read_steps (cheap : V.Within v) (d : Nat) (a : τ) (z : Bits n) :
    (V.read d a z).steps ≤ cost d v := by
  induction d generalizing a with
  | zero => simp [read,cost]
  | succ d ih =>
    have query := cheap.query a
    simp only [read,cost,Nat.succ_mul d] at ih ⊢
    cases eq : (V.query a).value with
    | none =>
      dsimp only
      omega
    | some j =>
      have record := cheap.record a (z j)
      have tail := ih (V.record a (z j)).value
      dsimp only
      omega

theorem cost_poly {d v : Nat → Nat} (pd : PolyBound d) (pv : PolyBound v) :
    PolyBound (fun z ↦ cost (d z) (v z)) :=
  (pd.mul ((pv.add pv).add (PolyBound.const 8))).add (PolyBound.const 2)

end BitReader

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor
