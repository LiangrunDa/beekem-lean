module

public import Proofs.BeeKEM.Security.CommonCostBitReader

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor.BitReader

open Cost (Tick)
open Cost.Exposed (AnswerTo)
open IdealSecret

variable {U σ τ : Type} {P : Suite} {n d q v p : Nat}
    (V : BitReader U n σ τ) (A : Actor U (AnswerTo U P n) σ)

def supply (s : Nat × σ) (r : Bool ⊕ Request U) (y : AnswerTo U P n) :
    Tick (Nat × AnswerTo U P n) :=
  match r,y with
  | .inr (.challenge u c), .inr (some z) =>
    let a := V.start s.2 u c
    let next := V.read s.1 a.value z
    let val := V.finish next.value.2
    ⟨(next.value.1,.inr (some val.value)),a.steps+next.steps+val.steps+10⟩
  | _,_ => ⟨(s.1,y),4⟩

theorem remaining (s : Nat × σ) (r : Bool ⊕ Request U) (y : AnswerTo U P n) :
    (V.supply s r y).value.1 ≤ s.1 := by
  unfold supply
  split
  · exact V.left _ _ _
  · exact le_rfl

theorem observed (s : Nat × σ) (u : U) (c : Nat) (z : Bits n) :
    let f := fun w ↦ (V.supply (P := P) s (.inr (.challenge u c)) (.inr (some w))).value
    ∃ a : Finset (Fin n), a.card + (f z).1 ≤ s.1 ∧
      ∀ w : Bits n, (∀ i ∈ a, w i = z i) → f w = f z := by
  obtain ⟨a,small,same⟩ := V.support s.1 (V.start s.2 u c).value z
  refine ⟨a,small,fun w agree ↦ ?_⟩
  simp only [supply,same w agree]

def proxy (d : Nat) : Actor U (AnswerTo U P n) (Nat × σ) where
  boot y :=
    let a := A.boot y
    ⟨(d,a.value),a.steps+2⟩
  move s := A.move s.2
  resume s y :=
    let a := A.move s.2
    let b := V.supply s a.value y
    let t := A.resume s.2 b.value.2
    ⟨(b.value.1,t.value),a.steps+b.steps+t.steps+5⟩

theorem support_compile (d fuel : Nat) (s : Nat × σ) :
    Public.BitCost ((V.proxy A d).compile fuel s) s.1 := by
  induction fuel generalizing s with
  | zero => trivial
  | succ fuel ih =>
    rw [Actor.compile]
    cases eq : ((V.proxy A d).move s).value with
    | inl => trivial
    | inr req =>
      intro y
      have ask : (A.move s.2).value = .inr req := eq
      refine ⟨(V.supply s (A.move s.2).value y).value.1,V.remaining _ _ _,?_,ih _⟩
      rintro u c z rfl rfl
      obtain ⟨a,small,same⟩ := V.observed (P := P) s u c z
      rw [ask]
      refine ⟨a,small,fun w agree ↦ ?_⟩
      simp only [proxy,ask,same w agree]

theorem reads (d fuel : Nat) : Public.ReadsBits ((V.proxy A d).player fuel) d :=
  fun _ ↦ V.support_compile A d fuel _

theorem reached {i : Nat} {s : Nat × σ} (past : (V.proxy A d).Reached i s) :
    A.Reached i s.2 ∧ s.1 ≤ d := by
  induction past with
  | start y => exact ⟨.start y,le_rfl⟩
  | after _ asked y ih => exact ⟨.after ih.1 asked _, (V.remaining _ _ y).trans ih.2⟩

def supplyCost (d v : Nat) := v+cost d v+v+10

theorem supply_steps (cheap : V.Within v) (s : Nat × σ) (le : s.1 ≤ d)
    (r : Bool ⊕ Request U) (y : AnswerTo U P n) :
    (V.supply s r y).steps ≤ supplyCost d v := by
  unfold supply
  split
  · have fee : cost s.1 v ≤ cost d v := Nat.add_le_add_right (Nat.mul_le_mul_right _ le) 2
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (cheap.start _ _ _)
      ((V.read_steps cheap _ _ _).trans fee)) (cheap.finish _)) 10
  · exact Nat.le_trans (by decide : 4 ≤ 10) (Nat.le_add_left _ _)

def extraCost (d v p : Nat) := p+supplyCost d v+p+5

theorem within (cheap : V.Within v) (active : A.Within q p) (d : Nat) :
    (V.proxy A d).Within q (extraCost d v p) where
  boot y := Nat.add_le_add ((active.boot y).trans (Nat.le_add_left _ _)) (by decide : 2 ≤ 5)
  move i s past room := by
    have fee := active.move i _ (V.reached A past).1 room
    exact fee.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  resume i s r past room asked y := by
    obtain ⟨old,le⟩ := V.reached A past
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (active.move i s.2 old room.le) (V.supply_steps cheap s le _ y))
      (active.resume i _ r old room asked _)) 5

theorem extra_poly {d v p : Nat → Nat} (pd : PolyBound d) (pv : PolyBound v)
    (pp : PolyBound p) : PolyBound (fun z ↦ extraCost (d z) (v z) (p z)) :=
  let fee := ((pv.add (cost_poly pd pv)).add pv).add (PolyBound.const 10)
  ((pp.add fee).add pp).add (PolyBound.const 5)

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor.BitReader
