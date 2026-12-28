module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesBinary
public import Proofs.BeeKEM.Security.LiveAdaptiveLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles.Meter

open Growing Live.Wave Wide Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Cost (Tick)
open IdealSecret

variable {m n q d u : Nat} {P : Suite}

namespace Binary

open MeasureTheory SingleChallenge

variable {a b x : User m} {xs : List (User m)} {r : Nat}

def recent : Observe P n m → Tick (Bits n)
  | [] => ⟨fun _ ↦ false,2⟩
  | y :: ys =>
    match secret y with
    | some v => ⟨v,3⟩
    | none =>
      let tail := recent ys
      ⟨tail.value,tail.steps+4⟩

theorem recent_value (h : Observe P n m) :
    (recent h).value = (received h).head?.getD (fun _ ↦ false) := by
  induction h with
  | nil => rfl
  | cons y ys ih =>
    rw [recent,received,List.filterMap_cons]
    cases eq : secret y with
    | some => rfl
    | none => exact ih

theorem recent_reverse (h : Observe P n m) : (recent h.reverse).value = last h := by
  rw [recent_value,last,received,received,List.filterMap_reverse,List.head?_reverse]

theorem recent_steps (h : Observe P n m) : (recent h).steps ≤ 4*h.length + 2 := by
  induction h with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [recent,List.length_cons]
    split <;> dsimp only <;> omega

variable (P : Suite) (n : Nat) (good : (a :: b :: xs).Nodup) (r d : Nat)

def program : Program P (n+1) m where
  first := a
  second := b
  xs := xs
  good := good
  wait := r
  rounds := d
  select h :=
    let z := recent h
    let choice := select (words m (n+1)) z.value (a :: b :: xs)
    ⟨choice.value.getD ⟨a,List.mem_cons_self⟩,z.steps+choice.steps+5⟩
  finish h :=
    let z := recent h
    ⟨z.value 0,z.steps+2⟩

theorem value : (program P n good r d).player =
    lottery a b xs r d (picker a b xs (n+1)) (fun z ↦ z 0) := by
  have pick : (program P n good r d).pick = fun h ↦ picker a b xs (n+1) (last h) := by
    funext h
    simp only [Program.pick,program,recent_reverse,picker]
  have vote : (program P n good r d).judge = fun h ↦ last h 0 := by
    funext h
    exact congrFun (recent_reverse h) 0
  rw [Program.player,pick,vote]
  rfl

def allowance (m n q : Nat) := 4*(q+1) + (m+1)*(7*(n+1)+7) + 12

theorem allowance_poly {m n q : Nat → Nat} (pm : PolyBound m) (pn : PolyBound n)
    (pq : PolyBound q) : PolyBound (fun z ↦ allowance (m z) (n z) (q z)) :=
  (((PolyBound.const 4).mul (pq.add (PolyBound.const 1))).add
    ((pm.add (PolyBound.const 1)).mul
      (((PolyBound.const 7).mul (pn.add (PolyBound.const 1))).add (PolyBound.const 7)))).add
    (PolyBound.const 12)

theorem within (enough : cost xs.length r d ≤ q) :
    (program P n good r d).Within q (allowance m n q) := by
  refine ⟨enough,?_⟩
  intro h len
  have users : (a :: b :: xs).length ≤ m+1 := by simpa [User] using good.length_le_card
  have found := select_steps (words m (n+1)) (recent h).value (a :: b :: xs)
  have small := Nat.mul_le_mul_right (7*(n+1)+7) users
  have old := recent_steps h
  simp only [program,allowance]
  constructor <;> omega

variable {P n} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1)) (k : Nat)

theorem reaches (room : m+1 ≤ 2^(n+1)) (wait : 0 < k ∧ k ≤ r)
    (who : Nat → User m) (members : ∀ i < d, who i ∈ a :: b :: xs) :
    0 < (law μ (uniform (n+1))).real {ω |
      let T := (D.derived f).game.run (program P n good r d).player k (fun _ ↦ false) ω
      names T = pattern d who ∧ Game.Accept k true T} := by
  rw [value]
  exact attainable μ D f good k r d _ _ (.inr wait) who
    (fun i hi ↦ ⟨label (n+1) (who i),pick_of_mem room (members i hi)⟩) ⟨fun _ ↦ true,rfl⟩

theorem chance (wait : 0 < k ∧ k ≤ r) (who : Nat → User m) :
    (law μ (uniform (n+1))).real {ω |
      let T := (D.derived f).game.run (program P n good r d).player k (fun _ ↦ false) ω
      names T = pattern d who ∧ Game.Accept k true T} =
      mass (picker a b xs (n+1)) who d * (1/2) := by
  rw [value,scored μ D f good k r d _ _ (.inr wait) who]
  rw [Growing.RepeatedRecovery.Broadcast.Adaptive.bit_uniform]

end Binary

end LocalCycles.Meter
end Proofs.BeeKEM.Security.Live.Phase
