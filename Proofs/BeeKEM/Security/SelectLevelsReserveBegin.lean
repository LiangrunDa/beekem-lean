module

public import Proofs.BeeKEM.Security.SelectLevelsReservePrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Collect (Bag learn cached charge)

abbrev Begin (U : Type) (P : Suite) (n : Nat) (σ : Type) :=
  (U × List U × Bag P × Response U P n) ⊕ (Bag P × σ)

variable (xs : List U) (B : Bag P → Actor U (Response U P n) σ)

def booting (y : Response U P n) (l : Bag P) : List U → Tick (Begin U P n σ)
  | [] => let a := (B l).boot y
          ⟨.inr (l,a.value),a.steps+6⟩
  | x::rest => ⟨.inl (x,rest,l,y),6⟩

def beginMachine : Actor U (Response U P n) (Begin U P n σ) where
  boot y := let a := booting B y [] xs
            ⟨a.value,a.steps+xs.length⟩
  move
    | .inl (x,_,_,_) => ⟨.inr (.compromise x),2⟩
    | .inr (l,s) => let a := (B l).move s
                    ⟨a.value,a.steps+2⟩
  resume
    | .inl (_,rest,l,hello), y =>
      let a := booting B hello (learn l y) rest
      ⟨a.value,a.steps+4⟩
    | .inr (l,s), y => let a := (B l).resume s y
                       ⟨.inr (l,a.value),a.steps+4⟩

theorem compile_active (q : Nat) (l : Bag P) (s : σ) :
    (beginMachine xs B).compile q (.inr (l,s)) = (B l).compile q s := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    rw [Actor.compile,Actor.compile]
    have eq : ((beginMachine xs B).move (.inr (l,s))).value = ((B l).move s).value := rfl
    rw [eq]
    cases ((B l).move s).value with
    | inl => rfl
    | inr r => exact congrArg (Strategy.ask r) (funext fun y ↦ ih _)

theorem compile_booting (q : Nat) (ys : List U) (l : Bag P) (hello : Response U P n) :
    (beginMachine xs B).compile (ys.length+q) (booting B hello l ys).value =
      start (fun b ↦ (B b).player q hello) ys l := by
  induction ys generalizing l with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    exact compile_active xs B q l _
  | cons x ys ih =>
    rw [List.length_cons,Nat.succ_add,Actor.compile]
    exact congrArg (Strategy.ask (.compromise x)) (funext fun y ↦ ih (learn l y))

theorem prefix_code (q : Nat) :
    (beginMachine xs B).player (xs.length+q) = preload xs (fun l ↦ (B l).player q) :=
  funext fun y ↦ compile_booting xs B q xs [] y

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
