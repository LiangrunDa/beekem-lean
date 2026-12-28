module

public import Proofs.BeeKEM.Security.SelectLevelsReserveCap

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
variable {α : Type} [Policy U α]

open Collect (Bag learn cached charge)

variable (fill : P.SK) (c : α) (k : Nat) (C : Actor U (Response U P n) σ)

def forward (s : σ) (j : Nat) (l : Bag P) (r : Request U) (y : Response U P n) :
    Tick (Collect.State U P σ) :=
  let z := Veil.trim (Narrow.top U k) 0 r y
  let t := C.resume s (FirstKey.answer (cached fill l) r z)
  ⟨⟨j,(probe c r z).map Prod.fst,l,t.value⟩,t.steps⟩

def resume (t : Collect.State U P σ) (y : Response U P n) : Tick (Collect.State U P σ) :=
  match t.waiting, t.left with
  | some x, j =>
    ⟨⟨j,none,learn t.keys (Veil.trim (Narrow.top U k) 0 (.compromise x) y),t.localState⟩,1⟩
  | none, 0 => ⟨t,1⟩
  | none, j+1 =>
    match (C.move t.localState).value with
    | .inl _ => ⟨t,1⟩
    | .inr r => forward fill c k C t.localState j t.keys r y

def machine (q : Nat) (base : Bag P) : Actor U (Response U P n) (Collect.State U P σ) where
  boot y := ⟨⟨q,none,base,(C.boot y).value⟩,(C.boot y).steps+base.length+6⟩
  move t := ⟨Collect.move C t,(C.move t.localState).steps+8⟩
  resume t y :=
    let a := resume fill c k C t y
    ⟨a.value,(C.move t.localState).steps + a.steps + charge k t.keys.length + 2⟩

theorem waiting (base : Bag P) (q j d : Nat) (x : U) (l : Bag P) (s : σ) :
    let B := machine fill c k C q base
    B.compile (d+1) ⟨j,some x,l,s⟩ = .ask (.compromise x) (fun y ↦
      B.compile d ⟨j,none,learn l (Veil.trim (Narrow.top U k) 0 (.compromise x) y),s⟩) := by
  dsimp only
  rw [Actor.compile]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
