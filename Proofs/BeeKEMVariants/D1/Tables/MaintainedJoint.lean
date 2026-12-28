module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedPrefix
public import Proofs.BeeKEMVariants.D1.Tables.MaintainedReceipt

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {Q : Nat} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {φ : Slots M} {tape : Fin Q → Input M} {w : Network M} {msg : Input M}
    {n : Nat} {q : Fin Q}

abbrev Homes (M : Nat) := Fin M → Permit.Home (Fin M)

structure Local (M : Nat) where
  sites : Network M
  homes : Homes M

def founder : Ledger.Decision (Fin M) → Option (Fin M)
  | .create x => some x
  | _ => none

def update (homes : Homes M) (after : Network M) (made : Option (Fin M)) :
    Input M → Homes M
  | .quiet => match made with
    | some x => Function.update homes x {homes x with first := true}
    | none => homes
  | .publish e _ => Function.update homes e.author ((homes e.author).sent e)
  | .deliver x as =>
    match receipt after (.deliver x as) with
    | some t => Function.update homes x ((homes x).accept x t.event t.inside t.delta)
    | none => homes

def Local.push (l : Local M) (made : Option (Fin M)) (m : Input M) : Local M :=
  let after := step l.sites m
  ⟨after,update l.homes after made m⟩

def run (φ : Slots M) (made : Fin Q → Option (Fin M)) (tape : Fin Q → Input M) (n : Nat) :=
  ((List.finRange Q).take n).foldl (fun l b ↦ Local.push l (made b) (tape b))
    ⟨fun x ↦ blank M (φ x 0),fun _ ↦ Permit.blank (Fin M)⟩

def creation (b : Fin Q) := founder ((tr.idx b).plan (tr.cmd b))

def localAt (φ : Slots M) (tape : Fin Q → Input M) (n : Nat) :=
  run φ (creation tr) tape n

theorem update_eq (homes : Homes M) {d : Ledger.Decision (Fin M)}
    (src : Supplied g φ msg d) :
    update homes w (founder d) msg = Permit.advance homes (receipt w msg) d := by
  cases d with
  | publish e =>
    change msg = .publish e _ at src
    rw [src]
    rfl
  | receive x i =>
    obtain ⟨as,rfl,_⟩ := src
    cases hit : receipt w (.deliver x as) <;> simp only [update,Permit.advance,hit]
  | _ =>
    change msg = .quiet at src
    rw [src]
    rfl

theorem joint_next (b : Fin Q) (src : Fits tr φ tape b.val)
    (send : Supplied (tr.idx b).state.hist φ msg ((tr.idx b).plan (tr.cmd b))) :
    update (Home.cache tr b.val) (step (cache φ tape b.val) msg) (creation tr b) msg =
      Home.cache tr (b.val+1) := by
  rw [creation,update_eq _ send]
  have valid := (maintained tr b.val b.isLt.le src).1
  rw [← tr.old] at valid
  cases cmd : tr.cmd b with
  | inl bit =>
    rw [Home.cache_step,Home.advance,cmd]
    rfl
  | inr req =>
    rw [cmd] at send
    have deliver := permit_source (r := req) valid send
    rw [← cmd]
    exact (Home.any_supply tr cmd (by rw [cmd]; exact deliver)).symm

theorem local_step (φ : Slots M) (tape : Fin Q → Input M) (b : Fin Q) :
    localAt tr φ tape (b.val+1) =
      (localAt tr φ tape b.val).push (creation tr b) (tape b) := by
  simp only [localAt,run,Home.segment,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem joint (n : Nat) (le : n ≤ Q) (src : Fits tr φ tape n) :
    localAt tr φ tape n = ⟨cache φ tape n,Home.cache tr n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    have old := src.before tr n.le_succ
    rw [show n+1 = b.val+1 from rfl,local_step,ih b.isLt.le old,cache_step,Local.push]
    dsimp only
    rw [joint_next tr b old (src b n.lt_succ_self)]

end BeeKEMVariants.Dynamic.Maintained
