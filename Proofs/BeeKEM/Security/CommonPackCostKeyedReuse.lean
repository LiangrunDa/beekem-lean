module

public import Proofs.BeeKEM.Security.CommonPackCostKeyedDirectory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Neighborhood (Coord)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Route.Meter (Dispatch)
open Pack.Meter (UnitCode)

namespace Reuse

variable {P : Suite} {α : Type} {m q h B : Nat}

def compare (a b : α) : Dispatch α Action :=
  .same a b (.emit (.set false)) (.emit .consult)

def start (α : Type) (u : User m) : Dispatch (Initial α u) Action :=
  if h : 1 < u.val then
    compare (.inr ⟨⟨0,Nat.zero_lt_succ _⟩,by change 0 < u.val; omega⟩)
      (.inr ⟨⟨1,by omega⟩,h⟩)
  else .emit .consult

def source (s : Slot q) (l : Fin h) (a : α ⊕ User m) : Dispatch (Earlier α m h s) Action :=
  if hs : 0 < s.val then
    let j : {i : Slot q // i < s} := ⟨⟨s.val-1,by omega⟩,by
      change s.val-1 < s.val
      omega⟩
    compare (.inr (.inr (j,l))) (Sum.elim Sum.inl (fun u ↦ .inr (.inl u)) a)
  else .emit .consult

theorem start_size (α : Type) (u : User m) : (start α u).nodes ≤ 3 := by
  unfold start
  split
  · exact Nat.le_refl 3
  · exact (by decide : 1 ≤ 3)

theorem source_size (s : Slot q) (l : Fin h) (a : α ⊕ User m) :
    (source s l a).nodes ≤ 3 := by
  unfold source
  split
  · exact Nat.le_refl 3
  · exact (by decide : 1 ≤ 3)

def directory (B : Nat) (l : Fin h) (w : Slot q → α ⊕ User m) :
    Directory α m q h B 3 where
  initial := Panel.make (fun _ u ↦ start α u) (fun _ ↦ start_size α)
  publish := Panel.make (fun _ s ↦ source s l (w s)) (fun _ s ↦ source_size s l (w s))

def original (q B : Nat) (l : Fin h) (a : User m) : Directory Empty m q h B 3 :=
  directory B l (fun _ ↦ Sum.inr a)

def exported (m q B : Nat) (l : Fin h) : Directory (Slot q) m q h B 3 :=
  directory B l (fun s ↦ Sum.inl s)

variable (l : Fin h) (w : Slot q → α ⊕ User m) (D : Block m q B) (t : α → P.PK)
    (T : Table P m q h) (i : Fin B)

theorem test (x : Bool) (p : Prop) [Decidable p] :
    Action.value x (if p then .set false else .consult) = if p then false else x := by
  by_cases hp : p <;> simp only [hp,↓reduceIte] <;> rfl

theorem first (u : User m) :
    ((directory B l w).policy P D t).first T i u =
      if hu : 1 < u.val then
        if T (init 0) = T (init ⟨1,by omega⟩) then false else D.table.initial i u
      else D.table.initial i u := by
  simp only [Policy.first,Directory.policy,directory,Panel.decide,Panel.fetch_make]
  unfold start
  split
  · simp only [compare,Dispatch.value,Sum.elim_inr]
    exact test _ _
  · rfl

theorem row (s : Slot q) (xs : List (Query (User m))) :
    ((directory B l w).policy P D t).row T i s xs =
      if hs : 0 < s.val then
        if T (focus ⟨s.val-1,by omega⟩ l) =
          Sum.elim t (fun a ↦ T (init a)) (w s) then false
        else D.table.read i s (D.slice s xs)
      else D.table.read i s (D.slice s xs) := by
  simp only [Policy.row,Directory.policy,directory,Panel.decide,Panel.fetch_make]
  unfold source
  split
  · cases hw : w s with
    | inl a =>
      simp only [compare,Dispatch.value,Sum.elim_inr,Sum.elim_inl,Function.uncurry_apply_pair]
      exact test _ _
    | inr a =>
      simp only [compare,Dispatch.value,Sum.elim_inr,Sum.elim_inl,Function.uncurry_apply_pair]
      exact test _ _
  · rfl

end Reuse

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter
