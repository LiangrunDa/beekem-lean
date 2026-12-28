module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesCheck
public import Proofs.BeeKEM.Security.PhaseRenewBranchPaths

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Live.Wave Wide Wide.Select Wide.Select.Common.Pack

variable {m n k r e j o c d : Nat} {P : Suite}
    {a b x y u : User m} {xs work : List (User m)}
    {t w : Row (User m)} {rows : List (Row (User m))}
    {g : DAG} {s : View} {qs pre post : List (Query (User m))}

open Renew.BranchRule
open IdealSecret

structure Agenda (m c : Nat) where
  leader : User m
  second : User m
  guests : List (User m)
  r : Nat
  work : List (User m)
  good : (leader :: second :: guests).Nodup
  members : work ⊆ leader :: second :: guests
  common : base guests = c

namespace Agenda

variable (C : Agenda m c)

def line := requests C.leader C.second C.guests C.r C.work

def size := cost C.guests.length C.r C.work.length

theorem length : C.line.length = C.size := LocalCycles.length _ _ _ _ _

theorem nonempty : C.line ≠ [] := LocalCycles.nonempty _ _ _ _ _

theorem checked : Renew.BranchRule.check (policy m c) none [] (Syntax.line C.line) = true := by
  have test := LocalCycles.checked C.good C.members C.r
  rw [C.common] at test
  exact test

theorem follows (b : Bool) :
    Follows (policy m c) none [] (Syntax.linear (R := Live.Wave.Response (User m) P n) b C.line) := by
  let y : Live.Wave.Response (User m) P n := .inr none
  have yes : (Syntax.line C.line).Allows
      (Growing.play (P := P) (n := n) C.line (fun _ ↦ b) y) :=
    Syntax.allows_perform _ _ _ C.nonempty
  rw [←Syntax.linear_eq] at yes
  exact follows_of_check C.checked yes

end Agenda

variable {A : Wide.Player P n m} {L : Agenda m c → Prop}

def Schedules (L : Agenda m c → Prop) (A : Wide.Player P n m) : Prop :=
  ∀ y rs b, Renew.BranchRule.Route (A y) rs b → ∃ C, L C ∧ rs = C.line

namespace Schedules

theorem allowed (ok : Schedules L A) : Allowed (policy m c) A := by
  let : Nonempty (Live.Wave.Response (User m) P n) := ⟨.inr none⟩
  intro initial
  apply follows_routes
  intro rs b path
  obtain ⟨C,_,rfl⟩ := ok _ _ _ path
  exact C.follows b

theorem bound (ok : Schedules L A) (short : ∀ C, L C → C.size ≤ d) : Game.QueryBound A d := by
  let : Nonempty (Live.Wave.Response (User m) P n) := ⟨.inr none⟩
  intro y
  apply within_routes
  intro rs b path
  obtain ⟨C,chosen,rfl⟩ := ok _ _ _ path
  exact C.length.le.trans (short C chosen)

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : SingleChallenge.Coins Ω (Bits n))

theorem reached (ok : Schedules L A) :
    ∃ C, L C ∧ Reached C.leader C.second C.guests C.r C.work
      ((D.derived f).game.run A k w ω) := by
  obtain ⟨rs,b,path,eq⟩ := run_route (D.derived f).game A k ω w
  obtain ⟨C,chosen,rfl⟩ := ok _ _ _ path
  refine ⟨C,chosen,?_⟩
  rw [eq,Syntax.linear_eq]
  exact LocalCycles.reached D f k w ω (fun _ ↦ b) C.good C.members C.r

theorem original (ok : Schedules L A) :
    ∃ C, L C ∧ Reached C.leader C.second C.guests C.r C.work
      (D.controller.source.game.run A k w ω) := by
  rw [← D.original_run]
  exact ok.reached D Data.unchanged k w ω

theorem safe (ok : Schedules L A) (room : ∀ C, L C → 0 < k ∧ k ≤ C.r) :
    let t := (D.derived f).game.run A k w ω
    BeePred t.dag k t.log := by
  obtain ⟨C,here,all⟩ := ok.reached D f k w ω
  exact all.safe_iff.mpr (.inr (room C here))

end Schedules

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
