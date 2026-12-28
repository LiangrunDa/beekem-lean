module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling Online)
open Pack.Labeling (Palette Site Limits Buckets)
open HeldOut (Trace)
open Joint (limits)

open Pack (throughRow Serial)
open Phase.LocalCycles (policy)
open Phase.Renew (chosen read)
open IdealSecret SingleChallenge

variable {m q k n c e lo hi : Nat} {i : Wide.Slot q}
    {x y t : Trace m} {u : User m} {qs ys : List (Query (User m))}

open LocalCycles (Agenda Reached Ordered history base Row)
open Renew.BranchRule (Route run_route)

variable {Ω : Type} {P : Suite} {r d N : Nat}
    {A : Wide.Player P n m} {a b : User m} {xs work : List (User m)}
    {g : DAG} {rs : List (Row (User m))}

def Routes (A : Wide.Player P n m) : Prop :=
  ∀ y acts z, Renew.BranchRule.Route (A y) acts z → ∃ c, ∃ C : Agenda m c, acts = C.line

theorem routes_of_fixed {L : Agenda m c → Prop} (ok : LocalCycles.Schedules L A) :
    Routes A := by
  intro y acts z path
  obtain ⟨C,_,eq⟩ := ok y acts z path
  exact ⟨_,C,eq⟩

theorem routes_program (C : LocalCycles.Meter.Program P n m) : Routes C.player :=
  routes_of_fixed (LocalCycles.schedule C.good C.wait C.rounds C.pick C.judge)

theorem early_only (track : Ordered a b xs r g rs)
    (lo : 3 < e) (hi : e ≤ base xs) (up : IsUpdate (history a b xs r rs) e) :
    e = base xs := by
  obtain ⟨u,h⟩ := up
  rcases List.mem_append.mp h with start | late
  · rcases LocalCycles.setup_or_new start with first | found | bad | ⟨_,bad⟩
    · have ids := (Growing.Recovery.initial_update first).2
      omega
    · exact (Query.update.inj found).2
    · contradiction
    contradiction
  obtain ⟨t,ht,mem⟩ := LocalCycles.in_records.mp late
  have lt := (track.valid _ ht).late
  have le := (Finset.mem_Ico.mp ((t.rotations r u e).mp mem).2).1
  omega

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n))

theorem Routes.reached (ok : Routes A) :
    ∃ c, ∃ C : Agenda m c, Reached C.leader C.second C.guests C.r C.work
      ((D.derived f).game.run A k w ω) := by
  obtain ⟨rs,z,path,eq⟩ := run_route (D.derived f).game A k ω w
  obtain ⟨c,C,rfl⟩ := ok _ _ _ path
  refine ⟨c,C,?_⟩
  rw [eq,Pack.Syntax.linear_eq]
  exact LocalCycles.reached D f k w ω (fun _ ↦ z) C.good C.members C.r

theorem Routes.narrow (ok : Routes A)
    (win : Game.Accept k true ((D.derived f).game.run A k w ω)) :
    Narrow q k 3 1 ((D.derived f).game.run A k w ω) := by
  obtain ⟨_,C,records,_,log,track⟩ := ok.reached D f k w ω
  have real := Timing.actual_derived D k ω w A f
  have order := Pack.serial_derived D f A k w ω
  have key := track.permitted
  rw [←log] at key
  have valid := (key.trace order (Opening.chronology D f A k w ω) real).valid
    (q := q) (use := Common.all m) order real win.1
  refine narrow_one (c := base C.guests) (by unfold base; omega) valid ?_
  rw [log]
  exact fun _ ↦ early_only track

theorem Routes.stage (ok : Routes A) (J : Partition (q+1) N) (u : Seed n N (q+1))
    (bit : Bool) (win : Game.Accept k true
      (Public.visible ((D.derived f).game.run (Phase.stage J k u A) k (fun _ ↦ bit) ω))) :
    Narrow q k 3 1
      (Public.visible ((D.derived f).game.run (Phase.stage J k u A) k (fun _ ↦ bit) ω)) := by
  let i := (ticket n N (q+1) u).1
  let p := truncate ((J.ord i).trans (J.le i)) (ticket n N (q+1) u).2
  have capture := game_capture D f A k p bit (J.ord i) ω
  exact ((ok.narrow D f k _ _ (capture.score.mp win)).hide capture).visible

open Phase.Auto (Cuts)

theorem checked {P : Nat → Suite} {bits m q h N : Nat → Nat} {J : Cuts q N}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} (ok : ∀ z tag, Routes (A z tag)) :
    Checked J hh K e f A (fields bits m q N) (.shorter 1) := by
  intro z j _ u
  apply few (L := 3)
  rintro _ ⟨win,draw,bit,rfl⟩
  exact (ok z (Derived.tags draw.1)).stage (generate _ _ _ (hh z) (K z) (e z))
    (f z) j draw (J z) u bit win

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
