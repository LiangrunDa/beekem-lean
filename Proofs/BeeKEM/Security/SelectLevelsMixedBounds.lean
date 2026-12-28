module

public import Mathlib.Data.Finset.Sum

public import Proofs.BeeKEM.Security.SelectLevelsMixedDenied

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Mixed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Neighborhood (Coord)
open Finset

variable {b : Nat}

theorem priced {k : Nat} {i : Slot q} {t : Transcript (User m)} (hh : 0 < h)
    (len : t.log.length ≤ q+1) (hit : Screen.Accept k i.val t) :
    price h (Cover.touched i t.log) ≤ (h+1)^(q-1) := by
  obtain ⟨u,c,ask⟩ := hit.2.1
  obtain ⟨v,up⟩ := hit.2.2
  have few := Cover.count_marked i t.log u v c ask up
  exact pattern_bound _ hh (by omega)

open Cover (touched)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (i : Slot q)
    (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "V" => Data.derivedFinal D f B k w (x,y)
local notation "tr" => Public.visible (Y)
local notation "E" => Evidence.byLog q h k (tr)

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective (table x))
include limit room inj

variable (pos : 0 < b)
local notation "C" => menu m hh pos i

theorem rejected_of_denied (bad : Denied q h k i (tr)) : (C).rejected hh k i (tr) := by
  refine ⟨bad.1,fun yes ↦ bad.2.ne (found_deep hh K e f k i x y w B limit room inj pos yes),?_⟩
  have no := blocked hh K e f k i x y w B limit room inj bad
  exact fun clean ↦ Wallet.blocked_iff.mp no (clean.down (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

theorem bounds :
    (Denied q h k i (tr) → ((C).groups hh k).omitted hh k i x (tr)) ∧
    (((C).groups hh k).omitted hh k i x (tr) → Denied q h k i (tr) ∨ Over q h k b i (tr)) := by
  obtain ⟨lo,hi⟩ := (C).account hh K e f k i x y w B limit room
  refine ⟨fun bad ↦ lo (rejected_of_denied hh K e f k i x y w B limit room inj pos bad),?_⟩
  intro bad
  have no : (C).rejected hh k i (tr) :=
    (hi bad).resolve_right fun v ↦ v.1 ⟨0,same_eq inj⟩
  rcases ((E).optimal_le i).lt_or_eq with lt|eq
  · exact .inl ⟨no.1,lt⟩
  exact .inr ⟨no.1,eq,lt_of_not_ge fun paid ↦ no.2.1
    (found hh K e f k i x y w B limit room inj pos eq paid)⟩

theorem exact_of_price
    (cheap : Screen.Accept k i.val (tr) → (E).optimal.keep i = h →
      price h (touched i (tr).log) ≤ b) :
    ((C).groups hh k).omitted hh k i x (tr) ↔ Denied q h k i (tr) := by
  obtain ⟨lo,hi⟩ := bounds hh K e f k i x y w B limit room inj pos
  exact ⟨fun hit ↦ (hi hit).resolve_right fun p ↦ p.2.2.not_ge (cheap p.1 p.2.1),lo⟩

theorem exact_of_budget (enough : (h+1)^(q-1) ≤ b) :
    ((C).groups hh k).omitted hh k i x (tr) ↔ Denied q h k i (tr) :=
  exact_of_price hh K e f k i x y w B limit room inj pos fun hit _ ↦
    (priced (t := tr) (i := i) hh (limit.length ((D).derived f).game k w (x,y)) hit).trans enough

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Mixed
