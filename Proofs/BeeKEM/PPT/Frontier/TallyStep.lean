module

public import Proofs.BeeKEM.PPT.Frontier.TallyGrid

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

open Copies

namespace Tally

variable {M Q H N : Nat} {P : Suite} {K : Keys P} {x y : Draw P M Q H}
    {hh : 0 < H} {c : Coord M Q}

variable {τ : Type} {e : P.SK ↪ Bits N} {decode : Bits N → P.SK}

theorem tags_eq (h : Apart hh c x y) : Derived.tags y = Derived.tags x := by
  funext j
  simp only [Derived.tags,h.rows]

theorem test_iff (C : Policy P M Q N τ) (hh : 0 < H) (c : Coord M Q)
    (enc : P.DK → Bits N) (parse : Function.LeftInverse decode e)
    (fill : P.SK) (k : Nat) (pad : Bits N) (b : Bool)
    (u : Bank P M Q) (s t : Plain.Reserve P N M Q H)
    (room : Nat.clog 2 (Q+2) < H) (valid : Wide.Valid K s.1.1.1)
    (agree : Apart hh c s.1.1.1 t.1.1.1) (read : t.1.1.2 = s.1.1.2) :
    test C hh c enc fill k pad b u t = true ↔ Game.Accept k true
      (mapped_output hh K e (Derived.transform enc decode) k
        (fun x ↦ hidden u (C (Derived.tags x)) fill k) pad b (Copies.pick c) s) := by
  have go : Select.Matches (m := M) (q := Q) (h := H) (Select.derived enc) e
      (Derived.transform enc decode) := Select.derived_matches enc parse
  rw [test, tags_eq agree, recorded _ valid agree e _ _ _ _ _ _ _ (Copies.bound u _ fill k) room,
    read, checked k (mapped_bound go _ _ _ _ _ _ (Copies.bound u _ fill k) room valid _)]
  exact mapped_watch go c hh fill k _ pad (Copies.bound u _ fill k) (silent u _ fill k) room valid _

theorem step (C : Policy P M Q N τ) (hh : 0 < H) (c : Coord M Q)
    (enc : P.DK → Bits N) (parse : Function.LeftInverse decode e) (fill : P.SK)
    (k : Nat) (pad : Bits N) (b : Bool) (s t : Plain.Reserve P N M Q H)
    (z w : Batch.Pair P) (room : Nat.clog 2 (Q+2) < H) (valid : Wide.Valid K s.1.1.1)
    (ok : K.sk z.1 = z.2) :
    replay C hh c enc fill k pad b (finSumFinEquiv c).val
        (put s (location hh c) (z.1,w.2)) t =
      replay C hh c enc fill k pad b ((finSumFinEquiv c).val+1)
        (put s (location hh c) z) (put t (location hh c) w) := by
  have good := fresh_valid s (location hh c) z valid ok
  have self : Apart hh c (put s (location hh c) z).1.1.1 (put s (location hh c) z).1.1.1 :=
    ⟨rfl,rfl,fun _ _ ↦ rfl⟩
  apply Bool.eq_iff_iff.mpr
  simp only [replay,put_mix]
  rw [test_iff _ _ _ _ parse _ _ _ _ _ _ _ room good (put_pair hh s c z w) rfl,
    test_iff _ _ _ _ parse _ _ _ _ _ _ _ room good self rfl]

end Tally

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
