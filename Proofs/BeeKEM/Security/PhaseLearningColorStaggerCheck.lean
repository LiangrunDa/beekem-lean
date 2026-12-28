module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerRun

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

variable {L R : Nat}

def freshRows (q L c : Nat) (qs : List (Query (User m))) : Finset (Wide.Slot q) :=
  Finset.univ.filter fun i : Wide.Slot q ↦
    L < i.val+1 ∧ i.val+1 ≤ c ∧ i.val+1 ∈ (Scan.updates qs).map Prod.snd

theorem mem_freshRows :
    i ∈ freshRows q L c qs ↔ L < i.val+1 ∧ i.val+1 ≤ c ∧ IsUpdate qs (i.val+1) := by
  simp only [freshRows,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_map,IsUpdate]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨⟨a,j⟩,mem,eq⟩
    change j = i.val+1 at eq
    subst j
    exact ⟨a,Scan.mem_updates.mp mem⟩
  exact fun ⟨a,up⟩ ↦ ⟨(a,i.val+1),Scan.mem_updates.mpr up,rfl⟩

def check (q k L R : Nat) (x : Trace m) : Bool :=
  (List.range (max L (q+1)+1)).any fun c ↦
    decide (L ≤ c) && Common.fits (Common.all m) k x (region q c x) &&
      decide ((freshRows q L c x.log).card ≤ R)

theorem clamp (q L c : Nat) (x : Trace m) :
    region q (min c (max L (q+1))) x = region q c x := by
  unfold region
  refine congrArg (Relay.mask m) (funext fun j ↦ Bool.eq_iff_iff.mpr ?_)
  rw [chosen_iff,chosen_iff (c := c)]
  exact or_congr (by have := j.isLt; omega) Iff.rfl

theorem check_iff : check q k L R x = true ↔ Narrow q k L R x := by
  simp only [check,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    Common.fits_iff]
  constructor
  · rintro ⟨b,_,⟨lb,localOK⟩,size⟩
    exact ⟨b,lb,localOK,_,size,fun _ lo hi h ↦ mem_freshRows.mpr ⟨lo,hi,h⟩⟩
  rintro ⟨b,lb,localOK,S,size,all⟩
  refine ⟨min b (max L (q+1)),by omega,⟨by omega,?_⟩,?_⟩
  · rw [clamp]
    exact localOK
  refine (Finset.card_le_card ?_).trans size
  intro j h
  obtain ⟨lo,hi,up⟩ := mem_freshRows.mp h
  exact all j lo (hi.trans (min_le_left _ _)) up

open Phase.Auto (Cuts)

section

variable {P : Nat → Suite} {bits m q h N L : Nat → Nat} {J : Cuts q N}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

def Passes (L : Nat → Nat) (R : Nat) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → ∀ w ω,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let T := (D.derived (f z)).game.run (A z (Derived.tags ω.1)) k w ω
    Game.Accept k true T → check (q z) k (L z) R T = true

theorem passes_of_routes (ok : ∀ z tag, Routes (A z tag)) :
    Passes (fun _ ↦ 3) 1 hh K e f A := by
  intro z k _ w ω D T win
  exact check_iff.mpr ((ok z _).narrow D (f z) k w ω win)

theorem Passes.checked (ok : Passes L R hh K e f A) :
    Checked J hh K e f A (fields bits m q N) (.shorter R) := by
  intro z k hk u
  apply few (L := L z)
  rintro _ ⟨win,ω,bit,rfl⟩
  let i := (ticket (bits z) (N z) (q z+1) u).1
  let p := truncate (((J z).ord i).trans ((J z).le i)) (ticket (bits z) (N z) (q z+1) u).2
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  have cap := game_capture D (f z) (A z (Derived.tags ω.1)) k p bit ((J z).ord i) ω
  exact ((check_iff.mp (ok z k hk _ _ (cap.score.mp win))).hide cap).visible

end

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
