module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalUnique

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Ordinal

open Turns (atSlot)

variable {b : User m} {r : Transcript (User m)} {c : Nat}

def required (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  (need hh i t).image (key t)

def blocked (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  (avoid k i t).image (key t)

def agrees (hh : 0 < h) (k : Nat) (i : Slot q) (r t : Transcript (User m)) :=
  Disjoint (required hh i r) (blocked k i t)

theorem invert :
    (named m q).invert hh k i t = (required hh i t).image number := by
  ext u
  rw [Encoder.invert,change_iff,required,image_image]
  simp only [named_label,mem_image,Function.comp_apply,true_and,Bool.false_eq_true,
    false_and,and_false,exists_false,or_false]

theorem keep : (named m q).keep hh k i t = (blocked k i t).image number := by
  ext u
  rw [Encoder.keep,change_iff,blocked,image_image]
  simp only [named_label,mem_image,Function.comp_apply,true_and,Bool.false_eq_true,
    false_and,and_false,exists_false,or_false]

theorem labels_agree :
    Disjoint ((named m q).invert hh k i r) ((named m q).keep hh k i t) ↔ agrees hh k i r t := by
  rw [invert,keep,disjoint_image number_inj,agrees]

theorem coord_iff : agrees hh k i r t ↔
    ∀ c ∈ need hh i r, ∀ d ∈ avoid k i t, key r c ≠ key t d := by
  rw [agrees,required,blocked,disjoint_left]
  constructor
  · exact fun ok c hc d hd eq ↦ ok (mem_image.mpr ⟨c,hc,eq⟩) (mem_image_of_mem _ hd)
  intro all u yes no
  obtain ⟨c,hc,rfl⟩ := mem_image.mp yes
  obtain ⟨d,hd,eq⟩ := mem_image.mp no
  exact all c hc d hd eq.symm

theorem self_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    agrees hh k i t t ↔ Cuts.Full hh k i t := by
  rw [coord_iff,full_iff run hit,disjoint_left]
  constructor
  · exact fun all c yes no ↦ all c yes c no rfl
  intro free c yes d no eq
  exact free yes ((key_inj run (valid_need run hit yes) (valid_avoid run hit no) eq).symm ▸ no)

theorem consistent_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (named m q).consistent hh k i t ↔ Cuts.Full hh k i t :=
  labels_agree.trans (self_iff run hit)

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
