module

public import Proofs.BeeKEM.PPT.Frontier.CutFinal
public import Proofs.BeeKEM.Security.PhaseTrafficBandsGroups

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ScreenLog

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Levels.Survives
open Phase.Traffic Phase.Learning

variable {M Q k e a : Nat} {t : Transcript (User M)}

theorem all_of_grouped (serial : Pack.Serial 1 t.log) (log : Timing.EntryLog t.dag t.log)
    (clean : Common.clear Q (Common.all M) k t = true) (groups : Bands.Grouped e Q k t.log) :
    Bands.Mirror.Test e Q k t :=
  ⟨clean, Bands.Mirror.min_of_enough serial clean (groups.enough log _)⟩

theorem all_of_few_serial (serial : Pack.Serial 1 t.log) (log : Timing.EntryLog t.dag t.log)
    (clean : Common.clear Q (Common.all M) k t = true)
    (few : (Scan.leaks t.log).toFinset.card ≤ e) : Bands.Mirror.Test e Q k t :=
  all_of_grouped serial log clean (Bands.Grouped.of_card Q k few)

theorem all_of_few (real : Replayed t) (log : Timing.EntryLog t.dag t.log)
    (clean : Common.clear Q (Common.all M) k t = true)
    (few : (Scan.leaks t.log).toFinset.card ≤ e) : Bands.Mirror.Test e Q k t :=
  all_of_few_serial real.serial log clean few

theorem least_atSlot (i : Wide.Slot Q) (t : Transcript (User M)) :
    Neighborhood.Sub (Common.least Q (Common.all M) (Focus.atSlot i t))
      (Common.least Q (Common.all M) t) := by
  have weak := Focus.maps i t
  apply Common.least_minimal ((Phase.rostered_iff weak _ _).mp (Common.least_rostered _ _ _))
  rintro j ⟨⟨x,b,on,hit⟩,up⟩
  exact Common.least_target ⟨⟨x,b,on,(Focus.ask.mp hit).2⟩,(Phase.changes weak).identity.mp up⟩

theorem plain_atSlot (serial : Pack.Serial 1 t.log) (i : Wide.Slot Q) (b : Bands.Book M Q e) :
    Bands.plain (Focus.atSlot i t) b = Bands.plain t b := by
  have next : Pack.Serial 1 (Focus.atSlot i t).log := Pieces.chosen_serial i serial
  refine congrArg₂ Mask.mk rfl (funext fun j ↦ ?_)
  change (Bands.plain (Focus.atSlot i t) b).row j = (Bands.plain t b).row j
  rw [Bool.eq_iff_iff, Bands.plain_row b next, Bands.plain_row b serial]
  simp only [(Phase.changes (Focus.maps i t)).update]

theorem candidate_atSlot (serial : Pack.Serial 1 t.log) (i : Wide.Slot Q)
    (b : Bands.Mirror.Index M Q e) :
    Bands.Mirror.candidate (Focus.atSlot i t) b = Bands.Mirror.candidate t b := by
  rw [Bands.Mirror.candidate_eq, Bands.Mirror.candidate_eq, plain_atSlot serial]

theorem mirror_atSlot (serial : Pack.Serial 1 t.log) (full : Bands.Mirror.Test e Q k t)
    (i : Wide.Slot Q) : Bands.Mirror.Test e Q k (Focus.atSlot i t) := by
  have next : Pack.Serial 1 (Focus.atSlot i t).log := Pieces.chosen_serial i serial
  obtain ⟨b,sub,wallet⟩ := (Bands.Mirror.fits_iff serial).mpr full
  refine (Bands.Mirror.fits_iff next).mp ⟨b,?_⟩
  rw [Bands.Mirror.Fits, candidate_atSlot serial]
  have small := least_atSlot i t
  exact ⟨⟨fun x mark ↦ sub.1 x (small.1 x mark),fun j mark ↦ sub.2 j (small.2 j mark)⟩,
    (Phase.outsideWallet_iff (Focus.maps i t) _ _).mp wallet⟩

theorem each_of_all (serial : Pack.Serial 1 t.log) (full : Bands.Mirror.Test e Q k t) :
    Pieces.Each Q k e a t :=
  fun i ↦ .inl (mirror_atSlot serial full i)

theorem each_of_few_serial (serial : Pack.Serial 1 t.log) (log : Timing.EntryLog t.dag t.log)
    (clean : Common.clear Q (Common.all M) k t = true)
    (few : (Scan.leaks t.log).toFinset.card ≤ e) : Pieces.Each Q k e a t :=
  each_of_all serial (all_of_few_serial serial log clean few)

theorem each_of_few (real : Replayed t) (log : Timing.EntryLog t.dag t.log)
    (clean : Common.clear Q (Common.all M) k t = true)
    (few : (Scan.leaks t.log).toFinset.card ≤ e) : Pieces.Each Q k e a t :=
  each_of_few_serial real.serial log clean few

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ScreenLog
