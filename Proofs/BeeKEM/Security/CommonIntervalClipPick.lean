module

public import Proofs.BeeKEM.Security.CommonIntervalClipCode
public import Proofs.BeeKEM.Security.CommonIntervalSubmenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.RowCode

open Lottery.Retry (Dense failed)
open Finset

variable {m q w a k cut : Nat} {t : Transcript (User m)} {use : Access m}
    {mark : User m → Bool} {key : Grouping.Labels q} {C : Menu m q w}

abbrev Vectors (q w : Nat) := Fin w → Slot q → Bool

def values (C : Menu m q w) : Vectors q w := fun i ↦ (C.mask i).row

def pattern (V : Vectors q w) (s : RowCode q) (i : Fin w) := test s (V i)

def Renamed (V : Vectors q w) (C : Menu m q w) (key : Grouping.Labels q) : Prop :=
  ∀ i, (C.mask i).row = V i ∘ key

theorem self (C : Menu m q w) : Renamed (values C) C id := fun _ ↦ rfl

def complete (q : Nat) : Vectors q (1 * 2^(q+1)) :=
  values (Grouping.allUsers 0 (id : Grouping.Labels q)).menu

theorem allUsers (m : Nat) (key : Grouping.Labels q) :
    Renamed (complete q) (Grouping.allUsers m key).menu key := fun _ ↦ rfl

variable {V : Vectors q w}

theorem Renamed.check (ok : Renamed V C key) (mark : User m → Bool)
    (cut k : Nat) (use : Access m) (t : Transcript (User m)) :
    Sample.check (clipped mark cut C) k use t = pattern V (pull (build q mark cut k use t) key) := by
  funext i
  rw [pattern, pull_test, ← ok i, Bool.eq_iff_iff, valid]
  exact fits_iff ..

def length (q a : Nat) := a * ((q+2)^2+1)

theorem long (q : Nat) (pos : 0 < a) : 0 < length q a := Nat.mul_pos pos (Nat.succ_pos _)

structure Pick (V : Vectors q w) (a : Nat) where
  pos : 0 < a
  seed : Fin (w ^ length q a)
  ok : ∀ s : RowCode q, Dense a (pattern V s) → seed ∉ failed (pattern V s) (length q a)

theorem exists_pick (V : Vectors q w) (size : 0 < w) (pos : 0 < a) :
    Nonempty (Pick V a) := by
  have few : (univ.image (pattern V)).card < 2^((q+2)^2+1) := by
    apply card_image_le.trans_lt
    rw [card_univ, RowCode.card]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  obtain ⟨seed, ok⟩ := Submenu.seed_exists _ pos size few
  exact ⟨pos, seed, fun s ↦ ok _ (mem_image_of_mem _ (mem_univ s))⟩

variable (P : Pick V a)

def Pick.menu (C : Menu m q w) : Menu m q (length q a) :=
  C.draw (long q P.pos) P.seed

theorem Pick.hit (ok : Renamed V C key)
    (dense : ¬ Sample.scarce (clipped mark cut C) k use t a) :
    Hit (P.menu C) mark cut k use t := by
  rw [hit_iff]
  apply Bool.eq_true_of_not_eq_false
  intro miss
  have fail := (Sample.failed_iff (clipped mark cut C) k use (long q P.pos) t P.seed).mp miss
  have many := not_not.mp dense
  rw [ok.check] at fail many
  exact P.ok _ many fail

theorem Pick.sound (yes : Hit (P.menu C) mark cut k use t) :
    Hit C mark cut k use t := by
  obtain ⟨r, good⟩ := yes
  exact ⟨finFunctionFinEquiv.symm P.seed r, good⟩

theorem Pick.transfer (ok : Renamed V C key)
    (few : Sample.scarce (clipped mark cut (P.menu C)) k use t (length q a)) :
    Sample.scarce (clipped mark cut C) k use t a :=
  of_not_not fun dense ↦ (Submenu.chosen_iff ..).mp (hit_iff.mp (P.hit ok dense)) few

theorem compact (C : Menu m q w) (pos : 0 < a) :
    ∃ N : Menu m q (length q a), ∀ mark cut k use t,
      (¬ Sample.scarce (clipped mark cut C) k use t a → Hit N mark cut k use t) ∧
      (Hit N mark cut k use t → Hit C mark cut k use t) := by
  obtain ⟨P⟩ := exists_pick (values C) ((Nat.zero_le _).trans_lt C.fallback.isLt) pos
  exact ⟨P.menu C, fun _ _ _ _ _ ↦ ⟨P.hit (self C), P.sound⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.RowCode
