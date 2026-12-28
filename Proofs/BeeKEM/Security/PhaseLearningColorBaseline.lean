module

public import Proofs.BeeKEM.Security.PhaseLearningColorPalette

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

open Neighborhood (Coord)

variable {m q : Nat}

theorem coords_nodup (m q : Nat) : (coords m q).Nodup := by
  refine List.Nodup.append ((List.nodup_finRange _).map Sum.inl_injective)
    ((List.nodup_finRange _).map Sum.inr_injective) ?_
  intro i left right
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp left
  obtain ⟨y,_,bad⟩ := List.mem_map.mp right
  contradiction

namespace Limits

variable (L : Limits m q) (base : Site m q → Bool)

def change (c : Coord m q) : Bool :=
  if base (L.atSite c) then !(L.high c) else L.low c

def keep (c : Coord m q) : Bool :=
  if base (L.atSite c) then L.low c else !(L.high c)

def errors : List (Coord m q) := (coords m q).filter (L.change base)

theorem mem_errors (c : Coord m q) : c ∈ L.errors base ↔ L.change base c = true := by
  simp only [errors,List.mem_filter,mem_coords,true_and]

theorem errors_card : (L.errors base).toFinset.card = (L.errors base).length :=
  List.toFinset_card_of_nodup ((coords_nodup _ _).filter _)

theorem sound_iff :
    L.Sound ↔ ∀ c, L.change base c = true → L.keep base c = true → False := by
  unfold Sound change keep
  apply forall_congr'
  intro c
  cases base (L.atSite c) <;> cases L.low c <;> cases L.high c <;> decide

def edit (mark : Site m q → Bool) (s : Site m q) : Bool :=
  if mark s then !(base s) else base s

theorem edit_iff (mark : Site m q → Bool) : L.Fits (edit base mark) ↔
    ∀ c, (L.change base c = true → mark (L.atSite c) = true) ∧
      (mark (L.atSite c) = true → L.keep base c = true → False) := by
  unfold Fits change keep edit
  apply forall_congr'
  intro c
  cases base (L.atSite c) <;> cases L.low c <;> cases L.high c <;>
    cases mark (L.atSite c) <;> decide

theorem of_errors {mark : Site m q → Bool} (sound : L.Sound)
    (eq : ∀ c, mark (L.atSite c) = true ↔ c ∈ L.errors base) :
    L.Fits (edit base mark) := by
  refine (L.edit_iff base mark).mpr fun c ↦ ⟨(eq c).mpr ∘ (L.mem_errors base c).mpr,?_⟩
  intro on
  exact (L.sound_iff base).mp sound c ((L.mem_errors base c).mp ((eq c).mp on))

theorem minimal {mark : Site m q → Bool} (ok : L.Fits (edit base mark))
    (c : Coord m q) (mem : c ∈ L.errors base) : mark (L.atSite c) = true :=
  ((L.edit_iff base mark).mp ok c).1 ((L.mem_errors base c).mp mem)

end Limits

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
