module

public import Proofs.BeeKEM.Security.CommonPackSyntaxPacking
public import Proofs.BeeKEM.Security.LiveBroadcastCommon

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax

open IdealSecret Live.Growing.RepeatedRecovery

structure BatchCase (m : Nat) where
  first : User m
  second : User m
  guests : List (User m)
  distinct : (first :: second :: guests).Nodup
  early : Nat
  turns : Nat
  watch : Watch

namespace BatchCase

open Broadcast.CommonRound

variable {Ω : Type} {P : Suite} {m q B N n W : Nat} (C : BatchCase m)

def steps := Broadcast.requests C.first C.second C.guests C.early C.turns C.watch

def capacity := Broadcast.capacity C.guests.length C.early C.turns

theorem length : C.steps.length ≤ C.capacity + 1 := Broadcast.length ..

theorem nonempty : C.steps ≠ [] := by
  simp [steps,Broadcast.requests,Broadcast.expose]

abbrev Key (m : Nat) := User m × Nat × Nat

def code : Key m := (C.first,C.early,C.guests.length)

def mask (q : Nat) (a : Key m) := (menu a.1 a.2.1 a.2.2 q).mask 0

theorem valid (room : C.capacity ≤ q) (D : Data (User m) Ω P n)
    (f : Transform Ω n) (k : Nat) (x : Ω) (y : Nat → Bits n) (w : Nat → Bool) :
    let t := (D.derived f).game.run (Growing.play C.steps (fun _ ↦ true)) k w (x,y)
    Game.Accept k true t → ValidMask (all m) k (Public.visible t) (mask q C.code) := by
  intro t win
  have run := Broadcast.derived D f k C.early C.turns C.watch C.distinct w (x,y) (fun _ ↦ true)
  have h : Range C.first C.early C.guests.length t := range_of_reached run
  exact h.valid ((Broadcast.CommonRound.capacity _ _ C.turns).trans
    (Nat.succ_le_succ room)) (Timing.actual_derived D k (x,y) w _ f) win.1

variable (cases : Fin N → BatchCase m)

def form := lines fun i ↦ (cases i).steps

def codes := ((List.finRange N).map fun i ↦ (cases i).code).dedup

def width := (codes cases).length

theorem width_le : width cases ≤ N := by
  simpa only [width,codes,List.length_map,List.length_finRange] using
    List.Sublist.length_le (List.dedup_sublist (l :=
      (List.finRange N).map fun i ↦ (cases i).code))

def assigned (i : Fin B) : Key m :=
  (codes cases)[i.val]?.getD (0,0,0)

theorem assigned_hit (size : width cases ≤ B) (i : Fin N) :
    ∃ j : Fin B, assigned cases j = (cases i).code := by
  have seen : (cases i).code ∈ codes cases :=
    List.mem_dedup.mpr (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  obtain ⟨z,hz⟩ := List.mem_iff_get.mp seen
  refine ⟨⟨z.val,z.isLt.trans_le size⟩,?_⟩
  unfold assigned
  rw [List.getElem?_eq_getElem z.isLt]
  exact hz

theorem bound (room : ∀ i, (cases i).capacity ≤ q) : (form cases).limit ≤ q+1 :=
  lines_limit (fun i ↦ (cases i).length.trans (Nat.succ_le_succ (room i)))

theorem allows (pick : Response (User m) P n → Fin N)
    (guess : Fin N → Live.Wave.Round.Judge (User m) P n) :
    (form cases).Allows (fun y ↦ Growing.play (cases (pick y)).steps (guess (pick y)) y) :=
  lines_allows (fun _ ↦ nonempty _) pick guess

theorem check (F : Feature m q W) (pos : 0 < B) (size : width cases ≤ B)
    (room : ∀ i, (cases i).capacity ≤ q) :
    (form cases).checkAll F (all m) B = true := by
  refine check_lines _ _ _ pos (fun j ↦ mask q (assigned cases j))
    (reference m) Data.unchanged () (fun _ _ ↦ false) (fun _ ↦ false) ?_
  intro i k _ t win
  obtain ⟨j,hit⟩ := assigned_hit cases size i
  refine ⟨j,?_⟩
  rw [hit]
  exact (cases i).valid (room i) (reference m) Data.unchanged k ()
    (fun _ _ ↦ false) (fun _ ↦ false) win

end BatchCase
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax
