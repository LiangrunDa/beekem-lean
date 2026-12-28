module

public import Proofs.BeeKEMVariants.D1.Paths.Access

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Ring

variable {α β γ A : Type} {Q M n i j k : ℕ} {x : Fin M} {q : Fin Q}
  {e : ℕ → Fin Q} {w : Wallet Q β} {s : Book (Option β)}

structure Matches (e : ℕ → Fin Q) (w : Wallet Q β) (s : Book (Option β)) : Prop where
  size : w.tags.size = Q
  cells : w.ring = strip s.ring
  mark : ∀ i, (s.mark i).isSome → D1Traverse.get w.tags (e i).val = s.mark i

theorem initial (e : ℕ → Fin Q) :
    Matches e (Wallet.blank Q β) D1Ring.initial := by
  refine ⟨Array.size_replicate,rfl,?_⟩
  intro j ha
  contradiction

theorem Matches.write (ok : Matches e w s)
    {xs : List (ℕ × Option β)} (good : Valid k s.ring xs)
    (clear : ∀ j, (s.mark j).isSome → j ≠ i → e j ≠ e i)
    (sk : β) : Matches e (w.write k (e i) sk) (record k s i (some sk)) := by
  have size : (e i).val < w.tags.size := (e i).isLt.trans_eq ok.size.symm
  have step := ((strip_valid good).register_cost (some sk)).correct.1
  refine ⟨by simp [Wallet.write,ok.size],?_,?_⟩
  · simp only [Wallet.write,record,ok.cells,step,strip_push]
  intro j present
  dsimp only [record] at present
  dsimp only [Wallet.write,record]
  rw [D1Traverse.get_write _ _ _ size]
  by_cases eq : j = i
  · subst j
    rw [Function.update_self,Function.update_self,ok.cells]
    rfl
  rw [Function.update_of_ne eq] at present ⊢
  have diff : (e j).val ≠ (e i).val := fun h ↦ clear j present eq (Fin.ext h)
  rw [Function.update_of_ne diff,ok.mark j present]

theorem Matches.access (ok : Matches e w s) (mark : (s.mark j).isSome)
    (k : ℕ) (encode : β → Word) :
    w.read k encode (e j).val = encoded encode k s j ∧ (w.scan k (e j).val).2 ≤ 3 := by
  obtain ⟨value,bound⟩ := scan_cost w k (e j).val
  refine ⟨?_,bound⟩
  rw [Wallet.read,value,ok.mark j mark,ok.cells,encoded,D1Ring.lookup]
  cases s.mark j with
  | none => rfl
  | some p => simp only [Option.bind_some,strip_deref]

theorem Matches.registration (ok : Matches e w s)
    {xs : List (ℕ × Option β)} (good : Valid k s.ring xs) (sk : β) :
    let r := D1Ring.run (register k (some sk)) w.ring
    r.reads ≤ 1 ∧ r.writes + 1 ≤ 4 := by
  rw [ok.cells]
  obtain ⟨_,_,reads,writes⟩ := ((strip_valid good).register_cost (some sk)).correct
  exact ⟨reads,Nat.succ_le_succ (writes.trans (show _ ≤ 3 by split_ifs <;> decide))⟩

end BeeKEMVariants.Dynamic.D1Access
