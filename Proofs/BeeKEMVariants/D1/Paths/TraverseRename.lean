module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseLocal

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ}
open D1Path

namespace Address

variable {α β : Type} {f : Fin Q → Bool} {e : ℕ → Fin Q}
  {keys : ℕ → Option Word} {g g' : D1Reset.Header Q M}

theorem branch_rename (φ : α → β) (a : Node α) (j : ℕ) :
    branch (rename φ a) j = rename φ (branch a j) := by
  cases a with
  | leaf => rfl
  | fork => simp only [branch,rename]; split <;> rfl

theorem seek_rename (φ : α → β) (a : Node α) (v : ℕ) :
    let c := seek a v
    seek (rename φ a) v = ⟨c.pos,rename φ c.here,c.stack.map (rename φ),c.down⟩ := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    dsimp only
    conv_lhs => rw [seek]
    conv_rhs => rw [seek]
    split
    · rw [ih _ (show v/2 < v by omega)]
      dsimp only
      rw [branch_rename]
      rfl
    rfl

def pull (φ : α → β) (src : Source β) : Source α :=
  ⟨fun a ↦ src.parent (φ a),src.last⟩

theorem walk_rename (φ : α → β) (C : Local) (src : Source β)
    (lst : List (Node α)) (v : ℕ) (sk : Word) :
    walk C z src v sk (lst.map (rename φ)) = walk C z (pull φ src) v sk lst := by
  induction lst generalizing v sk with
  | nil => rw [List.map_nil,walk,walk]; rfl
  | cons a tail ih =>
    cases a with
    | leaf => rfl
    | fork p l r =>
      rw [List.map_cons,rename,walk,walk]
      simp only [pull]
      split
      · congr 1
        funext box
        rw [ih]
        rfl
      rfl

structure Same (f : Fin Q → Bool) (e : ℕ → Fin Q)
    (g g' : D1Reset.Header Q M) : Prop where
  root : g'.out.root = rename (symbol f e) g.out.root
  mark : g'.mark = g.mark

theorem run_rename (same : Same f e g g') (C : Local) (src : Source (Symbol Q M)) :
    run C z src keys g' =
      run C z (pull (symbol f e) src) (fun j ↦ keys (e j).val) g := by
  rw [run,run,same.root,same.mark]
  congr 1
  funext u
  dsimp only [descend]
  rw [seek_rename]
  cases (seek g.out.root u).here with
  | fork => rfl
  | leaf a =>
    cases a with
    | inr => rfl
    | inl =>
      simp only [rename,symbol,Sum.map_inl,Sum.elim_inl]
      congr 1
      funext sk
      rw [walk_rename]

theorem read_local (same : Same f e g g')
    (h : Arrays Q M (P z).PK (Bits (bits z))) (C : Local) (W : Wire P)
    (i : ℕ) (wallet : ℕ → Option Word) :
    h.read (z := z) C W (e i).val wallet g' =
      run C z (source W z (project f e h.cache) i) (fun j ↦ wallet (e j).val) g := by
  rw [Arrays.read,run_rename same]
  congr 1
  dsimp only [pull,source,project]
  congr 1
  funext a
  cases a <;> rfl

end Address
end BeeKEMVariants.Dynamic.D1Traverse
