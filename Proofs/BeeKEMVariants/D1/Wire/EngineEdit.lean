module

public import Proofs.BeeKEMVariants.D1.Wire.EnginePhysical
public import Proofs.BeeKEMVariants.D1.Paths.PathCost

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

open Heap Birth D1Path

variable {Q M i : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} {e : ℕ → Fin Q} {flags : Fin Q → Bool}
    {v : Version Q M} {c : Change}

def revise (M : ℕ) (now : Fin Q) (n : ℕ) (root : Node (Ref Q)) : Change → Plan (Ref Q)
  | .keep => keep root
  | .grow => extend root n (now,0) (fresh M now)
  | .replace j => change root j (now,0) (fresh M now)
  | .shrink j => contract root n j (fresh M now)

theorem fresh_eq (birth : lookup flags i = some q) (e : ℕ → Fin Q) (M : ℕ) :
    locate flags e ∘ names M q = fresh M (e i) := funext (locate_parent birth e M)

theorem local_wired (old : Wired v.n v.nodes) (flags : Fin Q → Bool) (e : ℕ → Fin Q) :
    Wired v.n (localTree flags e v) := by
  intro j hj
  obtain ⟨u,hu⟩ := old _ hj
  refine ⟨locate flags e u,?_⟩
  simp only [localTree,Function.comp_apply,hu,rename]

theorem revised (birth : lookup flags i = some q) (e : ℕ → Fin Q)
    (old : Wired v.n v.nodes) (ok : Legal v.n c) :
    let p := revise M (e i) v.n (localTree flags e v 1) c
    let w := edit q i v c
    Correct p.out (localTree flags e w) (fresh M (e i)) w.dirty ∧
      Limits p (Nat.clog 2 (v.n+1)) := by
  have wired := local_wired old flags e
  have h :
      let p := revise M (e i) v.n (localTree flags e v 1) c
      let w := edit q i v c
      Correct p.out (localTree flags e w) (fresh M (e i)) w.dirty ∧ p.Bounded v.n := by
    cases c with
    | keep => exact ⟨D1Path.empty _ _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    | grow =>
      simp only [localTree,edit,rename_grow,fresh_eq birth]
      exact ⟨extend_correct wired _ _,extend_bound wired _ _⟩
    | replace j =>
      simp only [localTree,edit,rename_rotate,fresh_eq birth]
      exact ⟨change_correct wired ok _ _,change_bound wired ok _ _⟩
    | shrink j =>
      simp only [localTree,edit,rename_shrink,fresh_eq birth]
      exact ⟨contract_correct wired ok _,contract_bound wired ok _⟩
  have spec := edit_spec q i old ok
  exact ⟨h.1,limits h.2 (h.1.count.trans_le (spec.exactData.count ▸ spec.depth)) spec.width⟩

theorem revise_actual (tr : Trace Q M α β γ A) (pub : tr.Posted q a)
    (source : sourceVersion (tr.idx q).book (tr.idx q).state.hist a.author = some v)
    {root : Node (Ref Q)} (head : root = localTree tr.flags e v 1)
    (known : c = action (tr.idx q).state.hist v a) :
    let now := e (tr.idx q).state.hist.rank
    let r := revise M now v.n root c
    let input := capture now r.out
    r.out.root = localTree tr.flags e (tr.frame q) 1 ∧
      input.val = here tr q a e ∧ input.ticks = 16*(tr.frame q).dirty.card+8 ∧
      Limits r (Nat.clog 2 (v.n+1)) := by
  obtain ⟨_,_,_,permit⟩ := Index.origin pub
  have old := (tr.certified q).cat.get source
  have legal : Legal v.n c := known.symm ▸ (edit_ok q permit old).2
  have eq : tr.frame q = edit q (tr.idx q).state.hist.rank v c := by
    unfold Trace.Posted at pub
    rw [Trace.frame,Index.work,pub,known]
    simp only [Stage.publish,source]
  subst root
  obtain ⟨ok,bound⟩ := revised (tr.birth pub) e old.wired legal
  rw [← eq] at ok
  have out := capture_eq tr pub ok
  exact ⟨ok.root,out.1,out.2,bound⟩

end BeeKEMVariants.Dynamic.D1Wire.Engine
