module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseStation
public import Proofs.BeeKEMVariants.D1.Paths.PathCost

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse.Address
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage D1Path

variable {Q M i j v n : ℕ} {q : Fin Q} {f : Fin Q → Bool} {e : ℕ → Fin Q}
  {a : Variants.C1.Event (Fin M)} {x : Fin M} {c : Change}
  {old fresh : D1Reset.Header Q M} {w : Version Q M}

def renamed (f : Fin Q → Bool) (e : ℕ → Fin Q) (w : Version Q M) : Version Q M :=
  ⟨w.n,rename (symbol f e) ∘ w.nodes,w.dirty⟩

theorem wired (h : Wired w.n w.nodes) (f : Fin Q → Bool) (e : ℕ → Fin Q) :
    Wired (renamed f e w).n (renamed f e w).nodes := by
  intro k hk
  obtain ⟨u,hu⟩ := h _ hk
  refine ⟨symbol f e u,?_⟩
  simp only [renamed,Function.comp_apply,hu,rename]

theorem edit_rename (born : lookup f i = some q) (e : ℕ → Fin Q) (w : Version Q M)
    (c : Change) :
    (renamed f e (edit q i w c)).nodes =
      (edit (e i) (e i).val (renamed f e w) c).nodes := by
  cases c with
  | keep => rfl
  | grow =>
    simp only [renamed,edit,rename_grow,names_eq born]
    rfl
  | replace j =>
    simp only [renamed,edit,rename_rotate,names_eq born]
    rfl
  | shrink j =>
    simp only [renamed,edit,rename_shrink,names_eq born]

structure Update (Q M : ℕ) where
  header : D1Reset.Header Q M
  steps : ℕ

def advance (id : Fin Q) (a : Variants.C1.Event (Fin M)) (x : Fin M)
    (prior : D1Reset.Header Q M) (c : Change) : Update Q M :=
  let p := D1Path.run id id.val prior.size prior.out.root c
  ⟨⟨nextSize prior.size c,p.out,localStep prior.size c a x prior.mark⟩,p.steps+1⟩

def reference (q : Fin Q) (i : ℕ) (a : Variants.C1.Event (Fin M)) (x : Fin M)
    (prior : D1Reset.Header Q M) (c : Change) : D1Reset.Header Q M :=
  ⟨nextSize prior.size c,(D1Path.run q i prior.size prior.out.root c).out,
    localStep prior.size c a x prior.mark⟩

theorem advance_ok (born : lookup f i = some q) (coh : Wired w.n w.nodes)
    (legal : Legal w.n c) (root : old.out.root = w.nodes 1) (size : old.size = w.n)
    (same : Same f e old fresh) (count : fresh.size = old.size)
    (a : Variants.C1.Event (Fin M)) (x : Fin M) :
    let res := advance (e i) a x fresh c
    let base := reference q i a x old c
    Same f e base res.header ∧ res.header.size = base.size ∧
      res.steps ≤ 5+4*Nat.clog 2 (w.n+1) := by
  have raw := edit_spec q i coh legal
  have new := edit_spec (e i) (e i).val (wired coh f e) (c := c) legal
  have steps := (limits new.bounded new.depth new.width).steps
  dsimp only [advance,reference]
  rw [same.root,same.mark,count,root,size]
  refine ⟨⟨?_,rfl⟩,rfl,?_⟩
  · rw [raw.exactData.root]
    have eq := new.exactData.root
    rw [← edit_rename born] at eq
    exact eq
  exact (Nat.succ_le_succ steps).trans (by dsimp only [renamed]; omega)

theorem next_compatible {K : Type} {input : D1Reset.Input M K}
    (src : input.source = some j) (headers : ℕ → D1Reset.Header Q M)
    (q : Fin Q) (i : ℕ) (a : Variants.C1.Event (Fin M)) (x : Fin M) (c : Change) :
    D1Reset.receive q i x a headers input c = reference q i a x (headers j) c := by
  rw [D1Reset.receive,src]
  rfl

end BeeKEMVariants.Dynamic.D1Traverse.Address
