module

public import Proofs.BeeKEMVariants.D1.Paths.ResetArchive
public import Proofs.BeeKEMVariants.D1.Stage.Prefix

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster D1Path

variable {K : Type} {M Q i j : ℕ} {q : Fin Q} {c : Index Q M} {u : Command M}
  {x : Fin M} {bank : Bank Q M} {a : Variants.C1.Event (Fin M)}
  {args : Variants.C1.Event (Fin M) → Input M K} {key : ℕ → K}

def next (q : Fin Q) (j : ℕ) (x : Fin M) (bank : Bank Q M)
    (args : Variants.C1.Event (Fin M) → Input M K) :
    Option (Variants.C1.Event (Fin M)) → Bank Q M
  | none => bank
  | some a => Function.update bank j (D1Reset.advance q j x a bank (args a))

theorem Archive.step (ok : Archive x c.state.hist c.book bank) (q : Fin Q)
    (given : ∀ a, c.event u = some a → (args a).good c.state.hist a key) :
    Archive x (c.next q u).state.hist (c.next q u).book
      (next q c.state.hist.rank x bank args (c.event u)) := by
  cases h : c.event u with
  | none =>
    obtain ⟨same,book,_⟩ := Index.pass q h
    rw [book]
    exact ok.pass (Index.progress c q u).hist same
  | some a =>
    obtain ⟨_,_,_,permit⟩ := Index.origin h
    obtain ⟨hist,book⟩ := Index.send q h
    rw [hist,book,Index.work,h]
    exact ok.send q permit (given a h)

def replay (x : Fin M) (keys : Fin Q → ℕ → K) :
    Index Q M → Bank Q M → List (Fin Q × Command M) → Index Q M × Bank Q M
  | c,bank,[] => (c,bank)
  | c,bank,(q,u)::tail =>
    let args := fun a ↦ reference c.state.hist a (keys q)
    let after := next q c.state.hist.rank x bank args (c.event u)
    replay x keys (c.next q u) after tail

theorem replay_ok (keys : Fin Q → ℕ → K) (ok : Archive x c.state.hist c.book bank)
    (ops : List (Fin Q × Command M)) :
    let z := replay x keys c bank ops
    Archive x z.1.state.hist z.1.book z.2 := by
  induction ops generalizing c bank with
  | nil => exact ok
  | cons op ops ih =>
    obtain ⟨b,cmd⟩ := op
    rw [replay]
    apply ih
    exact ok.step b (key := keys b) (fun a _ ↦ reference_good _ a _)

theorem from_empty (anchor x : Fin M) (keys : Fin Q → ℕ → K)
    (ops : List (Fin Q × Command M)) :
    let z := replay x keys (Index.start Q anchor) (emptyBank Q M) ops
    Archive x z.1.state.hist z.1.book z.2 :=
  replay_ok keys (Archive.initial Q anchor x) ops

theorem Archive.actual (ok : Archive x c.state.hist c.book bank) (q : Fin Q)
    (hit : c.event u = some a) (given : (args a).good c.state.hist a key) :
    Coherent x q (c.state.hist.publish a) (post c.state.hist a) (c.work q u)
      (next q c.state.hist.rank x bank args (c.event u) c.state.hist.rank) := by
  obtain ⟨_,_,_,permit⟩ := Index.origin hit
  rw [Index.work,hit,next,Function.update_self]
  exact ok.fresh q permit given

theorem targets {f : Frame Q M} {l r : Symbol Q M}
    (ok : Coherent x q (c.state.hist.publish a) (post c.state.hist a) (c.work q u) f)
    (item : (i,l,r) ∈ f.commands) :
    0 < M-i ∧ M-i < M ∧ c.active q u (M-i) = true ∧
      ∀ s, c.target q u (M-i) s = some (project M (c.amend q u) q (if s then r else l)) := by
  obtain ⟨dirty,rfl,rfl⟩ := (ok.command _ _).mp item
  have internal := ok.inside dirty
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp internal
  have bound : (c.work q u).n ≤ M := Version.size ok.fit
  have h₁ : 0 < M-i := by omega
  have h₂ : M-i < M := by omega
  refine ⟨h₁,h₂,?_,?_⟩
  · rw [Index.active,ite_eq_right (by omega : ¬ (M-i = 0 ∨ M-i = M)),
      show M-(M-i) = i by omega,decide_eq_true_eq]
    exact dirty
  intro s
  rw [Index.target_parent internal bound dirty,Version.addresses,Function.comp_apply,label_eq]
  cases s <;> rfl

theorem offsets {f : Frame Q M}
    (ok : Coherent x q (c.state.hist.publish a) (post c.state.hist a) (c.work q u) f)
    (lo : 0 < j) (hi : j < M) :
    c.active q u j = true ↔ ∃ l r, (M-j,l,r) ∈ f.commands := by
  simp only [Index.active,ite_eq_right (by omega : ¬ (j = 0 ∨ j = M)),
    decide_eq_true_eq,ok.command]
  constructor
  · exact fun h ↦ ⟨_,_,h,rfl,rfl⟩
  rintro ⟨_,_,h,_⟩
  exact h

theorem root_target {f : Frame Q M}
    (ok : Coherent x q (c.state.hist.publish a) (post c.state.hist a) (c.work q u) f)
    (live : c.live u) :
    c.target q u M false = some (project M (c.amend q u) q (label f.out.root)) ∧
      c.target q u M true = none := by
  refine ⟨?_,Index.target_skip ..⟩
  rw [Index.target_root q live,Version.addresses,Function.comp_apply,label_eq,ok.output.root]

end BeeKEMVariants.Dynamic.D1Reset
