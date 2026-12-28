module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadAux

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open PPT Stage

variable {Q M n : ℕ} {α β γ A : Type} (tr : Trace Q M α β γ A)

def papers (n : ℕ) :=
  Head.LocalName.publicFiles (token M) tr.anchor (requests tr n)

def allPapers (n : ℕ) :=
  ((Finset.univ : Finset (Fin M)).sort (· ≤ ·)).flatMap (papers tr n)

def overlaps (n : ℕ) :=
  Head.Trace.actuals (Ledger.init tr.anchor) (requests tr n)

theorem paper_scope (le : n ≤ Q) (y : Fin M) :
    Head.Signed (token M) y ((tr.base n).state.hist.inbox y) (papers tr n y) := by
  rw [← requests_run tr n le]
  exact (Head.Trace.tracked (token M) y tr.anchor (requests tr n)).valid.papers

theorem clean (le : n ≤ Q) (y : Fin M)
    (safe : Head.Clean (tr.base n).state.hist ((tr.base n).state.hist.inbox y)) :
    papers tr n y = [] := by
  rw [← requests_run tr n le] at safe
  exact ((Head.Trace.tracked (token M) y tr.anchor (requests tr n)).clean safe).2

theorem clean_all (le : n ≤ Q)
    (safe : ∀ y, Head.Clean (tr.base n).state.hist ((tr.base n).state.hist.inbox y)) :
    allPapers tr n = [] := by
  exact List.flatMap_eq_nil_iff.mpr fun y _ ↦ clean tr le y (safe y)

theorem digits_append (ps ds : Head.Archive (Fin M) Unit) :
    Head.digits (ps ++ ds) = Head.digits ps + Head.digits ds := by
  induction ps with
  | nil => simp [Head.digits]
  | cons p ps ih => simp only [List.cons_append,Head.digits,ih,Nat.add_assoc]

theorem flatten (ps : Fin M → Head.Archive (Fin M) Unit) (ys : List (Fin M)) :
    (ys.flatMap ps).length = Head.Trace.total ys (fun y ↦ (ps y).length) ∧
    Head.digits (ys.flatMap ps) = Head.Trace.total ys (fun y ↦ Head.digits (ps y)) := by
  induction ys with
  | nil => exact ⟨rfl,rfl⟩
  | cons y ys ih =>
    simp only [List.flatMap_cons,List.length_append,digits_append,ih.1,ih.2,
      Head.Trace.total,List.map_cons,List.sum_cons,and_self]

theorem total_refs (n : ℕ) :
    let f := (allPapers tr n).length
    let d := Head.digits (allPapers tr n)
    let c := overlaps tr n
    3*f ≤ d ∧ 2*f ≤ c ∧ d ≤ c+f := by
  dsimp only [allPapers]
  rw [(flatten _ _).1,(flatten _ _).2]
  exact Head.Trace.all_stations _ _ _

abbrev Tags (M : ℕ) := Fin M → ℕ → Word

variable (s : Ledger.State (Fin M)) (anchor : Fin M) (group : Word) (tags : Tags M)

def letter (p : Head.Note (Fin M) Unit) :=
  attach s p group (tags p.signer p.seq)

def billed (ps : Head.Archive (Fin M) Unit) :=
  (ps.map (fun p ↦ (encode anchor (letter s group tags p)).length)).sum

def extras (ps : Head.Archive (Fin M) Unit) :=
  (ps.map (fun p ↦ contextBits group (tags p.signer p.seq))).sum

def largest : Head.Archive (Fin M) Unit → ℕ
  | [] => 0
  | p :: ps => max (indexBits anchor (letter s group tags p).info) (largest ps)

theorem billed_bound (ps : Head.Archive (Fin M) Unit) :
    billed s anchor group tags ps ≤ extras group tags ps +
      (5*ps.length + 3*Head.digits ps) * largest s anchor group tags ps := by
  induction ps with
  | nil => simp [billed,extras,largest]
  | cons p ps ih =>
    let v := letter s group tags p
    let w := largest s anchor group tags (p :: ps)
    let c := contextBits group (tags p.signer p.seq)
    have first : (encode anchor v).length ≤ c + (5 + 3*p.body.length)*w :=
      (bound_attach _ _ _ _ _).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (le_max_left _ _)) _)
    have tail : billed s anchor group tags ps ≤ extras group tags ps +
        (5*ps.length + 3*Head.digits ps) * w :=
      ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (le_max_right _ _)) _)
    change (encode anchor v).length + billed s anchor group tags ps ≤
      c + extras group tags ps + (5*(ps.length+1) + 3*(p.body.length+Head.digits ps))*w
    rw [show 5*(ps.length+1) + 3*(p.body.length+Head.digits ps) =
      (5 + 3*p.body.length) + (5*ps.length + 3*Head.digits ps) from by omega,Nat.add_mul]
    omega

theorem total_billed (n : ℕ) (group : Word) (tags : Tags M) :
    let ps := allPapers tr n
    let s := (tr.base n).state
    billed s tr.anchor group tags ps ≤ extras group tags ps +
      7 * overlaps tr n * largest s tr.anchor group tags ps := by
  apply (billed_bound _ _ _ _ _).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  obtain ⟨_,count,volume⟩ := total_refs tr n
  omega

end BeeKEMVariants.Dynamic.D1Wire.Meta
