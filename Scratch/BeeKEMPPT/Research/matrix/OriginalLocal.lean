import Scratch.BeeKEMPPT.Research.matrix.OriginalAssign

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

section
variable {P : Suite} {U : Type} [DecidableEq U]
    (keys : ℕ → P.PK × P.SK) (dummy : ℕ → P.PK) (coins : ℕ → P.PK → P.Coins)

def wrap (d n : ℕ) (qs : List P.PK) (x : Patch P) : Patch P :=
  let a := keys d
  let b := keys n
  let v := Version.wrap a.1 a.2 b.1 b.2 (Version.targets (dummy n) qs) (coins n)
  ⟨x.personal, v :: x.layers⟩

def direct (u : U) : Tree U P → Patch P
  | .node a b _ =>
    if a.key u = none then wrap keys dummy coins b.depth (a.depth+1) a.resolve (direct u b)
    else wrap keys dummy coins a.depth (a.depth+1) b.resolve (direct u a)
  | _ => ⟨(keys 0).1,[]⟩

theorem direct_eq (K : Keys P) (τ : Tape P) (u : U) (t : Tree U P)
    (publicAt : ∀ j, (keys j).1 = τ.key j) (privateAt : ∀ j, (keys j).2 = K.sk (τ.key j)) :
    direct keys τ.dummy τ.coins u t = (t.plan K u τ).path := by
  induction t with
  | node a b _ ha hb =>
    simp only [direct, Tree.plan, wrap, ha, hb, publicAt, privateAt]
    split <;> simp only [Plan.extend, Tree.plan_top]
  | _ => simp only [direct, Tree.plan, publicAt]
end

section
variable {P : Suite} {n : ℕ} (r : Pairs P n) (p : P.PK)

def lookup : Option P.SK :=
  ((List.finRange n).find? fun k ↦ decide (pubs r k = p)).map fun k ↦ (r k).2

theorem lookup_correct (K : Keys P) (valid : ∀ k, K.sk (r k).1 = (r k).2)
    (found : p ∈ List.ofFn (pubs r)) : lookup r p = some (K.sk p) := by
  obtain ⟨j, atJ⟩ := List.mem_ofFn.mp found
  unfold lookup
  cases hx : (List.finRange n).find? fun k ↦ decide (pubs r k = p) with
  | none => exact ((List.find?_eq_none.mp hx) j (List.mem_finRange _) (by simpa)).elim
  | some k =>
    have atK := List.find?_some hx
    have eq : (r k).1 = p := of_decide_eq_true atK
    rw [Option.map_some, ← valid k, eq]

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ}
    (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (i : Wide.Slot q) (w : Trial S z m q h) (r : Pairs (P z) (Wide.count m q h))

def localKeys (j : Wide.Slot q) (d : ℕ) :=
  if lt : d < h then r (Wide.code m q h (Wide.focus j ⟨d,lt⟩))
  else pair S z (w.1.2 j).1.2

def localTape (tab : Wide.Table (P z) m q h) (j : Wide.Slot q) : Tape (P z) where
  key d := (localKeys S z w r j d).1
  dummy d := dummyAt tab j (d-1)
  coins d p :=
    let l := if lt : d-1 < h then (⟨d-1,lt⟩ : Fin h) else ⟨0,hh⟩
    coin S z (((w.1.2 j).2 l).2 (recipient j tab p))

def boardAt (tab : Wide.Table (P z) m q h) (replace : Option (Patch (P z))) :
    Public.Inputs (User m) (P z) where
  initial x := oldTable r (Wide.init x)
  patch x op t :=
    let j := Repeated.slot q op
    let τ := localTape S z hh w r tab j
    let ordinary := direct (localKeys S z w r j) τ.dummy τ.coins x t
    if j = i then replace.getD ordinary else ordinary
  compromise _ ps := ps.map fun p ↦ (p, (lookup r p).getD (S.fill z))

def tags (q0 : (P z).PK) (j : Wide.Slot q) :=
  if j = i then q0 else (pair S z (w.1.2 j).1.1).1

def reply (p : Public.Root (User m) (P z)) : Bits (bits z) :=
  let j := Repeated.slot q p.op
  if j = i then S.pad z else
    S.enc z ((P z).share (localKeys S z w r j p.tree.depth).1 (pair S z (w.1.2 j).1.1).2)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
