module

public import Proofs.BeeKEM.PPT.Scalar.Locate
public import Proofs.BeeKEM.PPT.Scalar.Observation

@[expose] public section
noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original.TopCache

open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h : ℕ}

section
variable {P : Suite} {N d : ℕ}

def lastBox (s : Seed P h N) (hh : 0 < h) (x : P.SK) (a : P.PK) : P.CT :=
  P.enc (P.share a (s.focus ⟨h-1,by omega⟩).2) x (s.coin ⟨h-1,by omega⟩ a)

def pasted (s : Seed P h N) (fill : P.SK) (v : Fin N → Fin h)
    (u : P.PK → P.CT) (k : Fin N) : P.CT :=
  if (v k).val + 1 < h then (row s fill).cells (v k) k else u (s.old k).1

theorem authentic (s : Seed P h N) (hh : 0 < h) (x fill : P.SK) (v : Fin N → Fin h) :
    pasted s fill v (lastBox s hh x) = fun k => (row s x).cells (v k) k := by
  funext k
  by_cases ht : (v k).val + 1 < h
  · simp [pasted, row, ht]
  · have e : v k = ⟨h-1,by omega⟩ := Fin.ext (by dsimp only; omega)
    simp [pasted, row, lastBox, e, show ¬h - 1 + 1 < h by omega]

theorem rebuild_congr (r : Pairs P N) (f : Fin h → P.PK) (p : P.PK)
    (L : Fin d → List (Fin N)) {C D : Fin N → P.CT}
    (hc : ∀ j, ∀ k ∈ L j, C k = D k) :
    rebuild r f p C d L = rebuild r f p D d L := by
  have each (j : Fin d) :
      publicLayer r f p C d j.val (L j) = publicLayer r f p D d j.val (L j) := by
    unfold publicLayer
    congr 1
    exact List.map_congr_left (fun k h => congrArg _ (hc j k h))
  simp only [rebuild, each]

variable (i : Wide.Slot q) (s : Seed P h (Wide.count m q h))
    (owner : User m) (t : Tree (User m) P)

def uses (ok : t.depth ≤ h) (a : P.PK) : Prop :=
  ∃ j : Fin t.depth, j.val+1 = t.depth ∧
    ∃ k ∈ batch i s.old owner t ok j, (s.old k).1 = a

theorem rebuild_top (hh : 0 < h) (ok : t.depth ≤ h)
    (cover : Covered i s.old owner t) (fill : P.SK) (f : Fin h → P.PK) (p : P.PK)
    {u v : P.PK → P.CT} (agree : ∀ a, uses i s owner t ok a → u a = v a) :
    rebuild s.old f p (pasted s fill (picks i s.old owner t hh ok) u)
        t.depth (batch i s.old owner t ok) =
      rebuild s.old f p (pasted s fill (picks i s.old owner t hh ok) v)
        t.depth (batch i s.old owner t ok) := by
  apply rebuild_congr
  intro j k hk
  by_cases last : j.val + 1 = t.depth
  · simp only [pasted, agree _ ⟨j,last,k,hk,rfl⟩]
  · have lt : (picks i s.old owner t hh ok k).val + 1 < h := by
      rw [picks, chooseLayer_at hh ok (batch_separate cover ok) hk]
      dsimp only
      omega
    simp only [pasted, lt, ite_true]
end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)
    (w : Trial S z m q h) (s : Seed (P z) h (Wide.count m q h))

def active (Q a : (P z).PK) : Prop :=
  ∃ owner t, pre S z hh A k i w Q s.old = some (owner,t) ∧
    ∃ ok, uses i s owner t ok a

def test (Q p : (P z).PK) (fill : (P z).SK) (u : (P z).PK → (P z).CT)
    (y : Bits (bits z)) : Bool :=
  let c := choose S z hh A k i w Q s.old
  post S z hh A k i w c.1 (fun j => (s.focus j).1) p (pasted s fill c.2 u) y

theorem original (Q p : (P z).PK) (x fill : (P z).SK) (y : Bits (bits z)) :
    test S z hh A k i w s Q p fill (lastBox s hh x) y =
      let c := choose S z hh A k i w Q s.old
      post S z hh A k i w c.1 (row s x).focus p (fun b => (row s x).cells (c.2 b) b) y := by
  dsimp only [test]
  rw [authentic]
  rfl

theorem support (queries : ∀ u, Game.QueryBound (A u) (q+1))
    (room : Nat.clog 2 (q+2) < h) (a : Front S z m q h) (hs : s.old = pool S z a)
    (p : (P z).PK) (fill : (P z).SK) (y : Bits (bits z))
    {u v : (P z).PK → (P z).CT}
    (agree : ∀ b, active S z hh A k i w s (label S z a) b → u b = v b) :
    test S z hh A k i w s (label S z a) p fill u y =
      test S z hh A k i w s (label S z a) p fill v y := by
  simp only [test, choose, post]
  cases hit : pre S z hh A k i w (label S z a) s.old with
  | none => rfl
  | some pair =>
    obtain ⟨owner,t⟩ := pair
    have found := hit
    rw [hs] at found
    obtain ⟨ok,cover⟩ := pre_valid S z hh A k i w a queries room found
    rw [← hs] at cover
    have eq := rebuild_top i s owner t hh ok cover fill (fun j => (s.focus j).1) p
      (u := u) (v := v) (fun b hb => agree b ⟨owner,t,hit,ok,hb⟩)
    simp only [dite_eq_left ok, eq]

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original.TopCache
end
