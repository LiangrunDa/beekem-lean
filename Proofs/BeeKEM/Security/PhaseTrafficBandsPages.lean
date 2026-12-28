module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsGroups

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

abbrev Ends (q : Nat) := Fin (q+2) × Fin (q+2)
abbrev Page (m q : Nat) := (User m × Fin 2) × Ends q
abbrev Book (m q r : Nat) := Fin r → Page m q

def size (m q : Nat) := ((m+1)*2)*((q+2)*(q+2))
def width (m q r : Nat) := (size m q)^r

theorem positive (m q r : Nat) : 0 < width m q r := by
  unfold width size
  positivity

theorem width_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (r : Nat) :
    PolyBound (fun z ↦ width (m z) (q z) r) := by
  have u := (pm.add (PolyBound.const 1)).mul (PolyBound.const 2)
  have v := pq.add (PolyBound.const 2)
  have base := u.mul (v.mul v)
  unfold width
  induction r with
  | zero => simp only [pow_zero]; exact PolyBound.const 1
  | succ j ih => simp only [pow_succ]; exact ih.mul base

def pack (p : Page m q) : Fin (size m q) :=
  finProdFinEquiv (finProdFinEquiv p.1,finProdFinEquiv p.2)

def unpack (a : Fin (size m q)) : Page m q :=
  let z : Fin ((m+1)*2) × Fin ((q+2)*(q+2)) := finProdFinEquiv.symm a
  (finProdFinEquiv.symm z.1,finProdFinEquiv.symm z.2)

theorem unpack_pack (p : Page m q) : unpack (pack p) = p := by
  simp only [pack,unpack,Equiv.symm_apply_apply]

def encode (b : Book m q r) : Fin (width m q r) := finFunctionFinEquiv (fun l ↦ pack (b l))
def lookup (a : Fin (width m q r)) : Book m q r := fun l ↦ unpack (finFunctionFinEquiv.symm a l)

theorem lookup_encode (b : Book m q r) : lookup (encode b) = b := by
  funext l
  simp only [lookup,encode,Equiv.symm_apply_apply,unpack_pack]

def ends (q : Nat) (L : View) : Ends q :=
  if h : L.Nonempty then
    (⟨min (L.min' h) (q+1), by omega⟩,⟨min (L.max' h) (q+1), by omega⟩)
  else (0,0)

theorem inside {C : Finset View} (mem : d ∈ held q k qs x C) :
    (ends q (held q k qs x C)).1.val ≤ d ∧ d ≤ (ends q (held q k qs x C)).2.val := by
  let L := held q k qs x C
  have h : L.Nonempty := ⟨_,mem⟩
  rw [ends,dite_eq_left h]
  exact ⟨(min_le_left _ _).trans (L.min'_le _ mem),le_min (L.le_max' _ mem) (mem_held.mp mem).2.1⟩

theorem endpoints {C : Finset View} (pos : 0 < d)
    (lo : (ends q (held q k qs x C)).1.val ≤ d)
    (hi : d ≤ (ends q (held q k qs x C)).2.val) :
    ∃ a ∈ held q k qs x C, ∃ b ∈ held q k qs x C, a ≤ d ∧ d ≤ b := by
  let L := held q k qs x C
  by_cases h : L.Nonempty
  · rw [ends,dite_eq_left h] at lo hi
    have h₁ := L.min'_mem h
    have h₂ := L.max'_mem h
    refine ⟨_,h₁,_,h₂,?_,hi.trans (min_le_left _ _)⟩
    exact (min_eq_left (mem_held.mp h₁).2.1).ge.trans lo
  · rw [ends,dite_eq_right h] at hi
    exact False.elim (pos.not_ge hi)

def flag (k : Nat) (qs : List (Query (User m))) (x : User m) (C : Finset View) : Fin 2 :=
  if ∃ s ∈ C, Scan.later qs s x (Scan.lastAdd qs s x) < k then 1 else 0

theorem flag_iff {C : Finset View} :
    flag k qs x C = 0 ↔ ∀ s ∈ C, k ≤ Scan.later qs s x (Scan.lastAdd qs s x) := by
  simp [flag]

def compress (q k : Nat) (qs : List (Query (User m))) (z : Parts m r) : Book m q r :=
  fun l ↦ (((z l).1,flag k qs (z l).1 (z l).2),ends q (held q k qs (z l).1 (z l).2))

theorem Sound.covered {z : Parts m r} {M : Mask m q}
    (ok : Sound k qs M z) (leak : Query.compromise x s ∈ qs)
    (up : Query.update x (i.val+1) ∈ qs) (seen : i.val+1 ∈ s)
    (few : Scan.issuedAfter qs s x (i.val+1) < k) :
    ∃ l, (compress q k qs z l).1.1 = x ∧ (compress q k qs z l).2.1.val ≤ i.val+1 ∧
      i.val+1 ≤ (compress q k qs z l).2.2.val := by
  obtain ⟨l,rfl,hit⟩ := ok.cover _ _ leak
  exact ⟨l,rfl,inside (mem_held.mpr ⟨Nat.succ_pos _,i.isLt,up,s,hit,seen,few⟩)⟩

theorem Sound.spared {z : Parts m r} {M : Mask m q}
    (ok : Sound k qs M z) (wallet : M.OutsideWallet qs k)
    (needed : M.row i = true) (l : Fin r) (up : Query.update (z l).1 (i.val+1) ∈ qs)
    (lo : (compress q k qs z l).2.1.val ≤ i.val+1) (hi : i.val+1 ≤ (compress q k qs z l).2.2.val) :
    False := by
  obtain ⟨a,ha,b,hb,le,ge⟩ := endpoints (Nat.succ_pos _) lo hi
  obtain ⟨_,_,_,v,hit,seen,few⟩ := mem_held.mp (ok.fill l a ha b hb i needed le ge up)
  exact few.not_ge ((wallet _ _ (ok.real l v hit)).2 i needed seen up)

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
