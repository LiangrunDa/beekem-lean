import Scratch.BeeKEMPPT.Research.matrix.FacetTable

namespace Proofs.BeeKEM.Security.Facet
open Matrix Finset

abbrev Oracle (I σ : Type*) := σ → (I → ℚ) → σ × Option (Row I)

structure Outcome (I σ : Type*) where
  prior : σ
  point : I → ℚ
  final : σ
  reply : Option (Row I)

variable {I σ : Type*} [Fintype I] {B : ℚ} {o : Oracle I σ} {u : I → ℚ}

def Exact (o : Oracle I σ) (B : ℚ) : Prop :=
  ∀ s x s' r, o s x = (s', some r) → (∀ j, |(r.a j : ℚ)| ≤ B) ∧ 0 < eval r.a x - r.b

structure Certified (o : Oracle I σ) (u : I → ℚ) (B : ℚ) (y : Outcome I σ) : Prop where
  actual : o y.prior y.point = (y.final, y.reply)
  gap : ∀ r, y.reply = some r → margin I B < eval r.a u - r.b

variable [LinearOrder I]

def choices (t : Table I) (r : Row I) :=
  t.free.filter (fun i ↦ (t.M.updateRow i r.a).det ≠ 0)

def run (o : Oracle I σ) (u : I → ℚ) (B : ℚ) : ℕ → σ → Table I → Option (Outcome I σ)
  | 0, _, _ => none
  | n+1, s, t =>
    let x := t.propose u
    match o s x with
    | (s', none) => some ⟨s, x, s', none⟩
    | (s', some r) =>
      if margin I B < eval r.a u - r.b then some ⟨s, x, s', some r⟩
      else if h : (choices t r).Nonempty then
        run o u B n s' (t.put ((choices t r).min' h) r)
      else none

theorem run_ok (hB : 1 ≤ B) (ho : Exact o B) {n : ℕ} (s : σ) {t : Table I}
    (ht : t.Valid u B) (fuel : t.free.card < n) :
    ∃ y, run o u B n s t = some y ∧ Certified o u B y := by
  induction n generalizing s t with
  | zero => omega
  | succ n ih =>
    rw [run]
    dsimp only
    obtain ⟨s', reply, h⟩ : ∃ z p, o s (t.propose u) = (z, p) := ⟨_, _, rfl⟩
    rw [h]
    cases reply with
    | none => exact ⟨_, rfl, h, by simp⟩
    | some r =>
      by_cases far : margin I B < eval r.a u - r.b
      · simp only [far, ↓reduceIte]
        exact ⟨_, rfl, h, by simpa using far⟩
      · obtain ⟨hr, hp⟩ := ho _ _ _ _ h
        obtain ⟨⟨k, hk, hd⟩, next⟩ := ht.extend hB hr hp (le_of_not_gt far)
        have hav : (choices t r).Nonempty := ⟨k, mem_filter.mpr ⟨hk, hd⟩⟩
        let i := (choices t r).min' hav
        have hi : i ∈ choices t r := min'_mem _ _
        obtain ⟨hmem, hdet⟩ := mem_filter.mp hi
        have hc : (t.put i r).free.card < n := by
          change (t.free.erase i).card < n
          have := card_erase_add_one hmem
          omega
        simp only [far, hav, ↓reduceIte]
        exact ih s' (next i hmem hdet) hc

theorem center (hB : 1 ≤ B) (ho : Exact o B) (u : I → ℚ) (s : σ) :
    ∃ y, run o u B (Fintype.card I + 1) s (Table.initial I) = some y ∧ Certified o u B y :=
  run_ok hB ho s (Table.valid_initial hB u) (by simp [Table.initial])

end Proofs.BeeKEM.Security.Facet
