module

public import Proofs.BeeKEMVariants.D1.Transport.RelayLimit

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Relay

open Security

structure Table where
  bank : Bank
  hot : ℕ → View
  slow : ℕ → View
  watch : ℕ → View

namespace Table

variable {B : ℕ} {t : Table}

def base : Table := ⟨Bank.base, fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ ∅⟩

def span (t : Table) (g : ℕ) := t.hot g ∪ t.slow g

def debt (t : Table) (s : View) (g : ℕ) := (t.hot g \ s).card

def install (B : ℕ) (t : Table) (g i : ℕ) : Table :=
  if (t.bank.raise B).defer i then
    { t with bank := t.bank.step B i, slow := Function.update t.slow g (insert i (t.slow g)) }
  else
    { t with
      bank := t.bank.step B i
      hot := Function.update t.hot g (insert i (t.hot g))
      watch := Function.update t.watch i (insert g (t.watch i)) }

structure Valid (B : ℕ) (t : Table) : Prop where
  fits : Bank.Fits B t.bank.count t.bank
  inverse : ∀ i g, g ∈ t.watch i ↔ i ∈ t.hot g
  bound : ∀ i, (t.watch i).card ≤ t.bank.loads i
  coded : ∀ g, t.slow g ⊆ t.bank.later

theorem initial (B : ℕ) : Valid B base := by
  refine ⟨Bank.initial B, ?_, ?_, ?_⟩ <;> simp [base, Bank.base]

private theorem loads (B : ℕ) (z : Bank) : (z.raise B).loads = z.loads := by
  unfold Bank.raise
  split <;> rfl

private theorem later (B : ℕ) (z : Bank) : (z.raise B).later = z.later := by
  unfold Bank.raise
  split <;> rfl

theorem Valid.install (ok : Valid B t) (wide : 0 < B) (g i : ℕ) :
    Valid B (t.install B g i) := by
  unfold Table.install
  split
  · rename_i skip
    refine ⟨ok.fits.step wide i, ok.inverse, ?_, ?_⟩
    · simpa [Bank.step, Bank.add, skip, loads] using ok.bound
    · intro a
      simp only [Bank.step, Bank.add, skip, ite_true, later]
      by_cases eq : a = g
      · subst a
        rw [Function.update_self]
        exact Finset.insert_subset_insert i (ok.coded g)
      · rw [Function.update_of_ne eq]
        exact (ok.coded a).trans (Finset.subset_insert ..)
  · rename_i now
    refine ⟨ok.fits.step wide i, ?_, ?_, ?_⟩
    · intro j a
      by_cases hj : j = i <;> by_cases ha : a = g <;>
        subst_vars <;> simp [Function.update, *, ok.inverse]
    · intro j
      simp only [Bank.step, Bank.add, now, Bool.false_eq_true, ite_false, loads]
      by_cases eq : j = i
      · subst j
        simp only [Function.update_self, ite_true]
        exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (ok.bound i) 1)
      · simpa [eq] using ok.bound j
    · simpa [Bank.step, Bank.add, now, later] using ok.coded

theorem span_install (B : ℕ) (t : Table) (g i a : ℕ) :
    (t.install B g i).span a = if a = g then insert i (t.span a) else t.span a := by
  unfold install
  split <;> by_cases h : a = g <;> subst_vars <;> ext j <;>
    simp [span, *, Function.update]

theorem debt_install (B : ℕ) (t : Table) (s : View) (g i a : ℕ) :
    (t.install B g i).debt s a = t.debt s a +
      if (t.bank.raise B).defer i = false ∧ a = g ∧ i ∉ t.hot g ∧ i ∉ s then 1 else 0 := by
  unfold debt install
  split
  · rename_i skip
    simp [skip]
  · rename_i now
    by_cases eq : a = g
    · subst a
      simp only [Function.update_self, now, Bool.not_eq_true] at *
      by_cases mem : i ∈ t.hot g
      · simp [mem, Finset.insert_eq_of_mem mem]
      · by_cases done : i ∈ s
        · have eq : insert i (t.hot g) \ s = t.hot g \ s := by
            ext j
            simp
            grind
          simp [eq, done]
        · have eq : insert i (t.hot g) \ s = insert i (t.hot g \ s) := by
            ext j
            simp
            grind
          simp [eq, mem, done]
    · simp [eq]

theorem Valid.debt_mark (ok : Valid B t) (s : View) (i g : ℕ) :
    t.debt (insert i s) g + (if g ∈ t.watch i ∧ i ∉ s then 1 else 0) = t.debt s g := by
  have eq : t.hot g \ insert i s = (t.hot g \ s).erase i := by
    ext j
    simp
    tauto
  rw [debt, debt, eq]
  simp only [ok.inverse, ← Finset.mem_sdiff]
  split
  · rename_i hit
    exact Finset.card_erase_add_one hit
  · rename_i miss
    rw [Finset.erase_eq_of_notMem miss, Nat.add_zero]

theorem Valid.limits (ok : Valid B t) :
    (∀ i, (t.watch i).card ≤ t.bank.cap) ∧
    (∀ g, t.slow g ⊆ t.bank.later) ∧
    t.bank.later.card + B ≤ B * (2 * t.bank.cap) ∧
    (t.bank.cap = 1 ∨ B * t.bank.cap * t.bank.cap < 4 * t.bank.count) :=
  ⟨fun i ↦ (ok.bound i).trans (ok.fits.peak i), ok.coded, ok.fits.blocks, ok.fits.low⟩

variable {U Sig : Type} {s : View} {ps : Archive U Sig} {g : ℕ}

theorem owing (loaded : t.span g = Fan.segment ps) :
    Fan.owing ps s = 0 ↔ t.debt s g = 0 ∧ t.slow g ⊆ s := by
  rw [Fan.owing_zero, ← loaded, span, Finset.union_subset_iff, debt, Finset.card_eq_zero,
    Finset.sdiff_eq_empty_iff_subset]

variable [LinearOrder U] {ft : Ledger.State U} {r : Request U} {e : Event U}

theorem published (sign : Sign U Sig) (anchor : U) (xs : List (Request U))
    (sent : Ledger.plan (Ledger.run (Ledger.init anchor) xs) r = .publish e)
    (laterStep : Ledger.Progress (Ledger.step (Ledger.run (Ledger.init anchor) xs) r) ft)
    (y : U) (g : ℕ) (t : Table) :
    let st := Ledger.run (Ledger.init anchor) xs
    let q := Trace.endpoint sign e.author anchor xs
    let wait := ft.hist.inbox y
    (q.top.wire.filterMap Fan.aux ≠ [] → t.span g = Fan.segment q.files) →
    (ft.hist.dag.past st.hist.rank ⊆ wait ↔
      Fan.raw q.top.wire ⊆ wait ∧
        (q.top.wire.filterMap Fan.aux ≠ [] → t.debt wait g = 0 ∧ t.slow g ⊆ wait)) := by
  intro st q wait loaded
  have orig := Fan.published sign anchor xs sent laterStep y
  exact orig.trans (and_congr_right fun _ ↦ forall_congr' fun h ↦ owing (loaded h))

end Table
end Proofs.BeeKEM.Variants.C1.Head.Relay
