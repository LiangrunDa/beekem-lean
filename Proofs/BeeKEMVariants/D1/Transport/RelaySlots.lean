module

public import Proofs.BeeKEMVariants.D1.Transport.RelaySplit

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Relay

open Security

namespace Codes

variable {B i g : ℕ} {c : ℕ → ℕ} {v : View} {t : Table}

structure Good (v : View) (c : ℕ → ℕ) : Prop where
  bound : ∀ i ∈ v, c i < v.card
  inj : ∀ i ∈ v, ∀ j ∈ v, c i = c j → i = j

theorem initial : Good Table.base.bank.later (fun _ ↦ 0) := by
  constructor <;> simp [Table.base, Bank.base]

def number (v : View) (c : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  if i ∈ v then c else Function.update c i v.card

theorem keep (c : ℕ → ℕ) (i : ℕ) (inV : g ∈ v) : number v c i g = c g := by
  unfold number
  split
  · rfl
  · rename_i notIn
    exact Function.update_of_ne (by rintro rfl; contradiction) ..

theorem Good.extend (ok : Good v c) (i : ℕ) : Good (insert i v) (number v c i) := by
  by_cases hit : i ∈ v
  · simpa [number, hit, Finset.insert_eq_of_mem hit] using ok
  · have fresh : number v c i i = v.card := by simp [number, hit]
    constructor
    · intro j hj
      rw [Finset.card_insert_of_notMem hit]
      rcases Finset.mem_insert.mp hj with rfl | old
      · rw [fresh]; omega
      · rw [keep _ _ old]
        exact (ok.bound _ old).trans (Nat.lt_succ_self _)
    · intro j hj k hk same
      rcases Finset.mem_insert.mp hj with rfl | old
      · rcases Finset.mem_insert.mp hk with rfl | prior
        · rfl
        · rw [fresh, keep _ _ prior] at same
          exact ((ok.bound k prior).ne same.symm).elim
      · rcases Finset.mem_insert.mp hk with rfl | prior
        · rw [fresh, keep _ _ old] at same
          exact ((ok.bound j old).ne same).elim
        · rw [keep _ _ old, keep _ _ prior] at same
          exact ok.inj j old k prior same

def tick (B : ℕ) (t : Table) (c : ℕ → ℕ) (i : ℕ) :=
  if (t.bank.raise B).defer i then number t.bank.later c i else c

theorem Good.install (ok : Good t.bank.later c) (B g i : ℕ) :
    Good (t.install B g i).bank.later (tick B t c i) ∧
      ∀ j ∈ t.bank.later, tick B t c i j = c j := by
  have same : (t.bank.raise B).later = t.bank.later := by unfold Bank.raise; split <;> rfl
  unfold Table.install tick
  split
  · rename_i skip
    simp only [Bank.step, Bank.add, skip, ite_true, same]
    exact ⟨ok.extend i, fun _ old ↦ keep c i old⟩
  · rename_i now
    simp [Bank.step, Bank.add, now, same, ok]

def words (B : ℕ) (c : ℕ → ℕ) (v : View) : View := v.image fun i ↦ c i / B

def mask (B : ℕ) (c : ℕ → ℕ) (v : View) (w : ℕ) : View :=
  (v.filter (fun i ↦ c i / B = w)).image (fun i ↦ c i % B)

theorem fits_word (wide : 0 < B) (w : ℕ) : mask B c v w ⊆ Finset.range B := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_range.mpr (Nat.mod_lt _ wide)

theorem one_write (B : ℕ) (c : ℕ → ℕ) (v s : View) (i w : ℕ) (other : c i / B ≠ w) :
    mask B c (v ∩ insert i s) w = mask B c (v ∩ s) w := by
  unfold mask
  congr 1
  ext j
  simp
  grind

theorem word_count (wide : 0 < B) (ok : Table.Valid B t) (slots : Good t.bank.later c) (g : ℕ) :
    (words B c (t.slow g)).card ≤ min (t.slow g).card (2 * t.bank.cap - 1) := by
  refine le_min Finset.card_image_le ?_
  suffices words B c (t.slow g) ⊆ Finset.range (2 * t.bank.cap - 1) by
    simpa using Finset.card_le_card this
  intro w hw
  obtain ⟨j, mem, rfl⟩ := Finset.mem_image.mp hw
  have lt := slots.bound _ (ok.coded g mem)
  have le := ok.fits.blocks
  have pos := ok.fits.pos
  rw [Finset.mem_range, Nat.div_lt_iff_lt_mul wide, Nat.sub_mul, Nat.one_mul, Nat.mul_comm _ B]
  omega

def test (B : ℕ) (c : ℕ → ℕ) (t : Table) (s : View) (g : ℕ) :=
  ∀ w ∈ words B c (t.slow g), mask B c (t.slow g) w ⊆ mask B c (t.bank.later ∩ s) w

theorem test_iff (ok : Table.Valid B t) (slots : Good t.bank.later c) (s : View) (g : ℕ) :
    test B c t s g ↔ t.slow g ⊆ s := by
  constructor
  · intro yes i mem
    have q : c i / B ∈ words B c (t.slow g) := Finset.mem_image_of_mem _ mem
    have demand : c i % B ∈ mask B c (t.slow g) (c i / B) :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem, rfl⟩)
    obtain ⟨j, hit, off⟩ := Finset.mem_image.mp (yes _ q demand)
    obtain ⟨both, word⟩ := Finset.mem_filter.mp hit
    obtain ⟨coded, done⟩ := Finset.mem_inter.mp both
    have same : c j = c i := by
      rw [← Nat.mod_add_div (c j) B, word, off, Nat.mod_add_div]
    rwa [← slots.inj _ coded _ (ok.coded g mem) same]
  · intro sub w _ k hk
    obtain ⟨i, hit, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨mem, word⟩ := Finset.mem_filter.mp hit
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_inter.mpr ⟨ok.coded g mem, sub mem⟩, word⟩)

variable {U Sig : Type} [LinearOrder U] {ft : Ledger.State U} {r : Request U} {e : Event U}

theorem published (sign : Sign U Sig) (anchor : U) (xs : List (Request U))
    (sent : Ledger.plan (Ledger.run (Ledger.init anchor) xs) r = .publish e)
    (laterStep : Ledger.Progress (Ledger.step (Ledger.run (Ledger.init anchor) xs) r) ft)
    (y : U) (g : ℕ) (ok : Table.Valid B t) (slots : Good t.bank.later c) :
    let st := Ledger.run (Ledger.init anchor) xs
    let q := Trace.endpoint sign e.author anchor xs
    let wait := ft.hist.inbox y
    (q.top.wire.filterMap Fan.aux ≠ [] → t.span g = Fan.segment q.files) →
    (ft.hist.dag.past st.hist.rank ⊆ wait ↔
      Fan.raw q.top.wire ⊆ wait ∧
        (q.top.wire.filterMap Fan.aux ≠ [] → t.debt wait g = 0 ∧ test B c t wait g)) := by
  intro st q wait loaded
  rw [test_iff ok slots]
  exact Table.published sign anchor xs sent laterStep y g t loaded

end Codes
end Proofs.BeeKEM.Variants.C1.Head.Relay
