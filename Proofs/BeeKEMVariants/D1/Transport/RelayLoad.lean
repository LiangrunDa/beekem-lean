module

public import Proofs.BeeKEMVariants.D1.Transport.RelaySlots

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Relay

open Security

variable {U Sig : Type}

def direct : Archive U Sig → List ℕ
  | [] => []
  | p :: ps =>
    if (p.body.filterMap Fan.aux).isEmpty then p.body.filterMap Fan.real
    else p.body.filterMap Fan.real ++ direct ps

theorem direct_eq (ps : Archive U Sig) : (direct ps).toFinset = Fan.segment ps := by
  induction ps with
  | nil => simp [direct, Fan.segment]
  | cons p ps ih =>
    rw [direct, Fan.segment]
    split <;> simp [Fan.raw, ih]

structure Device where
  t : Table
  c : ℕ → ℕ

namespace Device

variable {B : ℕ} {z : Device}

def base : Device := ⟨Table.base, fun _ ↦ 0⟩

def insertOne (B : ℕ) (z : Device) (p : ℕ × ℕ) : Device :=
  ⟨z.t.install B p.1 p.2, Codes.tick B z.t z.c p.2⟩

def stream (B : ℕ) (rs : List (ℕ × ℕ)) := rs.foldl (insertOne B) base

def Good (B : ℕ) (z : Device) := Table.Valid B z.t ∧ Codes.Good z.t.bank.later z.c

theorem Good.insertOne (ok : Good B z) (wide : 0 < B) (p : ℕ × ℕ) :
    Good B (z.insertOne B p) :=
  ⟨ok.1.install wide .., (ok.2.install B p.1 p.2).1⟩

theorem insert_count (B : ℕ) (z : Device) (p : ℕ × ℕ) :
    (z.insertOne B p).t.bank.count = z.t.bank.count + 1 := by
  unfold Device.insertOne Table.install
  dsimp only
  split <;> exact Bank.step_count ..

theorem fold (wide : 0 < B) (ok : Good B z) (rs : List (ℕ × ℕ)) :
    let out := rs.foldl (insertOne B) z
    Good B out ∧ out.t.bank.count = z.t.bank.count + rs.length ∧
      ∀ g i, i ∈ out.t.span g ↔ i ∈ z.t.span g ∨ (g,i) ∈ rs := by
  induction rs generalizing z with
  | nil => simp [ok]
  | cons p rs ih =>
    obtain ⟨good, count, span⟩ := ih (ok.insertOne wide p)
    refine ⟨good, ?_, ?_⟩
    · rw [List.foldl_cons, count, insert_count, List.length_cons]
      omega
    · intro g i
      rw [List.foldl_cons, span, List.mem_cons]
      have eq : (z.insertOne B p).t.span g =
          if g = p.1 then insert p.2 (z.t.span g) else z.t.span g := Table.span_install ..
      rw [eq]
      obtain ⟨a, j⟩ := p
      by_cases h : g = a <;> simp [h]
      tauto

theorem scan (wide : 0 < B) (rs : List (ℕ × ℕ)) :
    let out := stream B rs
    Good B out ∧ out.t.bank.count = rs.length ∧
      ∀ g i, i ∈ out.t.span g ↔ (g,i) ∈ rs := by
  have ok : Good B base := ⟨Table.initial _, Codes.initial⟩
  simpa only [stream, show base.t.bank.count = 0 from rfl, Nat.zero_add,
    show ∀ g, base.t.span g = ∅ from fun _ ↦ rfl, Finset.notMem_empty, false_or]
    using fold wide ok rs

theorem work (wide : 0 < B) (rs : List (ℕ × ℕ)) :
    let out := stream B rs
    let k := out.t.bank.cap
    (∀ i, (out.t.watch i).card ≤ k) ∧
    (∀ g, (Codes.words B out.c (out.t.slow g)).card ≤ min (out.t.slow g).card (2 * k - 1)) ∧
    (k = 1 ∨ B * k * k < 4 * rs.length) := by
  obtain ⟨⟨ok, slots⟩, count, _⟩ := scan wide rs
  obtain ⟨bound, _, _, low⟩ := ok.limits
  rw [count] at low
  exact ⟨bound, Codes.word_count wide ok slots, low⟩

def Sealed (rs : List (ℕ × ℕ)) (g : ℕ) (ps : Archive U Sig) :=
  ∀ i, (g,i) ∈ rs ↔ i ∈ direct ps

theorem sealed (ps : Archive U Sig) (g : ℕ) (rs other : List (ℕ × ℕ))
    (listed : rs.Perm (((direct ps).map (fun i ↦ (g,i))) ++ other))
    (different : ∀ i, (g,i) ∉ other) : Sealed rs g ps := by
  intro i
  rw [listed.mem_iff]
  simp [different]

variable [LinearOrder U] {ft : Ledger.State U} {r : Request U} {e : Event U}

theorem published (sign : Sign U Sig) (anchor : U) (xs : List (Request U))
    (sent : Ledger.plan (Ledger.run (Ledger.init anchor) xs) r = .publish e)
    (laterStep : Ledger.Progress (Ledger.step (Ledger.run (Ledger.init anchor) xs) r) ft)
    (y : U) (g : ℕ) (wide : 0 < B) (rs : List (ℕ × ℕ)) :
    let st := Ledger.run (Ledger.init anchor) xs
    let q := Trace.endpoint sign e.author anchor xs
    let wait := ft.hist.inbox y
    let out := stream B rs
    (q.top.wire.filterMap Fan.aux ≠ [] → Sealed rs g q.files) →
    (ft.hist.dag.past st.hist.rank ⊆ wait ↔
      Fan.raw q.top.wire ⊆ wait ∧
        (q.top.wire.filterMap Fan.aux ≠ [] →
          out.t.debt wait g = 0 ∧ Codes.test B out.c out.t wait g)) := by
  intro st q wait out complete
  obtain ⟨⟨ok, slots⟩, _, span⟩ := scan wide rs
  apply Codes.published sign anchor xs sent laterStep y g ok slots
  intro hit
  rw [← direct_eq]
  ext i
  rw [span, List.mem_toFinset]
  exact complete hit i

end Device
end Proofs.BeeKEM.Variants.C1.Head.Relay
