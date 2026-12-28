module

public import Proofs.BeeKEMVariants.D1.History.PaidOrder

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Paid

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Head.LocalName

variable {Q M i j n k : ℕ} {x : Fin M} {A α β γ Sig : Type}
    {g t : Variants.C1.History (Fin M)} {st ft : Ledger.State (Fin M)}
open D1Wire.Meta

variable {q : Fin Q} {a : Variants.C1.Event (Fin M)} {db : Cache (Fin M)}
    {xs : List (Packet (Fin M) Unit)} {homes : Fin M → Permit.Home (Fin M)}
    (tr : Stage.Trace Q M α β γ A)

abbrev Task (M : ℕ) := ℕ × Packet (Fin M) Unit

def run (mark : ℕ → Name (Fin M) → Bool) (steps : List (Task M)) : Bits (Fin M) :=
  steps.foldl (fun acc t ↦ fire (mark t.1) acc t.2) (fun _ ↦ false)

theorem run_sound {steps : List (Task M)} {mark : ℕ → Name (Fin M) → Bool}
    {target : Name (Fin M) → Bool} {v : Values (Fin M)}
    (ok : ∀ t ∈ steps, Head.LocalName.Correct v t.2 ∧ ∀ a, mark t.1 a → target a) :
    SoundBits target (run mark steps) v := by
  suffices ∀ acc, SoundBits target acc v →
      SoundBits target (steps.foldl (fun acc t ↦ fire (mark t.1) acc t.2) acc) v from
    this _ (blank target v)
  induction steps with
  | nil => exact fun _ h ↦ h
  | cons t steps ih =>
    intro acc sound
    rw [List.foldl_cons]
    apply ih (fun _ mem ↦ ok _ (List.mem_cons_of_mem _ mem))
    obtain ⟨real,up⟩ := ok t (List.mem_cons_self ..)
    have hit := sound.fire real
    intro k yes
    change fire (mark t.1) acc t.2 k = true at yes
    apply hit k
    by_cases eq : k = t.2.id
    · rw [eq,fire,Function.update_self,Bool.or_eq_true,Bool.and_eq_true] at yes ⊢
      rcases yes with old | ⟨own,refs⟩
      · exact .inl old
      refine .inr ⟨?_,refs⟩
      cases e : t.2.id with
      | inl a => rw [e] at own; exact up a own
      | inr _ => rfl
    rw [fire,Function.update_of_ne eq] at yes ⊢
    exact yes

def mark (xs : List (Packet (Fin M) Unit)) (x : Fin M) (debt : Bool) (k : ℕ) :=
  let st := (tr.base k).state
  if debt then clear (received st x) (localRecords st x xs) else done (received st x)

theorem mark_mono (le : k ≤ n) (last : n ≤ Q)
    (xs : List (Packet (Fin M) Unit)) (x : Fin M) (debt : Bool)
    (a : Name (Fin M)) : mark tr xs x debt k a → mark tr xs x debt n a := by
  have valid := (tr.sound k (le.trans last)).valid
  have later := tr.later le last
  cases debt
  · exact done_mono valid later x a
  by_cases mem : a ∈ visible xs
  · simp only [mark,ite_true,clear,localRecords,mem]
    exact clear_mono valid later x a
  simp [mark,clear,localRecords,mem]

def revisit (steps : List (Task M)) (mark : ℕ → Name (Fin M) → Bool) (n : ℕ)
    (xs : List (Packet (Fin M) Unit)) (p : Packet (Fin M) Unit) :=
  query (xs.foldl (fire (mark n)) (run mark steps)) p

theorem revisit_eq (last : n ≤ Q) (path : Path (pool tr k) (fun _ ↦ none) xs db)
    (old : k ≤ n) (x : Fin M) (debt : Bool) {steps : List (Task M)}
    (logged : ∀ t ∈ steps, t.1 ≤ n ∧ t.2 ∈ xs)
    {p : Packet (Fin M) Unit} (ready : Ready db p) :
    revisit steps (mark tr xs x debt) n xs p =
      query (bits (mark tr xs x debt n) xs) p := by
  have auth := material tr (old.trans last)
  exact query_eq auth path ready (settled auth path
    (run_sound fun t ht ↦ ⟨auth.correct _ (sources path (logged t ht).2),
      mark_mono tr (logged t ht).1 last xs x debt⟩))

theorem revisit_flags (pub : tr.Posted q a) (thenKnown : q.val < k)
    (old : k ≤ n) (last : n ≤ Q)
    (path : Path (pool tr k) (fun _ ↦ none) xs db) (x : Fin M)
    {steps : List (Task M)} (logged : ∀ t ∈ steps, t.1 ≤ n ∧ t.2 ∈ xs)
    (ready : Ready db (.real (Sig := Unit) (causal tr q a))) :
    let p := Packet.real (Sig := Unit) (causal tr q a)
    Flags.mk (revisit steps (mark tr xs x false) n xs p)
      (revisit steps (mark tr xs x true) n xs p) =
      checks (tr.base n).state x (tr.idx q).state.hist.rank := by
  dsimp only
  rw [revisit_eq tr last path old x false logged ready,
    revisit_eq tr last path old x true logged ready]
  have earlier := old.trans last
  have eq := issued_packet tr pub thenKnown earlier
  rw [← eq] at ready ⊢
  exact flags_later (material tr earlier) path (issued_archive tr pub thenKnown earlier) ready x
    (tr.later old last) (tr.sound n last).valid (located_trace tr last)

end BeeKEMVariants.Dynamic.D1Paid
end
