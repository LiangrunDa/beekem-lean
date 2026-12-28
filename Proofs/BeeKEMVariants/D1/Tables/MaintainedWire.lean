module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedModel
public import Proofs.BeeKEMVariants.D1.History.PaidTrace

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {Q : Nat} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {φ : Slots M} {tape : Fin Q → Input M} {w : Network M} {msg : Input M}
    {n : Nat} {q : Fin Q}

variable {r : Request (Fin M)} {u a : Fin M} {j : Nat}

open Head.LocalName HistoryPull.Named
open D1Wire.Meta (token archiveHeaders papers pool)

abbrev Resolve (M : Nat) := Fin M → Name (Fin M) → Nat

def handles (loc : Resolve M) : Slots M :=
  fun x j ↦ if j = 0 then 0 else loc x (address (tr.base Q).state j)

def metadata (init : Metadata M) (n : Nat) :=
  chronicle (Ledger.init tr.anchor) init (Home.requests tr n)

theorem metadata_ok (init : Metadata M) (n : Nat) (le : n ≤ Q) :
    Stamped (tr.base n).state (metadata tr init n) := by
  have proof := stamped tr.anchor init (Home.requests tr n)
  rw [final,Home.ledger_eq tr n le] at proof
  exact proof

def seen (st : Ledger.State (Fin M)) (x : Fin M) : Ptr (Fin M) → Bool
  | .inl v => D1Paid.done (D1Paid.received st x) v
  | .inr _ => false

variable {D : Directory (Fin M) Unit}

theorem installed (x : Fin M) (n : Nat) (le : n ≤ Q)
    (ok : Verified (token M) (tr.base n).state (archiveHeaders tr n) (papers tr n) D) :
    HistoryPull.Processed ok.atlas (seen (tr.base n).state x) ((tr.base n).state.hist.inbox x) := by
  let st := (tr.base n).state
  have valid := (tr.sound n le).valid
  constructor
  · intro v old
    cases v with
    | inr => contradiction
    | inl id =>
      change decide (id ∈ (st.hist.inbox x).image (address st)) = true at old
      obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp (of_decide_eq_true old)
      change meaning D st _ _ ⊆ _
      cases h : D.load (.inl (address st i)) with
      | none => simp [meaning,h]
      | some p =>
        rw [meaning,h,Option.elim_some,raw_at valid (st.hist.sub x mem)]
        exact st.hist.dag.event_subset (st.hist.localClosed x) mem
  intro v i label old
  obtain ⟨mem,rfl⟩ := tag_at valid label
  exact (D1Paid.done_iff valid mem).mpr old

theorem archive_ok (n : Nat) (le : n ≤ Q) (auth : Published (pool tr n) D.get)
    (localOK : Title D (pool tr n)) :
    Verified (token M) (tr.base n).state (archiveHeaders tr n) (papers tr n) D ∧
    ∀ i ∈ (tr.base n).state.hist.seen, ∃ p, D.load (.inl (address (tr.base n).state i)) = some p :=
  ⟨verified (D1Paid.material tr le) auth localOK,fun _ h ↦
    HistoryPull.Named.main (D1Paid.material tr le) auth h⟩

theorem attached (n : Nat) (le : n ≤ Q) (init : Metadata M) (loc : Resolve M)
    (x : Fin M) (known : i ∈ (tr.base n).state.hist.seen) :
    let st := (tr.base n).state
    ∀ j ∈ st.hist.dag.atEvent i \ st.hist.inbox x,
      localize (metadata tr init n) (loc x) (address st j) =
        CatchUp.moveItem (handles tr loc x) (incoming st.hist j) := by
  intro st j hj
  have old : j ∈ st.hist.seen := by
    rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1 with rfl | past
    · exact known
    exact st.hist.closed _ known past
  have keep := address_stable (tr.sound n le).valid (Home.progress tr le le_rfl) old
  rw [localize,(metadata_ok tr init n le) j old]
  simp only [HistoryPull.Named.stamp,st,handles,CatchUp.moveItem,HotRoster.incoming,item,keep,
    ite_eq_right (Nat.ne_of_gt (st.hist.positive j old))]

end BeeKEMVariants.Dynamic.Maintained
