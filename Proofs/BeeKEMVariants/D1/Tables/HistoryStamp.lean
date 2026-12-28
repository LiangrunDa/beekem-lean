module

public import Proofs.BeeKEMVariants.D1.Tables.HistoryDelivery

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

namespace Named
open Head.LocalName HotRoster

variable {M i : Nat} {st : Ledger.State (Fin M)} {r : Request (Fin M)}

structure Stamp (M : Nat) where
  event : Variants.C1.Event (Fin M)
  past : Nat
  count : Nat
  tag : Nat

def stamp (a : Item M) : Stamp M := ⟨a.event,a.past,a.count,a.tag⟩

abbrev Metadata (M : Nat) := Name (Fin M) → Stamp M

def localize (db : Metadata M) (addr : Name (Fin M) → Nat) (v : Name (Fin M)) : Item M :=
  let a := db v
  ⟨a.event,addr v,a.past,a.count,a.tag⟩

def Stamped (st : Ledger.State (Fin M)) (db : Metadata M) :=
  ∀ j ∈ st.hist.seen, db (address st j) = stamp (incoming st.hist j)

def issue (db : Metadata M) (v : Name (Fin M)) (a : Stamp M) : Metadata M :=
  Function.update db v a

def record (st : Ledger.State (Fin M)) (r : Request (Fin M)) (db : Metadata M) :=
  match Ledger.plan st r with
  | .publish a => issue db (a.author,st.count a.author + 1) (stamp (localItem st.hist a))
  | _ => db

variable {db : Metadata M}

theorem emit {a : Variants.C1.Event (Fin M)} {idx : Range.Index}
    (rep : Range.Index.Represents st.hist.dag st.hist.event (st.hist.inbox a.author) idx)
    (sent : Ledger.plan st r = .publish a) :
    record st r db = issue db (a.author,st.count a.author + 1)
      ⟨a,idx.n,drops st.hist (st.hist.inbox a.author) a.author,
        Threshold.tau st.hist.dag st.hist.event (st.hist.inbox a.author) a.author⟩ := by
  rw [record,sent]
  dsimp only
  rw [rep.count]
  rfl

theorem Stamped.step (ok : Ledger.Valid st) (good : Stamped st db) (r : Request (Fin M)) :
    Stamped (Ledger.step st r) (record st r db) := by
  have stable (j) (old : j ∈ st.hist.seen) :
      db (address (Ledger.step st r) j) = stamp (incoming (Ledger.step st r).hist j) := by
    rw [address_stable ok (Ledger.step_progress _ _) old,old_item (Ledger.step_extends _ _) old]
    exact good j old
  intro j hj
  rw [record]
  cases sent : Ledger.plan st r with
  | publish a =>
    have name := published_address sent (Ledger.Progress.refl _)
    have eq := Ledger.history_publish sent
    have live : st.hist.rank ∈ (Ledger.step st r).hist.seen := by
      rw [eq]
      exact Finset.mem_insert_self ..
    dsimp only
    rw [← name]
    by_cases same : j = st.hist.rank
    · rw [same,issue,Function.update_self,eq,HotRoster.sent]
    have ne : address (Ledger.step st r) j ≠ address (Ledger.step st r) st.hist.rank :=
      fun collide ↦ same (address_injective (Ledger.valid_step ok r) hj live collide)
    rw [issue,Function.update_of_ne ne]
    rw [eq] at hj
    exact stable j ((Finset.mem_insert.mp hj).resolve_left same)
  | _ =>
    apply stable
    rw [Head.Trace.history,sent] at hj
    exact hj

def chronicle (st : Ledger.State (Fin M)) (db : Metadata M) :
    List (Request (Fin M)) → Metadata M
  | [] => db
  | r::rs => chronicle (Ledger.step st r) (record st r db) rs

theorem Stamped.prefix (ok : Ledger.Valid st) (good : Stamped st db)
    (rs : List (Request (Fin M))) :
    Stamped (Ledger.run st rs) (chronicle st db rs) := by
  induction rs generalizing st db with
  | nil => exact good
  | cons r rs ih => exact ih (Ledger.valid_step ok r) (good.step ok r)

theorem stamped (anchor : Fin M) (init : Metadata M) (rs : List (Request (Fin M))) :
    Stamped (final anchor rs) (chronicle (Ledger.init anchor) init rs) :=
  Stamped.prefix (Ledger.valid_init anchor)
    (by intro j hj; exact (Finset.notMem_empty _ hj).elim) rs

theorem Stamped.attach (good : Stamped st db) (addr : Name (Fin M) → Nat)
    {s : View} (known : i ∈ st.hist.seen) :
    ∀ j ∈ st.hist.dag.atEvent i \ s, localize db addr (address st j) =
      CatchUp.moveItem (addr ∘ address st) (incoming st.hist j) := by
  intro j hj
  have old : j ∈ st.hist.seen := by
    rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1 with rfl | past
    · exact known
    exact st.hist.closed _ known past
  rw [localize,good _ old]
  rfl

end Named
end BeeKEMVariants.Dynamic.HistoryPull
