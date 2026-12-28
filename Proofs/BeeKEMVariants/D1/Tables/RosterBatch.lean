module

public import Proofs.BeeKEMVariants.D1.Tables.RosterReverse

@[expose] public section

namespace BeeKEMVariants.Dynamic.HotRoster
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Threshold

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s : View}
    {x : Fin M} {idx : Range.Index}

variable {t : View} {a : Item M} {k : Key M}

def Item.allows (a : Item M) (k : Key M) : Prop :=
  (a.event.structural → stamp k ≤ a.past) ∧ Boundary.target a.event ≠ some (user k)

def propose (idx : Range.Index) (ds : Fin M → Nat) (a : Item M) : Option (Key M) :=
  match a.event with
  | .join x => if accept idx ds a then some (key a.tag x) else none
  | _ => none

theorem proposed (rep : Range.Index.Represents g.dag g.event s idx) (hc : g.dag.Closed s)
    (hi : i ∉ s) (ready : g.dag.past i ⊆ s) (k : Key M) :
    propose idx (drops g s) (incoming g i) = some k ↔
      g.event i = .join (user k) ∧ k ∈ rows g (insert i s) := by
  have ev : (incoming g i).event = g.event i := rfl
  rw [propose,ev]
  cases act : g.event i with
  | join x =>
    have tag (now : Active g.dag g.event (insert i s) x) :
        (incoming g i).tag = tau g.dag g.event (insert i s) x := by
      simpa only [incoming,item,act,Event.author] using (joined_tau hc hi ready act now).symm
    change (if accept idx (drops g s) (incoming g i) then some (key (incoming g i).tag x)
      else none) = some k ↔ _
    have check := accept_iff rep hc hi ready act
    rw [rows_mem]
    constructor
    · split
      · rename_i on
        rintro e
        obtain rfl := Option.some.inj e
        exact ⟨rfl,check.mp on,(tag (check.mp on)).symm⟩
      simp
    rintro ⟨eq,on,same⟩
    obtain rfl := Variants.C1.Event.join.inj eq
    rw [ite_eq_left (check.mpr on),tag on,same,key_user]
  | _ => simp

theorem one_key (rep : Range.Index.Represents g.dag g.event s idx) (hc : g.dag.Closed s)
    (hi : i ∉ s) (ready : g.dag.past i ⊆ s) (k : Key M) :
    k ∈ rows g (insert i s) ↔
      k ∈ rows g s ∧ (incoming g i).allows k ∨ propose idx (drops g s) (incoming g i) = some k := by
  rw [proposed rep hc hi ready]
  by_cases join : g.event i = .join (user k)
  · rw [and_iff_right join]
    refine ⟨Or.inr,fun e ↦ e.elim (fun h ↦ ?_) id⟩
    rw [rows_mem] at h
    rw [after_mem hc hi ready,active_next hc hi ready]
    have real : (g.event i).structural = true := by rw [join]; rfl
    rw [ite_eq_left real]
    exact ⟨⟨Or.inl h.1.1,h.1.2.trans_le (h.2.1 real),h.2.2⟩,h.1.2⟩
  rw [or_iff_left (fun h ↦ join h.1)]
  rw [after_mem hc hi ready,rows_mem,active_next hc hi ready]
  simp only [Item.allows,incoming,item]
  by_cases real : (g.event i).structural = true
  · simp only [real,↓reduceIte,true_implies,or_iff_left join]
    exact ⟨fun ⟨⟨old,le,ne⟩,eq⟩ ↦ ⟨⟨old,eq⟩,eq.symm.trans_le le,ne⟩,
      fun ⟨⟨old,eq⟩,le,ne⟩ ↦ ⟨⟨old,eq.trans_le le,ne⟩,eq⟩⟩
  have no : Boundary.target (g.event i) = none := by
    cases eq : g.event i <;> simp [eq,Event.structural,Boundary.target] at real ⊢
  simp [real,no]

structure Batch (M : Nat) where
  cap : Nat
  gone : Finset (Fin M)
  fresh : Finset (Key M)

def Batch.allows (b : Batch M) (k : Key M) := stamp k ≤ b.cap ∧ user k ∉ b.gone

instance (b : Batch M) (k : Key M) : Decidable (b.allows k) := by
  unfold Batch.allows
  infer_instance

def Batch.prepend (b : Batch M) (a : Item M) (p : Option (Key M)) : Batch M :=
  ⟨if a.event.structural then min a.past b.cap else b.cap,
   match Boundary.target a.event with
   | none => b.gone
   | some x => insert x b.gone,
   match p with
   | none => b.fresh
   | some k => if b.allows k then insert k b.fresh else b.fresh⟩

theorem Batch.allow_prepend (b : Batch M) (a : Item M) (p : Option (Key M)) (k : Key M) :
    (b.prepend a p).allows k ↔ a.allows k ∧ b.allows k := by
  cases real : a.event.structural <;> cases eq : Boundary.target a.event <;>
    simp [Batch.allows,Batch.prepend,Item.allows,eq,real,le_min_iff,ne_comm] <;> tauto

theorem Batch.fresh_prepend (b : Batch M) (a : Item M) (p : Option (Key M)) (k : Key M) :
    k ∈ (b.prepend a p).fresh ↔ p = some k ∧ b.allows k ∨ k ∈ b.fresh := by
  cases p with
  | none => simp [Batch.prepend]
  | some y =>
    by_cases h : b.allows y
    · simp [Batch.prepend,h]
      grind
    simp [Batch.prepend,h]
    grind

def prepare (idx : Range.Index) (ds : Fin M → Nat) : List (Item M) → Batch M
  | [] => ⟨idx.n,∅,∅⟩
  | a::as => (prepare (advance idx a) (recount ds a) as).prepend a (propose idx ds a)

theorem prepare_size (idx : Range.Index) (ds : Fin M → Nat) (as : List (Item M)) :
    (prepare idx ds as).gone.card ≤ as.length ∧ (prepare idx ds as).fresh.card ≤ as.length := by
  induction as generalizing idx ds with
  | nil => simp [prepare]
  | cons a as ih =>
    obtain ⟨k,l⟩ := ih (advance idx a) (recount ds a)
    rw [prepare,List.length_cons]
    constructor
    · simp only [Batch.prepend]
      cases Boundary.target a.event
      · exact k.trans (Nat.le_succ _)
      exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ k)
    simp only [Batch.prepend]
    cases propose idx ds a with
    | none => exact l.trans (Nat.le_succ _)
    | some y =>
      simp only
      split
      · exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ l)
      exact l.trans (Nat.le_succ _)

end BeeKEMVariants.Dynamic.HotRoster
