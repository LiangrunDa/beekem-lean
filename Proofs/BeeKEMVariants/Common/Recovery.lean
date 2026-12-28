module

public import Proofs.BeeKEM.Correctness
public import Proofs.BeeKEM.Wallet
public import Proofs.BeeKEM.Security.IdealSecret
public import Proofs.BeeKEM.Security.GeneralOperationLog

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1

open Security.IdealSecret (Bits)

variable {U : Type}

inductive Event (U : Type) where
  | grant (a x : U)
  | join (x : U)
  | update (x : U)
  | remove (a x : U)

def Event.author : Event U → U
  | .grant a _ | .remove a _ => a
  | .join x | .update x => x

def Event.row : Event U → Option U
  | .join x | .update x => some x
  | _ => none

theorem Event.author_of_row {v : Event U} {x : U} (h : v.row = some x) :
    v.author = x := by
  cases v <;> simp_all [Event.row, Event.author]

def Member (d : DAG) (v : Nat → Event U) (s : View) (x : U) : Prop :=
  if _hs : s.Nonempty then
    (Member d v (d.prior s) x ∨ ∃ j ∈ d.batch s, v j = .join x) ∧
      ¬ ∃ j ∈ d.batch s, ∃ a, v j = .remove a x
  else False
termination_by s.card
decreasing_by exact Finset.card_lt_card (d.prior_lt _hs)

variable {d : DAG} {v : Nat → Event U} {s : View} {x : U} {i j k : Nat}

theorem member_event :
    Member d v (d.atEvent i) x ↔
      (Member d v (d.past i) x ∨ v i = .join x) ∧ ¬ ∃ a, v i = .remove a x := by
  have hs : (d.atEvent i).Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
  rw [Member, dite_eq_left hs]
  simp

variable [DecidableEq U]

def rows (v : Nat → Event U) (s : View) (x : U) : View :=
  s.filter fun j ↦ (v j).row = some x

theorem rows_mono {s t : View} (h : s ⊆ t) : rows v s x ⊆ rows v t x :=
  fun _ hj ↦ Finset.mem_filter.mpr
    ⟨h (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩

theorem has_row (h : Member d v s x) : (rows v s x).Nonempty := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [Member] at h
    split at h
    · rename_i hs
      rcases h.1 with old | ⟨j, hj, act⟩
      · exact (ih _ (d.prior_lt hs) old).mono (rows_mono (d.prior_lt hs).1)
      · exact ⟨j, Finset.mem_filter.mpr ⟨d.batch_sub _ hj, by rw [act]; rfl⟩⟩
    · contradiction

def Event.structural : Event U → Bool
  | .grant .. => false
  | _ => true

def structuralView (v : Nat → Event U) (s : View) : View :=
  s.filter fun j ↦ (v j).structural

def structuralDAG (d : DAG) (v : Nat → Event U) : DAG where
  past i := structuralView v (d.past i)
  ranked h := d.ranked (Finset.mem_filter.mp h).1
  trans h _ m := Finset.mem_filter.mpr
    ⟨d.trans (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp m).1,
      (Finset.mem_filter.mp m).2⟩

def Active (d : DAG) (v : Nat → Event U) (s : View) (x : U) : Prop :=
  Member (structuralDAG d v) v (structuralView v s) x

omit [DecidableEq U] in
theorem active_event (hr : (v i).structural) :
    Active d v (d.atEvent i) x ↔
      (Active d v (d.past i) x ∨ v i = .join x) ∧ ¬ ∃ a, v i = .remove a x := by
  have eq : structuralView v (d.atEvent i) = (structuralDAG d v).atEvent i := by
    simp [structuralView, DAG.atEvent, structuralDAG, Finset.filter_insert, hr]
  unfold Active
  rw [eq, member_event]
  rfl

omit [DecidableEq U] in
theorem active_grant {a y : U} (hg : v i = .grant a y) :
    Active d v (d.atEvent i) x ↔ Active d v (d.past i) x := by
  have eq : structuralView v (d.atEvent i) = structuralView v (d.past i) := by
    rw [structuralView, DAG.atEvent, Finset.filter_insert]
    simp [hg, Event.structural, structuralView]
  rw [Active, eq]
  rfl

theorem active_rows (h : Active d v s x) : (rows v s x).Nonempty :=
  (has_row h).mono (rows_mono (Finset.filter_subset _ _))

def source (h : Active d v (d.atEvent i) x) : Nat :=
  (rows v (d.atEvent i) x).max' (active_rows h)

theorem source_mem (h : Active d v (d.atEvent i) x) :
    source h ∈ rows v (d.atEvent i) x :=
  Finset.max'_mem _ _

theorem source_latest (h : Active d v (d.atEvent i) x)
    (hj : j ∈ rows v (d.atEvent i) x) : j ≤ source h :=
  Finset.le_max' _ _ hj

theorem source_self (h : Active d v (d.atEvent i) x) (hr : (v i).row = some x) :
    source h = i := by
  have hs : (d.atEvent i).Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
  apply le_antisymm _ (source_latest h (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hr⟩))
  exact (Finset.le_max' _ _ (Finset.mem_filter.mp (source_mem h)).1).trans_eq
    (d.max_event i hs)

theorem mine_rows {world : View} {inbox : U → View} (sub : ∀ u, inbox u ⊆ world)
    (mine : ∀ j ∈ world, j ∈ inbox (v j).author) :
    rows v (inbox x) x = rows v world x := by
  refine Finset.Subset.antisymm (rows_mono (sub x)) ?_
  intro j hj
  obtain ⟨m, r⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨(Event.author_of_row r) ▸ mine j m, r⟩

def Ordered (d : DAG) (v : Nat → Event U) (s : View) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a < b → (v a).author = (v b).author → a ∈ d.past b

theorem unseen_eq (hc : d.Closed s) (hi : i ∈ s) (ord : Ordered d v s)
    (h : Active d v (d.atEvent i) x) :
    rows v s x \ rows v (d.atEvent i) x =
      (rows v s x).filter (source h < ·) := by
  ext j
  rw [Finset.mem_sdiff, Finset.mem_filter]
  apply and_congr_right
  intro hj
  constructor
  · intro out
    by_contra! le
    rcases le.eq_or_lt with rfl | lt
    · exact out (source_mem h)
    have e := Finset.mem_filter.mp (source_mem h)
    have a := Finset.mem_filter.mp hj
    have same := (Event.author_of_row a.2).trans (Event.author_of_row e.2).symm
    have past := ord _ a.1 _ (d.event_subset hc hi e.1) lt same
    exact out (Finset.mem_filter.mpr ⟨d.event_closed i _ e.1 past, a.2⟩)
  · exact fun gt mem ↦ gt.not_ge (source_latest h mem)

theorem retained_iff (hc : d.Closed s) (hi : i ∈ s) (ord : Ordered d v s)
    (h : Active d v (d.atEvent i) x) :
    source h ∈ (Retention.last k).keep (rows v s x) ↔
      (rows v s x \ rows v (d.atEvent i) x).card < k := by
  rw [unseen_eq hc hi ord h]
  exact mem_newest (rows_mono (d.event_subset hc hi) (source_mem h))

def issued (v : Nat → Event U) (s : View) (x : U) : View :=
  (rows v s x).image Nat.succ

def Bound (v : Nat → Event U) (s : View) (x : U) (b : Nat) : Prop :=
  b = 0 ∨ b ∈ issued v s x

theorem issued_after (v : Nat → Event U) (s : View) (x : U) (j : Nat) :
    ((issued v s x).filter (j + 1 < ·)).card =
      ((rows v s x).filter (j < ·)).card := by
  have eq : (issued v s x).filter (j + 1 < ·) =
      ((rows v s x).filter (j < ·)).image Nat.succ := by
    ext t
    cases t <;> simp [issued]
  rw [eq, Finset.card_image_of_injective _ Nat.succ_injective]

theorem bound_iff (hc : d.Closed s) (hi : i ∈ s) (h : Active d v (d.atEvent i) x) :
    ((issued v s x).card ≤ k ∨
      ∃ b, Bound v (d.atEvent i) x b ∧ ((issued v s x).filter (b < ·)).card < k) ↔
      source h ∈ (Retention.last k).keep (rows v s x) := by
  have he := rows_mono (d.event_subset hc hi) (source_mem h)
  change _ ↔ source h ∈ ((rows v s x).sort (· ≥ ·)).take k
  rw [mem_newest he, ← issued_after]
  constructor
  · rintro (fits | ⟨b, hb, few⟩)
    · have sub : (issued v s x).filter (source h + 1 < ·) ⊂ issued v s x := by
        refine ⟨Finset.filter_subset _ _, fun bad ↦ ?_⟩
        have m : source h + 1 ∈ issued v s x := Finset.mem_image_of_mem _ he
        exact lt_irrefl _ (Finset.mem_filter.mp (bad m)).2
      exact (Finset.card_lt_card sub).trans_le fits
    · have le : b ≤ source h + 1 := by
        rcases hb with rfl | hb
        · exact Nat.zero_le _
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact Nat.succ_le_succ (source_latest h ha)
      apply lt_of_le_of_lt _ few
      apply Finset.card_le_card
      intro j hj
      obtain ⟨m, gt⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨m, le.trans_lt gt⟩
  · exact fun age ↦ .inr ⟨_, .inr (Finset.mem_image_of_mem _ (source_mem h)), age⟩

open Security

structure Logged (v : Nat → Event U) (world : View) (qs : List (Query U)) : Prop where
  positive : ∀ j ∈ world, 0 < j
  update : ∀ j ∈ world, ∀ x, Query.update x j ∈ qs ↔ (v j).row = some x

variable {world : View} {qs : List (Query U)}

theorem Logged.rows_raw (log : Logged v world qs) (sub : s ⊆ world) :
    rows v s x = rotations qs s x := by
  ext j
  rw [mem_rotations, rows, Finset.mem_filter]
  exact and_congr_right fun hj ↦ (log.update j (sub hj) x).symm

theorem Logged.rows_eq (log : Logged v world qs) (sub : s ⊆ world) :
    rows v s x = rotations (operationLog world qs) s x := by
  ext j
  rw [mem_rotations, operationLog.update, rows, Finset.mem_filter]
  exact and_congr_right fun hj ↦ by simp [sub hj, log.update j (sub hj)]

omit [DecidableEq U] in
theorem Logged.ordered (log : Logged v world qs) (ord : Ordered d v world) (x : U) :
    OrderedRotations d (operationLog world qs) x := by
  intro a b h₁ h₂
  obtain ⟨r₁, m₁⟩ := operationLog.update.mp h₁
  obtain ⟨r₂, m₂⟩ := operationLog.update.mp h₂
  have eq := (Event.author_of_row ((log.update _ m₁ x).mp r₁)).trans
    (Event.author_of_row ((log.update _ m₂ x).mp r₂)).symm
  rcases lt_trichotomy a b with l | l | l
  · exact .inl (Finset.mem_insert_of_mem (ord a m₁ b m₂ l eq))
  · exact .inl (Finset.mem_insert.mpr (.inl l))
  · exact .inr (Finset.mem_insert_of_mem (ord b m₂ a m₁ l eq.symm))

theorem Logged.latest_row (log : Logged v world qs) (hc : d.Closed world) (hi : i ∈ world)
    (h : Active d v (d.atEvent i) x) :
    0 < source h ∧ Query.update x (source h) ∈ operationLog world qs ∧
      ∀ j ∈ d.atEvent i, Query.update x j ∈ qs → j ≤ source h := by
  obtain ⟨e, he⟩ := Finset.mem_filter.mp (source_mem h)
  have m := d.event_subset hc hi e
  refine ⟨log.positive _ m, operationLog.update.mpr ⟨(log.update _ m x).mpr he, m⟩, ?_⟩
  intro j hj rot
  exact source_latest h (Finset.mem_filter.mpr ⟨hj, (log.update _ (d.event_subset hc hi hj) x).mp rot⟩)

def latest (v : Nat → Event U) (s : View) (x : U) : Option Nat :=
  if hl : (rows v s x).Nonempty then some ((rows v s x).max' hl) else none

theorem latest_history (hc : d.Closed s) (hi : i ∈ s) (h : Active d v (d.atEvent i) x) :
    latest v (s ∩ d.atEvent i) x = some (source h) := by
  rw [Finset.inter_eq_right.mpr (d.event_subset hc hi), latest, dite_eq_left (active_rows h)]
  rfl

variable {P : Suite} {n : Nat}

def mask (enc : P.DK → Bits n) (a : P.PK) (t : P.SK) (J : Bits n) : Bits n :=
  fun b ↦ Bool.xor (J b) (enc (P.share a t) b)

theorem open_mask (K : Keys P) (enc : P.DK → Bits n) {a : P.PK} {t : P.SK}
    (good : K.sk a = t) (p : P.PK) (J : Bits n) :
    mask enc a (K.sk p) (mask enc p t J) = J := by
  subst t
  funext b
  unfold mask
  rw [K.symmetry a p]
  cases J b <;> cases enc (P.share a (K.sk p)) b <;> rfl

def wallet (K : Keys P) (pk : Nat → P.PK) (ids : List Nat) : List (Nat × P.SK) :=
  ids.map fun j ↦ (j, K.sk (pk j))

theorem lookup_wallet (K : Keys P) (pk : Nat → P.PK) (ids : List Nat) (a : Nat) :
    (wallet K pk ids).lookup a = if a ∈ ids then some (K.sk (pk a)) else none := by
  induction ids with
  | nil => simp [wallet]
  | cons j js ih =>
    by_cases he : a = j
    · subst j
      simp [wallet]
    · simp [wallet, List.lookup_cons, he, beq_eq_false_iff_ne.mpr he] at ih ⊢
      exact ih

def recover (d : DAG) (v : Nat → Event U) (s : View) (i : Nat) (x : U)
    (enc : P.DK → Bits n) (a : P.PK) (cell : Option (Bits n))
    (keys : List (Nat × P.SK)) : Option (Bits n) := do
  let c ← cell
  let e ← latest v (s ∩ d.atEvent i) x
  let sx ← keys.lookup e
  pure (mask enc a sx c)

theorem recover_expected (hc : d.Closed s) (hi : i ∈ s)
    (h : Active d v (d.atEvent i) x) (K : Keys P) (pk : Nat → P.PK)
    (enc : P.DK → Bits n) {a : P.PK} {t : P.SK} (good : K.sk a = t)
    (J : Bits n) (ids : List Nat) :
    recover d v s i x enc a (some (mask enc (pk (source h)) t J)) (wallet K pk ids) =
      if source h ∈ ids then some J else none := by
  by_cases hmem : source h ∈ ids <;>
    simp [recover, latest_history hc hi h, lookup_wallet, hmem, open_mask K enc good]

theorem window (hc : d.Closed s) (hi : i ∈ s) (ord : Ordered d v s)
    (h : Active d v (d.atEvent i) x) (K : Keys P) (pk : Nat → P.PK)
    (enc : P.DK → Bits n) {a : P.PK} {t : P.SK} (good : K.sk a = t)
    (J : Bits n) (k : Nat) :
    recover d v s i x enc a (some (mask enc (pk (source h)) t J))
      (wallet K pk ((Retention.last k).keep (rows v s x))) =
      if (rows v s x \ rows v (d.atEvent i) x).card < k then some J else none := by
  simp only [recover_expected hc hi h K pk enc good, retained_iff hc hi ord h]

def stream (sk : Nat → P.SK) (r : View) : List (Nat × P.SK) :=
  (r.sort (· ≥ ·)).reverse.map fun j ↦ (j, sk j)

omit [DecidableEq U] in
theorem wallet_stream (K : Keys P) (pk : Nat → P.PK) (sk : Nat → P.SK) (r : View)
    (pairs : ∀ j ∈ r, K.sk (pk j) = sk j) (k : Nat) :
    (Retention.last k).accumulate (stream (P := P) sk r) =
      wallet K pk ((Retention.last k).keep r) := by
  have eq : (r.sort (· ≥ ·)).map (fun j ↦ (j, sk j)) =
      (r.sort (· ≥ ·)).map (fun j ↦ (j, K.sk (pk j))) := by
    apply List.map_congr_left
    intro j hj
    exact congrArg (Prod.mk j) (pairs j ((Finset.mem_sort _).mp hj)).symm
  simp only [Retention.accumulate_eq, Retention.trim, stream, List.map_reverse,
    List.reverse_reverse, eq, wallet, Retention.keep, List.map_take]

theorem stream_window (hc : d.Closed s) (hi : i ∈ s) (ord : Ordered d v s)
    (h : Active d v (d.atEvent i) x) (K : Keys P) (pk : Nat → P.PK) (sk : Nat → P.SK)
    (pairs : ∀ j ∈ rows v s x, K.sk (pk j) = sk j)
    (enc : P.DK → Bits n) {a : P.PK} {t : P.SK} (good : K.sk a = t)
    (J : Bits n) (k : Nat) :
    let keys := (Retention.last k).accumulate (stream (P := P) sk (rows v s x))
    keys.length ≤ k ∧ recover d v s i x enc a (some (mask enc (pk (source h)) t J)) keys =
      if (rows v s x \ rows v (d.atEvent i) x).card < k then some J else none := by
  refine ⟨Retention.limited k _, ?_⟩
  rw [wallet_stream K pk sk _ pairs]
  exact window hc hi ord h K pk enc good J k

end Proofs.BeeKEM.Variants.C1
