module

public import Proofs.BeeKEMVariants.D1.Transport.NameRelay

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName.Order

open Security Boundary

variable {U Sig : Type} {xs ys : List (Packet U Sig)} {id : Name U}
  {d : DAG} {s : View} {i j : ℕ} {ids : List ℕ}

def look (xs : List (Packet U Sig)) : ℕ → Option (Name U)
  | 0 => none
  | n + 1 => (visible xs)[n]?

variable [DecidableEq U]

def slot (xs : List (Packet U Sig)) (id : Name U) := (visible xs).idxOf id + 1

theorem slot_append (ys : List (Packet U Sig)) (mem : id ∈ visible xs) :
    slot (xs ++ ys) id = slot xs id := by
  rw [slot, visible_append, List.idxOf_append_of_mem mem, slot]

theorem slot_fresh (h : Header U) (fresh : h.name ∉ visible xs) :
    slot (xs ++ [.real h]) h.name = (visible xs).length + 1 := by
  rw [slot, visible_append, List.idxOf_append_of_notMem fresh]
  change _ + List.idxOf h.name [h.name] + 1 = _
  rw [List.idxOf_cons_eq _ rfl, Nat.add_zero]

theorem lookup_slot (mem : id ∈ visible xs) : look xs (slot xs id) = some id :=
  List.getElem?_idxOf mem

theorem slot_lookup (nd : (visible xs).Nodup) (hit : look xs i = some id) :
    id ∈ visible xs ∧ slot xs id = i := by
  cases i with
  | zero => cases hit
  | succ i =>
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hit
    subst id
    exact ⟨List.getElem_mem _, congrArg Nat.succ (nd.idxOf_getElem i lt)⟩

def past (xs : List (Packet U Sig)) (k : ℕ) : View :=
  (look xs k).elim ∅ fun a ↦ ((replay xs (.inl a)).erase a).image (slot xs)

structure Good (xs : List (Packet U Sig)) : Prop where
  ranked : ∀ {i j}, i ∈ past xs j → i < j
  trans : ∀ {i j}, i ∈ past xs j → past xs i ⊆ past xs j

def graph (xs : List (Packet U Sig)) (ok : Good xs) : DAG :=
  ⟨past xs, ok.ranked, ok.trans⟩

def pos (ids : List ℕ) (i : ℕ) := ids.idxOf i + 1

theorem listed (t : Topo d s ids) : i ∈ ids ↔ i ∈ s := by
  rw [← t.listed, List.mem_toFinset]

theorem earlier (t : Topo d s ids) (hc : d.Closed s) (hj : j ∈ s) (before : i ∈ d.past j) :
    pos ids i < pos ids j := by
  have a := (listed t).mpr (hc j hj before)
  have b := (listed t).mpr hj
  have lt : ids.idxOf i < ids.idxOf j := by
    by_contra! le
    rcases le.eq_or_lt with same | strict
    · have eq := (List.idxOf_inj b).mp same
      exact d.not_past i (eq ▸ before)
    · have rel := List.pairwise_iff_getElem.mp t.order _ _
        (List.idxOf_lt_length_iff.mpr b) (List.idxOf_lt_length_iff.mpr a) strict
      simp only [List.getElem_idxOf] at rel
      exact rel before
  exact Nat.succ_lt_succ lt

variable {st : Ledger.State U}

structure Decoded (st : Ledger.State U) (s : View) (ids : List ℕ)
    (xs : List (Packet U Sig)) : Prop where
  valid : Ledger.Valid st
  sub : s ⊆ st.hist.seen
  closed : st.hist.dag.Closed s
  order : Topo st.hist.dag s ids
  trace : visible xs = ids.map (address st)
  pastEq : ∀ i ∈ s, (replay xs (.inl (address st i))).erase (address st i) =
    (st.hist.dag.past i).image (address st)

theorem Decoded.nodup (ok : Decoded st s ids xs) : (visible xs).Nodup := by
  rw [ok.trace]
  exact ok.order.nodup.map_on fun _ a _ b ↦
    address_injective ok.valid (ok.sub ((listed ok.order).mp a))
      (ok.sub ((listed ok.order).mp b))

theorem Decoded.local_id (ok : Decoded st s ids xs) (hi : i ∈ s) :
    look xs (pos ids i) = some (address st i) ∧
      slot xs (address st i) = pos ids i := by
  have m := (listed ok.order).mpr hi
  have hit : look xs (pos ids i) = some (address st i) := by
    rw [pos, look, ok.trace, List.getElem?_map, List.getElem?_idxOf m]
    rfl
  exact ⟨hit, (slot_lookup ok.nodup hit).2⟩

theorem Decoded.past (ok : Decoded st s ids xs) (hi : i ∈ s) :
    Order.past xs (pos ids i) = (st.hist.dag.past i).image (pos ids) := by
  rw [Order.past, (ok.local_id hi).1, Option.elim_some, ok.pastEq i hi, Finset.image_image]
  exact Finset.image_congr fun j hj ↦ (ok.local_id (ok.closed i hi hj)).2

theorem Decoded.contains (ok : Decoded st s ids xs) (hit : i ∈ Order.past xs j) :
    ∃ k ∈ s, j = pos ids k ∧ ∃ a ∈ st.hist.dag.past k, i = pos ids a := by
  cases h : look xs j with
  | none => simp [Order.past, h] at hit
  | some n =>
    obtain ⟨mem, eq⟩ := slot_lookup ok.nodup h
    rw [ok.trace] at mem
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
    have inside := (listed ok.order).mp hk
    have same := eq.symm.trans (ok.local_id inside).2
    rw [same, ok.past inside] at hit
    obtain ⟨a, ha, equal⟩ := Finset.mem_image.mp hit
    exact ⟨k, inside, same, a, ha, equal.symm⟩

theorem Decoded.good (ok : Decoded st s ids xs) : Good xs := by
  constructor
  · intro i j hit
    obtain ⟨k, hk, rfl, a, ha, rfl⟩ := ok.contains hit
    exact earlier ok.order ok.closed hk ha
  · intro i j hit
    obtain ⟨k, hk, rfl, a, ha, rfl⟩ := ok.contains hit
    rw [ok.past (ok.closed k hk ha), ok.past hk]
    exact Finset.image_mono _ (st.hist.dag.trans ha)

variable {M : ℕ}

theorem local_graph (sign : Hot.Authorize (Fin M) Sig) (anchor : Fin M)
    (rs : List (Request (Fin M))) (sub : s ⊆ (final anchor rs).hist.seen)
    (closed : (final anchor rs).hist.dag.Closed s)
    (top : Topo (final anchor rs).hist.dag s ids) :
    let st := final anchor rs
    ∃ xs out, ∃ good : Good xs, Path (Hot.OnWire sign anchor rs) (fun _ ↦ none) xs out ∧
      visible xs = ids.map (address st) ∧ (visible xs).Nodup ∧
      ∀ i ∈ s, look xs (pos ids i) = some (address st i) ∧
        slot xs (address st i) = pos ids i ∧
        (graph xs good).past (pos ids i) = (st.hist.dag.past i).image (pos ids) := by
  obtain ⟨xs, out, path, seq, all⟩ := Hot.named_run sign anchor rs sub closed top
  have ok : Decoded (final anchor rs) s ids xs :=
    ⟨Ledger.valid_run (Ledger.valid_init anchor) rs, sub, closed, top, seq, fun i hi ↦ (all i hi).2⟩
  exact ⟨xs, out, ok.good, path, seq, ok.nodup,
    fun i hi ↦ ⟨(ok.local_id hi).1, (ok.local_id hi).2, ok.past hi⟩⟩

end Proofs.BeeKEM.Variants.C1.Head.LocalName.Order
