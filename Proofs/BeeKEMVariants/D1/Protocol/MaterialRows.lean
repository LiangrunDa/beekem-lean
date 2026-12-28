module

public import Proofs.BeeKEMVariants.D1.Protocol.Material

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open Security Head.LocalName
open Head.Relay
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

def number (y : Name (Fin M)) := Nat.pair y.1.val y.2

theorem injective : Function.Injective (@number M) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  have same := congrArg Nat.unpair eq
  simp only [number,Nat.unpair_pair] at same
  exact Prod.ext (Fin.ext (Prod.mk.inj same).1) (Prod.mk.inj same).2

abbrev Rows := List (ℕ × ℕ)
abbrev Report (M : ℕ) := Header (Fin M) × List (Note (Fin M) Unit)

def load (p : Report M) : Rows :=
  (p.1.refs.filterMap Sum.getRight?).flatMap fun j ↦
    (names p.2).map fun key ↦ (number (p.1.name.1,j),number key)

def rows (xs : List (Report M)) : Rows := xs.flatMap load

def keys (xs : List (Report M)) :=
  xs.flatMap fun p ↦ (p.1.refs.filterMap Sum.getRight?).map fun j ↦ (p.1.name.1,j)

abbrev Index (M : ℕ) := Name (Fin M) → Finset (Name (Fin M))

def dictionary (n : ℕ) : Index M :=
  fun p ↦ HotWire.entries (HotWire.through (HotWire.archive tr n p.1) p.2)

def Accurate (idx : Index M) (p : Report M) :=
  ∀ j ∈ p.1.refs.filterMap Sum.getRight?, (names p.2).toFinset = idx (p.1.name.1,j)

def report (n : ℕ) (b : Fin Q) (e : Event (Fin M)) : Report M :=
  (Meta.causal tr b e,response tr n b e)

theorem accurate (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q) :
    Accurate (dictionary tr n) (report tr n b e) := by
  intro j hit
  obtain ⟨r,mem,yes⟩ := List.mem_filterMap.mp hit
  cases r with
  | inl a => contradiction
  | inr k =>
    obtain rfl : k = j := Option.some.inj yes
    simp only [report,Meta.author_count tr pub,dictionary]
    exact receipt tr prior.le bound mem

theorem key_of {xs : List (Report M)} {p : Report M} (stored : p ∈ xs)
    (hit : Sum.inr j ∈ p.1.refs) : (p.1.name.1,j) ∈ keys xs := by
  exact List.mem_flatMap.mpr ⟨p,stored,List.mem_map.mpr ⟨j,List.mem_filterMap.mpr
    ⟨_,hit,rfl⟩,rfl⟩⟩
variable {idx : Index M} {xs : List (Report M)} {key : Name (Fin M)}

theorem installed (valid : ∀ p ∈ xs, Accurate idx p) (found : key ∈ keys xs) (i : ℕ) :
    (number key,i) ∈ rows xs ↔ i ∈ (idx key).image number := by
  constructor
  · intro hit
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp hit
    obtain ⟨k,hk,m⟩ := List.mem_flatMap.mp m
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp m
    obtain ⟨same,rfl⟩ := Prod.mk.inj eq
    obtain rfl := injective same
    rw [← valid p hp k hk]
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha)
  intro hi
  obtain ⟨p,hp,hit⟩ := List.mem_flatMap.mp found
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hit
  rw [← valid p hp k hk] at hi
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  exact List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr
    ⟨a,List.mem_toFinset.mp ha,rfl⟩⟩⟩

theorem append_rows (xs ys : List (Report M)) : rows (xs ++ ys) = rows xs ++ rows ys := by
  rw [rows,List.flatMap_append]
  rfl
theorem count_report (n : ℕ) (b : Fin Q) (e : Event (Fin M)) :
    (load (report tr n b e)).length = (names (response tr n b e)).length := by
  let rs := (HotWire.refs tr b e).filterMap Sum.getRight?
  have le := HotWire.one_aux tr b e
  change rs.length ≤ 1 at le
  change (rs.flatMap fun j ↦ (names (response tr n b e)).map fun key ↦
    (number ((Meta.causal tr b e).name.1,j),number key)).length = _
  cases eq : rs with
  | nil =>
    rw [absent tr eq]
    rfl
  | cons k ks =>
    rw [eq,List.length_cons] at le
    have len : ks = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [len,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map]

theorem count (n : ℕ) (bs : List (Fin Q × Event (Fin M))) :
    (rows (bs.map fun p ↦ report tr n p.1 p.2)).length =
      (bs.map fun p ↦ (names (response tr n p.1 p.2)).length).sum := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    simp only [rows,List.map_cons,List.flatMap_cons,List.length_append,count_report,List.sum_cons]
    exact congrArg (_ + ·) ih
end Proofs.BeeKEM.Variants.C1.Material
