import Scratch.BeeKEMPPT.Research.matrix.OriginalList
import Scratch.BeeKEMPPT.Research.global.GreedyPool

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h d : ℕ}
section
variable {P : Suite} (i : Wide.Slot q) (r : Pairs P (Wide.count m q h))
    (owner : User m) (t : Tree (User m) P)

def eligible (i : Wide.Slot q) : Address m q h → Bool
  | .inl _ => true
  | .inr (.inl _) => false
  | .inr (.inr (j,_)) => decide (j < i)

def available (m h : ℕ) (i : Wide.Slot q) : List (Index m q h) :=
  (List.finRange (Wide.count m q h)).filter (eligible i ∘ (Wide.code m q h).symm)

def demand (j : ℕ) := (siblingAt t owner j).resolve

def matched : List (Index m q h) :=
  (GreedyPool.pick (pubs r) (available m h i) (requests (demand owner t) t.depth)).getD []

def batch (ok : t.depth ≤ h) (j : Fin t.depth) : List (Index m q h) :=
  if (demand owner t j.val).isEmpty then [Wide.code m q h (spare i ⟨j.val, j.isLt.trans_le ok⟩)]
  else portion (demand owner t) (matched i r owner t) j.val

def picks (hh : 0 < h) (ok : t.depth ≤ h) :=
  chooseLayer hh ok (batch i r owner t ok)

def Covered : Prop := ∃ ds : List (Index m q h),
  ds.Nodup ∧ ds ⊆ available m h i ∧ ds.map (pubs r) = requests (demand owner t) t.depth

theorem matched_spec (ok : Covered i r owner t) :
    let xs := matched i r owner t
    xs.Nodup ∧ xs ⊆ available m h i ∧ xs.map (pubs r) = requests (demand owner t) t.depth := by
  obtain ⟨ds, nd, sub, eq⟩ := ok
  have uniq : (available m h i).Nodup := (List.nodup_finRange _).filter _
  obtain ⟨out, e, good⟩ := GreedyPool.from_witness (pubs r) uniq nd sub eq
  simpa only [matched, e, Option.getD_some] using good

theorem eligible_old {x : Index m q h} (mem : x ∈ available m h i) :
    old i ((Wide.code m q h).symm x) := by
  have good := (List.mem_filter.mp mem).2
  simp only [Function.comp_apply] at good
  generalize (Wide.code m q h).symm x = y at good ⊢
  rcases y with a | ⟨a,j⟩ | ⟨a,j⟩ <;> simp_all [eligible, old]

theorem spare_out (j : Fin h) :
    Wide.code m q h (spare i j) ∉ available m h i := by
  simp [available, spare, eligible]

variable {i r owner t}
theorem batch_old (covers : Covered i r owner t) (ok : t.depth ≤ h)
    (j : Fin t.depth) (x : Index m q h) (mem : x ∈ batch i r owner t ok j) :
    old i ((Wide.code m q h).symm x) := by
  unfold batch at mem
  split at mem
  · rw [List.mem_singleton] at mem
    rw [mem, Equiv.symm_apply_apply]
    trivial
  · exact eligible_old i ((matched_spec _ _ _ _ covers).2.1 (portion_mem mem))

theorem batch_separate (covers : Covered i r owner t) (ok : t.depth ≤ h)
    (j k : Fin t.depth) (x : Index m q h) (left : x ∈ batch i r owner t ok j)
    (right : x ∈ batch i r owner t ok k) : j = k := by
  have spec := matched_spec _ _ _ _ covers
  unfold batch at left right
  split at left <;> split at right
  · rw [List.mem_singleton] at left right
    have eq := (Wide.code m q h).injective (left.symm.trans right)
    exact Fin.ext (congrArg (@Fin.val h) (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj eq))).2)
  · rw [List.mem_singleton] at left
    rw [left] at right
    exact (spare_out _ _ (spec.2.1 (portion_mem right))).elim
  · rw [List.mem_singleton] at right
    rw [right] at left
    exact (spare_out _ _ (spec.2.1 (portion_mem left))).elim
  · rcases lt_trichotomy j.val k.val with lt | eq | gt
    · exact (portion_away spec.1 lt left right).elim
    · exact Fin.ext eq
    · exact (portion_away spec.1 gt right left).elim

theorem batch_names (covers : Covered i r owner t) (ok : t.depth ≤ h) (j : Fin t.depth) :
    (batch i r owner t ok j).map (pubs r) =
      Wide.targets (oldTable r) i owner t ⟨j.val,j.isLt.trans_le ok⟩ := by
  have aligned := portion_map (matched_spec _ _ _ _ covers).2.2 j.isLt
  simp only [batch, Wide.targets, Version.targets, demand] at aligned ⊢
  by_cases e : (siblingAt t owner j.val).resolve.isEmpty = true <;> simp only [e, ↓reduceIte]
  · rfl
  · exact aligned

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (i : Wide.Slot q) (a : Front S z m q h) (owner : User m) (t : Tree (User m) (P z))

theorem admitted (covers : Covered i (pool S z a) owner t) (ok : t.depth ≤ h) :
    Admission S z i a t.depth owner t (picks i (pool S z a) owner t hh ok)
      (batch i (pool S z a) owner t ok) ok where
  names := batch_names covers ok
  prior := batch_old covers ok
  assigned _ _ atX := chooseLayer_at hh ok (batch_separate covers ok) atX

theorem covered_of_addresses (w : Trial S z m q h) (u : Back S z m q h)
    (history : ∃ ds : List (Address m q h),
      ds.map (Wide.table (sheet S z i w a d u)) = requests (demand owner t) t.depth ∧
      ds.Nodup ∧ ∀ x ∈ ds, (∃ y, x = Wide.init y) ∨ ∃ j < i, ∃ l, x = Wide.focus j l) :
    Covered i (pool S z a) owner t := by
  obtain ⟨ds, maps, nd, oldSrc⟩ := history
  have valid (x) (mem : x ∈ ds) : eligible i x = true ∧ old i x := by
    rcases oldSrc x mem with ⟨_,rfl⟩ | ⟨j, lt, _, rfl⟩
    · exact ⟨rfl,trivial⟩
    · exact ⟨decide_eq_true lt,lt⟩
  refine ⟨ds.map (Wide.code m q h), nd.map (Wide.code m q h).injective, ?_, ?_⟩
  · intro y mem
    obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp mem
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using (valid x hmem).1⟩
  · rw [List.map_map, ← maps]
    refine List.map_congr_left fun x mem ↦ ?_
    exact congrArg Prod.fst (sheet_old S z i w a d u x (valid x mem).2).symm

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
