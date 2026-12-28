import Scratch.BeeKEMPPT.OneUpdate
import Proofs.BeeKEM.Security.LivePublicProjection
import Proofs.BeeKEM.Security.GeneralHeaderBatch

namespace Proofs.BeeKEM.Security.OneUpdate

variable {U : Type} [DecidableEq U] {P : Suite} {t : Tree U P}

theorem sibling_deficit (bare : Bare t) (shape : t.Perfect) (x : U)
    {j : Nat} (small : j < t.depth) :
    2^j + occupied t ≤ 2^t.depth + (siblingAt t x j).resolve.length := by
  induction t with
  | node l r w il ir =>
    obtain ⟨_,bl,br⟩ := bare
    obtain ⟨pl,pr,dep⟩ := shape
    have cl := (capacity pl).1
    have cr := (capacity pr).1
    rw [← dep] at cr
    rw [Tree.depth] at small
    rw [Tree.depth, occupied, Nat.pow_succ, siblingAt]
    by_cases atTop : j = l.depth
    · subst j
      split <;> simp only [ite_true, resolved bl, resolved br] <;> omega
    · have hl := il bl pl (by omega)
      have hr := ir br pr (by omega)
      rw [← dep] at hr
      split <;> omega
  | _ => exact (Nat.not_lt_zero _ small).elim

theorem founder_capacity {n s D N : Nat} (hist : Chain t n) (size : n + 1 = 2^(s+D))
    (room : N < 2^s) (x : U) :
    t.depth = s+D ∧ ∀ j < D, N ≤ (siblingAt t x (s+j)).resolve.length := by
  obtain ⟨bare, _, shape, count⟩ := after hist
  have depth : t.depth = s+D := by
    rw [shape.height, count, size, Nat.clog_pow 2 _ (by decide : 1 < 2)]
  refine ⟨depth, fun j hj => ?_⟩
  have le := sibling_deficit bare shape.perfect x (j := s+j) (by omega)
  rw [depth, count, ← size] at le
  have lower := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right s j)
  omega

variable {g : DAG} {qs : List (Query U)} {a : U} {ctr c k : Nat}

omit [DecidableEq U] in

theorem unique_update_iff (ch : Query.challenge a ctr c ∈ qs) (up : IsUpdate qs c)
    (single : ∀ i, 0 < i → IsUpdate qs i → i = c)
    (positive : ∀ x s, Query.compromise x s ∈ qs → ∀ i ∈ s, 0 < i) :
    BeePred g k qs ↔ ∀ x s, Query.compromise x s ∈ qs → c ∉ s := by
  constructor
  · intro safe x s leak mem
    obtain ⟨o, ho, _⟩ := ctou_covers (g := g) mem up
    have seen := ctou_seen ho
    exact (safe.classify ch leak ho).2.2.2 (single o (positive x s leak o seen.1) seen.2).symm
  · intro absence _ _ _ _ x s leak o ho
    obtain ⟨seen, valid⟩ := ctou_seen ho
    exact (absence x s leak ((single o (positive x s leak o seen) valid) ▸ seen)).elim

omit [DecidableEq U] in
theorem empty_views (all : ∀ x s, Query.compromise x s ∈ qs → s = ∅) :
    BeePred g k qs := by
  intro _ _ _ _ x s leak o ho
  obtain rfl := all x s leak
  exact (Finset.notMem_empty o (ctou_seen ho).1).elim

open Live

theorem opening {Ω : Type} {n : Nat} (D : Data U Ω P n) (ω : Ω) (x : U)
    (pos : 0 < k) :
    ((D.publicInputs ω).snapshot none k x).seen = ∅ ∧
      ((D.publicInputs ω).snapshot none k x).held =
        [(D.initial ω x, (D.keys ω).sk (D.initial ω x))] := by
  cases k with
  | zero => omega
  | succ k =>
    simp [Public.Inputs.snapshot, Public.Inputs.retained, Data.publicInputs]

end Proofs.BeeKEM.Security.OneUpdate

namespace Proofs.BeeKEM.Security.OneUpdate
open Live Live.Wide
variable {P : Suite} {m q h k : Nat} {hh : 0 < h}
    {v : BeeKEM.Sample (User m) P} {z : Draw P m q h} {g : DAG}
    {qs : List (Query (User m))} {s : View} {x : User m}

theorem archive_initial (log : Roster.Aligned v g qs) (alloc : Origin.Allocated hh z v)
    (sub : s ⊆ v.seen) (noneSeen : ∀ i ∈ s, Query.update x i ∉ qs) :
    v.net.archive s x (.last k) =
      List.replicate (v.net.archive s x (.last k)).length (table z (Live.Wide.init x)) := by
  apply List.eq_replicate_of_mem
  intro p hp
  obtain ⟨j, hj, val⟩ := List.mem_filterMap.mp hp
  have issued := issued_of_kept hj
  have eq := alloc.leaf x j p (issued_subset _ _ sub issued) val
  cases ent : Archive.entry v.net j with
  | none => rw [ent] at eq; exact eq
  | some i =>
    obtain rfl := Archive.entry_some ent
    obtain ⟨hi, add | rot⟩ := issued_succ_iff.mp issued
    · cases msg : v.net.msg i <;>
        simp [msg, Message.Adds, Archive.entry, Network.isUpdate] at ent add
    exact (noneSeen i hi ((log.rotate_iff (sub hi)).mpr rot)).elim

end Proofs.BeeKEM.Security.OneUpdate

namespace Proofs.BeeKEM.Security.OneUpdate

def founderSlot (s j i : Nat) := 2^(s+j)+i-1

theorem founderSlot_range {s N j D i : Nat} (room : N < 2^s)
    (layer : j < D) (pos : 0 < i) (index : i ≤ N) :
    N < founderSlot s j i ∧ founderSlot s j i ≤ 2^(s+D)-2 ∧
      2^(s+j) ≤ founderSlot s j i ∧ founderSlot s j i + 1 < 2^(s+j+1) := by
  have low := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right s j)
  have high := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show s+j+1 ≤ s+D by omega)
  rw [Nat.pow_succ] at high ⊢
  unfold founderSlot
  omega

theorem founderSlot_unique {s N j k D i r : Nat} (room : N < 2^s)
    (jl : j < D) (kl : k < D) (pi : 0 < i) (ni : i ≤ N) (pr : 0 < r) (nr : r ≤ N)
    (eq : founderSlot s j i = founderSlot s k r) : j = k ∧ i = r := by
  have a := founderSlot_range room jl pi ni
  have b := founderSlot_range room kl pr nr
  rcases lt_trichotomy j k with less | same | more
  · have gap := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show s+j+1 ≤ s+k by omega)
    omega
  · subst k
    unfold founderSlot at eq
    omega
  · have gap := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show s+k+1 ≤ s+j by omega)
    omega

end Proofs.BeeKEM.Security.OneUpdate
