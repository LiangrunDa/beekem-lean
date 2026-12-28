module

public import Proofs.BeeKEM.Security.GeneralSelectSources
public import Proofs.BeeKEM.Security.SelectGrid

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

structure Profile (m q : Nat) where
  initial : User m → Bool
  keep : Slot q → Nat

variable (M : Profile m q)

def Profile.leaves : Mask m q := ⟨M.initial,fun j ↦ decide (0 < M.keep j)⟩

def Profile.mark : Address m q h → Bool
  | .inl u => M.initial u
  | .inr (.inl _) => true
  | .inr (.inr (i,l)) => decide (l.val < M.keep i)

def Profile.allow (j : Slot q) (l : Nat) (a : Address m q h) :=
  decide (M.keep j ≤ l+1) || M.mark a

def Profile.Sources (x : Draw P m q h) (v : BeeKEM.Sample (User m) P) : Prop :=
  ∀ op ∈ v.seen, ∀ a τ, v.ops op = .update a τ →
    let t := v.net.materialize (v.net.dag.past op)
    ∀ j < t.depth, j+1 < M.keep (Repeated.slot q op) → ∀ p ∈ layerPeers t a τ j,
      ∃ dst : Address m q h, old (Repeated.slot q op) dst ∧ M.mark dst = true ∧ table x dst = p

theorem leaves_cover {a : Address m q h} (hit : M.mark a = true) : M.leaves.mark a = true := by
  rcases a with u | _ | ⟨i,l⟩
  · exact hit
  · rfl
  · exact decide_eq_true (Nat.zero_lt_of_lt (of_decide_eq_true hit : l.val < M.keep i))

def check (tab : Table P m q h) (op l : Nat) (p : P.PK) : Bool :=
  (search (Repeated.slot q op) (M.allow (Repeated.slot q op) l) tab p).isSome

theorem check_iff (tab : Table P m q h) (op l : Nat) (p : P.PK) :
    check M tab op l p = true ↔
      ∃ a, old (Repeated.slot q op) a ∧ M.allow (Repeated.slot q op) l a = true ∧ tab a = p := by
  rw [check,Option.isSome_iff_ne_none,ne_eq,search_none,not_not]

def route (hh : 0 < h) (i : Slot q) (tab : Table P m q h) (l : Fin h) (p : P.PK) :=
  if l.val+1 < M.keep i ∧ search i M.mark tab p = none then
    code m q h (spare i ⟨0,hh⟩)
  else address i M.mark tab p

theorem routed (hh : 0 < h) (i : Slot q) (tab : Table P m q h) (l : Fin h) (p : P.PK) :
    let a := (code m q h).symm (route M hh i tab l p)
    old i a ∧ (l.val+1 < M.keep i → M.mark a = true) := by
  unfold route
  split
  · simp [spare,Profile.mark,old]
  rename_i other
  refine ⟨address_old ..,fun lt ↦ ?_⟩
  apply (address_good i M.mark tab ?_).1
  exact Classical.byContradiction fun miss ↦ other ⟨lt,(search_none i M.mark tab).mpr miss⟩

def given (fill : P.SK) (i : Slot q) (x : Sample P n m q h) (cut : Nat) : Fin h → Version P :=
  let side := x.1.1.2.1.1
  emit fill (root side i) x.2
    (fun l ↦ if l.val < M.keep i then x.1.2 l else cells (table side) side i l) cut

variable (g : MapKey P n) (M : Profile m q)

def matrix (x : Draw P m q h) (a : Plain.Grid n q h)
    (start : Nat) : Plain.Grid n q h :=
  fun s l ↦ if s.val < start ∧ l.val < M.keep s then a s l else raw g x s l

def blend (side : Draw P m q h) (a : Plain.Grid n q h)
    (i : Slot q) (tag : P.PK) (d : Fin h → Bits n) : Plain.Grid n q h :=
  Function.update (matrix g M side a i.val) i fun l ↦
    if l.val < M.keep i then d l else g tag (side.1 (focus i l)).2

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
