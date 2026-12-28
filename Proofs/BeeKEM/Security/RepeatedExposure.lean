module

public import Proofs.BeeKEM.Security.RepeatedFamily
public import Proofs.BeeKEM.Security.LiveSeriesOpen
public import Proofs.BeeKEM.Security.LiveOpenMatch
public import Proofs.BeeKEM.Security.LiveOpenCalls

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

def lookup (side : Draw P q) (a : Bool) (p : P.PK) : P.SK :=
  Batch.Pool.byKey (key side a) (fun j ↦ ((book side a).1 j).2) ((book side a).1 0).2 p

def exposed (u : Bool) (i : Slot q) (side : Draw P q) (vs : Fin 2 → Version P) :
    Public.Inputs Bool P :=
  { machine u i side vs with compromise := fun a ps ↦ ps.map fun p ↦ (p, lookup side a p) }

def available (x : Draw P q) (u : Bool) (i : Slot q) : Bool → P.PK → Prop :=
  Series.Available (P := P) (fun a ↦ key x a 0) (fun a j ↦ key x a (slot q j).succ)
    (q+1) u (i.val+1)

variable {K : Keys P} {u : Bool} {i : Slot q} {x : Sample P i}
    {e : P.SK ↪ Bits n} {A : Game.Player Bool (Pair.Response P n)} {k : Nat}

theorem lookup_eq {side : Draw P q} (v : Valid K side) (a : Bool) {p : P.PK}
    (mem : p ∈ List.ofFn (key side a)) : lookup side a p = K.sk p := by
  let j := Batch.Pool.first (key side a) p mem
  rw [lookup, Batch.Pool.byKey_mem _ _ mem]
  exact ((v a).1 j).symm.trans (congrArg K.sk (Batch.Pool.first_eq (key side a) _ mem))

theorem available_mem {a : Bool} {p : P.PK}
    (ok : available (overlay K u i x) u i a p) :
    p ∈ List.ofFn (key x.1.2 a) := by
  rcases ok with ⟨rfl, rfl⟩ | ⟨j, lo, hi, cond, rfl⟩
  · refine List.mem_ofFn.mpr ⟨0, ?_⟩
    have ne : (0 : Entry q) ≠ i.succ := by exact (Fin.succ_ne_zero i).symm
    simp only [key, self_book, refreshSelf, Function.update_of_ne ne]
  · refine List.mem_ofFn.mpr ⟨(slot q j).succ, ?_⟩
    have away : ¬ (a = u ∧ slot q j = i) := by
      rintro ⟨eq, ind⟩
      rw [ite_eq_left eq] at cond
      have v : j - 1 = i.val := (slot_val hi).symm.trans (congrArg Fin.val ind)
      omega
    have late : ¬ (a ≠ u ∧ slot q j < i) := by
      rintro ⟨ne, lt⟩
      rw [ite_eq_right ne] at cond
      have l : (slot q j).val < i.val := lt
      rw [slot_val hi] at l
      omega
    exact (congrArg Prod.fst (other_leaf K u x away late)).symm

theorem agrees (v : Valid K x.1.2) (e : P.SK ↪ Bits n) :
    ((generate q K e).publicInputs (overlay K u i x)).Agrees
      (exposed u i x.1.2 (shown i x)) (available (overlay K u i x) u i) := by
  intro a ps ok
  apply List.map_congr_left
  intro p mem
  exact congrArg (Prod.mk p) (lookup_eq v a (available_mem (ok p mem))).symm

def Permits (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
    (A : Game.Player Bool (Pair.Response P n)) (u : Bool) (i : Slot q) (x : Draw P q) : Prop :=
  ((generate q K e).publicInputs x).OpenMulti k A (Root x) (available x u i)

def openReplay (e : P.SK ↪ Bits n) (u : Bool) (i : Slot q) (fill : P.SK)
    (A : Game.Player Bool (Pair.Response P n)) (k : Nat) :
    Replay P (Side (Draw P q) n (i.val+1)) (Transcript Bool) n 2 where
  encode := e
  fill := fill
  recover z _ _ vs :=
    let s : Render Bool P n (i.val+1) :=
      ⟨i.val, z.2, exposed u i z.1 vs, other e i z.1⟩
    s.forAuthor u k A (e fill)
  check := verdict k

theorem open_select (fill : P.SK) (v : Valid K (overlay K u i x))
    (original : Valid K x.1.2) (ok : Permits K e k A u i (overlay K u i x))
    (t : Position.Prefix (Bits n) (i.val+1)) :
    (generate q K e).authorSelect A k u (e fill) (i.val, overlay K u i x, t) =
      (openReplay e u i fill A k).selected (attach x t) := by
  let s : Render Bool P n (i.val+1) := ⟨i.val, t, exposed u i x.1.2 (shown i x), other e i x.1.2⟩
  exact Render.open_select (s := s) (D := generate q K e) (A := A) (k := k) (u := u)
    (x := (i.val, overlay K u i x, t)) (pad := e fill) (key := e x.1.1.2.2)
    (roots := Root (overlay K u i x)) (give := available (overlay K u i x) u i)
    ok rfl rfl (machine_initial K e u x) (machine_patch v e) (agrees original e)
    (other_eq v e) (selected_key v e)

end Proofs.BeeKEM.Security.Live.Repeated
