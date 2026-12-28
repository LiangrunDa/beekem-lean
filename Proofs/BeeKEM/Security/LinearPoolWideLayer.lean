module

public import Proofs.BeeKEM.Security.LinearPoolEfficient
public import Proofs.BeeKEM.Security.WideLine
public import Proofs.BeeKEM.Security.CostRepeatScan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Meter

open Cost (Tick scanBound scan_poly collect collect_steps collect_value)

variable {P : Suite} {m q h : Nat}

theorem sibling_empty {t : Tree (User m) P} (ok : t.Perfect) (u : User m)
    {l : Nat} (past : t.depth ≤ l) : siblingAt t u l = .empty := by
  induction t with
  | node x y _ ix iy =>
    have lt : x.depth < l := past
    have eq := ok.2.2
    simp only [siblingAt, ite_eq_right (ne_of_gt lt)]
    split
    · exact iy ok.2.1 (by omega)
    · exact ix ok.1 lt.le
  | _ => rfl

theorem targets_length {t : Tree (User m) P} (ok : Fits t (q+1))
    (tab : Table P m q h) (s : Slot q) (u : User m) (l : Fin h) :
    (targets tab s u t l).length ≤ q+2 := by
  unfold targets
  by_cases lt : l.val < t.depth
  · obtain ⟨hs, he⟩ := siblingAt_shape ok.perfect u lt
    apply (Tree.target_count hs _).trans
    rw [he]
    have high : t.depth ≤ Nat.clog 2 (q+3) := by
      rw [ok.height]
      exact Nat.clog_mono_right 2 (Nat.succ_le_succ ok.used)
    exact Nat.le_of_lt_succ ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_pred_of_lt (lt.trans_le high))).trans_lt
        (Nat.pow_pred_clog_lt_self 2 (show 1 < q+3 by omega)))
  · rw [sibling_empty ok.perfect _ (not_lt.mp lt)]
    simp [Tree.resolve, Version.targets]

theorem fits {g : Public.Group (User m) P} (room : g.seen.card ≤ q+1) (u : User m) :
    Fits (g.tree u) (q+1) :=
  (materialize_fits g.net (g.inbox u)).mono
    ((Finset.card_filter_le _ _).trans ((Finset.card_le_card (g.sub u)).trans room))

variable (tab : Table P m q h) (s : Slot q) (u : User m) (t : Tree (User m) P)

def find (p : P.PK) : Tick (Index m q h) :=
  let idx := Cost.Repeat.locateKey (prior s tab) p
  ⟨trim s (idx.value.getD (code m q h (init 0))), idx.steps + 7⟩

theorem find_value (p : P.PK) : (find tab s p).value = recipient s tab p := by
  simp only [find, Cost.Repeat.locateKey_value, recipient, lookup]
  split <;> rfl

theorem find_steps (p : P.PK) : (find tab s p).steps ≤ 7 * count m q h + 12 :=
  Nat.add_le_add_right (Cost.Repeat.locateKey_steps _ _) 7

def addresses (xs : List P.PK) : Tick (List (Index m q h)) :=
  collect (fun p ↦ (find tab s p).map some) xs

theorem addresses_value (xs : List P.PK) :
    (addresses tab s xs).value = xs.map (recipient s tab) := by
  simp [addresses, collect_value, Tick.map, find_value]

theorem addresses_steps {xs : List P.PK} (len : xs.length ≤ q+2) :
    (addresses tab s xs).steps ≤ scanBound (q+2) (7 * count m q h + 13) :=
  collect_steps len fun _ _ ↦ Nat.add_le_add_right (find_steps tab s _) 1

def layer (l : Fin h) (v : Version P) : Tick (Version P) :=
  let a := addresses tab s (targets tab s u t l)
  let z := Cost.Pool.restrict a.value v
  ⟨z.value, a.steps + z.steps + 6⟩

theorem layer_value (l : Fin h) (v : Version P) :
    (layer tab s u t l v).value =
      Batch.Pool.extract ((targets tab s u t l).map (recipient s tab)) v := by
  simp only [layer, addresses_value, Cost.Pool.restrict_value]

def layerBound (q N : Nat) :=
  scanBound (q+2) (7*N+13) + (scanBound (q+2) (2*N) + 2) + 6

theorem layer_steps (ok : Fits t (q+1)) (l : Fin h) (v : Version P) :
    (layer tab s u t l v).steps ≤ layerBound q (count m q h) := by
  have len := targets_length ok tab s u l
  apply Nat.add_le_add_right _ 6
  exact Nat.add_le_add (addresses_steps tab s len) (Cost.Pool.restrict_steps
    ((Cost.collect_length _ _).trans len) _)

def build (hh : 0 < h) (vs : Fin h → Version P) : Tick (Patch P) :=
  let a := Cost.Path.gather (fun l ↦ layer tab s u t l (vs l))
  ⟨⟨tab (focus s ⟨0, hh⟩), a.value.reverse⟩, a.steps + h + 4⟩

theorem build_value (hh : 0 < h) (vs : Fin h → Version P) :
    (build tab s u t hh vs).value = packet hh tab s vs u t := by
  simp only [build, Cost.Path.gather_value, layer_value, packet]

def buildBound (q h N : Nat) := h * (layerBound q N + 3) + 1 + h + 4

theorem build_steps (ok : Fits t (q+1)) (hh : 0 < h) (vs : Fin h → Version P) :
    (build tab s u t hh vs).steps ≤ buildBound q h (count m q h) :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (Cost.Path.gather_steps (fun l ↦ layer_steps tab s u t ok l (vs l))) h) 4

theorem build_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ buildBound (q z) (h z) (N z)) :=
  let length := pq.add (PolyBound.const 2)
  let addr := scan_poly length (((PolyBound.const 7).mul pn).add (PolyBound.const 13))
  let box := (scan_poly length ((PolyBound.const 2).mul pn)).add (PolyBound.const 2)
  let each := (addr.add box).add (PolyBound.const 6)
  (((ph.mul (each.add (PolyBound.const 3))).add (PolyBound.const 1)).add ph).add
    (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Wide.Meter
