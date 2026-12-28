module

public import Proofs.BeeKEM.Security.CostBase
public import Proofs.BeeKEM.Security.PathBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Path

open _root_.Proofs.BeeKEM.Security.Batch Batch.Path IdealSecret

variable {α : Type} {P : Suite} {W : Type} {h n r R p : Nat} {width : Fin h → Nat}

def charges : List (Tick α) → Nat
  | [] => 1
  | x :: rest => x.steps + charges rest + 3

theorem charges_le {xs : List (Tick α)} (len : xs.length ≤ r)
    (each : ∀ x ∈ xs, x.steps ≤ p) :
    charges xs ≤ r * (p + 3) + 1 := by
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_right (p + 3) len) 1)
  clear len
  induction xs with
  | nil => simp [charges]
  | cons x xs ih =>
    have head := each _ List.mem_cons_self
    have tail := ih (fun y hy ↦ each _ (List.mem_cons_of_mem _ hy))
    rw [charges, List.length_cons, Nat.succ_mul]
    omega

def gather (f : Fin h → Tick α) : Tick (List α) :=
  let xs := List.ofFn f
  ⟨xs.map Tick.value, charges xs⟩

theorem gather_value (f : Fin h → Tick α) :
    (gather f).value = List.ofFn (fun i ↦ (f i).value) := by
  simp [gather, List.map_ofFn, Function.comp_def]

theorem gather_steps {f : Fin h → Tick α} (each : ∀ i, (f i).steps ≤ p) :
    (gather f).steps ≤ h * (p + 3) + 1 := by
  apply charges_le (List.length_ofFn (f := f)).le
  intro y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  exact each i

def table (f : Fin h → Tick α) : Tick (Fin h → α) :=
  let a := Array.ofFn f
  ⟨fun i ↦ (a[i.val]'(by simp [a])).value, charges a.toList + 1⟩

theorem table_value (f : Fin h → Tick α) :
    (table f).value = fun i ↦ (f i).value := by
  funext i
  simp [table]

theorem table_steps {f : Fin h → Tick α} (each : ∀ i, (f i).steps ≤ p) :
    (table f).steps ≤ h * (p + 3) + 2 := by
  simp only [table, Array.toList_ofFn]
  exact Nat.succ_le_succ (gather_steps each)

def assemble (p : Public P r) (pk : P.PK) (f : Fin r → Tick P.CT) : Tick (Version P) :=
  let xs := gather fun i ↦ (f i).map (fun ct ↦ (p.peer i, ct))
  ⟨⟨pk, p.focus, xs.value⟩, xs.steps + 2⟩

theorem assemble_value (p : Public P r) (pk : P.PK) (f : Fin r → Tick P.CT) :
    (assemble p pk f).value = p.pack pk (fun i ↦ (f i).value) := by
  simp only [assemble, gather_value, Tick.map, Batch.Public.pack]

theorem assemble_steps {p : Public P r} {pk : P.PK} {f : Fin r → Tick P.CT} {u : Nat}
    (each : ∀ i, (f i).steps ≤ u) :
    (assemble p pk f).steps ≤ r * (u + 4) + 3 := by
  exact Nat.add_le_add_right (gather_steps (p := u + 1)
    (fun i ↦ Nat.succ_le_succ (each i))) 2

def build (a : Block P r) (pk : P.PK) (msg : P.SK) (real : Bool) : Tick (Version P) :=
  let p := Batch.view (P := P) (r := r) ((), a)
  assemble p pk fun i ↦
    if real then ⟨P.enc (P.share (p.peer i) a.1.1.2) msg (a.2.2 i), 6⟩
    else ⟨P.enc (a.2.1 i) msg (a.2.2 i), 5⟩

theorem build_value (a : Block P r) (pk : P.PK) (msg : P.SK) (real : Bool) :
    (build a pk msg real).value = frame a pk msg real := by
  rw [build]
  dsimp only
  rw [assemble_value]
  cases real <;> rfl

theorem build_steps (a : Block P r) (pk : P.PK) (msg : P.SK) (real : Bool)
    (le : r ≤ R) : (build a pk msg real).steps ≤ R * 10 + 3 := by
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_right 10 le) 3)
  apply assemble_steps (u := 6)
  intro _
  split
  · exact le_rfl
  · exact (by decide : 5 ≤ 6)

abbrev Others (P : Suite) {h : Nat} (width : Fin h → Nat) (i : Fin h) :=
  ∀ j, j ≠ i → Block P (width j)

def without (x : Blocks P width) (i : Fin h) : Others P width i := fun j _ ↦ x j

def above (root : Pair P) (fill : P.SK) (i : Fin h) (other : Others P width i)
    (focus : P.PK) (j : Fin h) : Pair P :=
  if hj : j.val + 1 < h then
    let l : Fin h := ⟨j.val + 1, hj⟩
    if ne : l ≠ i then (other l ne).1.1 else (focus, fill)
  else root

theorem above_self (root : Pair P) (fill : P.SK) (i : Fin h) (x : Blocks P width)
    (focus : P.PK) :
    above root fill i (without x i) focus i = parent root x i := by
  unfold above parent
  split
  · rename_i hi
    have ne : (⟨i.val + 1, hi⟩ : Fin h) ≠ i := by intro eq; exact Nat.succ_ne_self _ (congrArg Fin.val eq)
    simp [ne, without]
  · rfl

theorem above_disclose (root : Pair P) (fill : P.SK) (i : Fin h) (x : Blocks P width)
    (focus : P.PK) (j : Fin h) :
    let a := above root fill i (without x i) focus j
    let b := parent root (Function.update x i (disclose (P := P) (x i) focus)) j
    a.1 = b.1 ∧ (i ≤ j → a.2 = b.2) := by
  simp only [above, parent]
  split
  · rename_i hj
    by_cases eq : (⟨j.val + 1, hj⟩ : Fin h) = i
    · subst i
      simp only [ne_eq, not_true_eq_false, dite_false, Function.update_self, disclose, true_and]
      intro h
      exact False.elim ((Nat.not_succ_le_self _) h)
    · simp [eq, Function.update_of_ne, without]
  · exact ⟨rfl, fun _ ↦ rfl⟩

def entry (root : Pair P) (fill : P.SK) (i : Fin h) (other : Others P width i)
    (focus : P.PK) (v : Version P) (j : Fin h) : Tick (Version P) :=
  if ne : j ≠ i then
    let a := above root fill i other focus j
    let block := other j ne
    let version := if j.val < i.val then build block a.1 fill false else build block a.1 a.2 true
    ⟨version.value, version.steps + 8⟩
  else ⟨v, 1⟩

theorem entry_steps (root : Pair P) (fill : P.SK) (i : Fin h) (other : Others P width i)
    (focus : P.PK) (v : Version P) (j : Fin h) (limit : width j ≤ R) :
    (entry root fill i other focus v j).steps ≤ R * 10 + 11 := by
  simp only [entry]
  split
  · split <;> exact Nat.add_le_add_right (build_steps _ _ _ _ limit) 8
  · exact (show 1 ≤ _ from by omega)

def rebuild (root : Pair P) (fill : P.SK) (i : Fin h) (other : Others P width i)
    (focus : P.PK) (v : Version P) : Tick (Fin h → Version P) :=
  table (entry root fill i other focus v)

theorem rebuild_value (D : Delivery P W n h) (i : Fin h)
    (x : Batch.Path.Sample P W n width) (p : Public P (width i)) (v : Version P) :
    (rebuild x.1.1.1.2 D.fill i (without x.2 i) p.focus v).value =
      D.rebuild width i x p v := by
  rw [rebuild, table_value, Delivery.rebuild]
  funext j
  by_cases ne : j ≠ i
  · have facts := above_disclose x.1.1.1.2 D.fill i x.2 p.focus j
    simp only [entry, dite_eq_left ne, Function.update_of_ne ne, frames]
    split
    · rw [build_value, facts.1]; rfl
    · rename_i lt
      rw [build_value, facts.1, facts.2 (Nat.le_of_not_gt lt)]
      rfl
  · have eq := not_ne_iff.mp ne
    subst j
    simp [entry]

def arrayBound (h R : Nat) := h * (R * 10 + 14) + 2

theorem rebuild_steps (root : Pair P) (fill : P.SK) (i : Fin h) (other : Others P width i)
    (focus : P.PK) (v : Version P) (limit : ∀ j, width j ≤ R) :
    (rebuild root fill i other focus v).steps ≤ arrayBound h R :=
  table_steps (p := R * 10 + 11) (fun j ↦ entry_steps _ _ _ _ _ _ j (limit j))

def finalFrames (root : P.PK) (fill : P.SK) (x : Blocks P width) : Tick (Fin h → Version P) :=
  table fun j ↦
    let p := parent (root, fill) x j
    let v := build (x j) p.1 fill false
    ⟨v.value, v.steps + 6⟩

theorem finalFrames_value (root : P.PK) (fill : P.SK) (x : Blocks P width) :
    (finalFrames root fill x).value = frames fill (root, fill) x h := by
  rw [finalFrames, table_value]
  funext j
  simp only [frames, ite_eq_left j.isLt, build_value]

theorem finalFrames_steps (root : P.PK) (fill : P.SK) (x : Blocks P width)
    (limit : ∀ j, width j ≤ R) : (finalFrames root fill x).steps ≤ arrayBound h R := by
  apply table_steps (p := R * 10 + 11)
  intro j
  exact (Nat.add_le_add_right (build_steps _ _ _ _ (limit j)) 6).trans (by omega)

theorem array_poly {h R : Nat → Nat} (hh : PolyBound h) (hr : PolyBound R) :
    PolyBound (fun z ↦ arrayBound (h z) (R z)) :=
  (hh.mul ((hr.mul (PolyBound.const 10)).add (PolyBound.const 14))).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Cost.Path
