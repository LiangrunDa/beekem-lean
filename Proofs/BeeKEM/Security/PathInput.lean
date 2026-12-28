module

public import Proofs.BeeKEM.Security.RootOutput

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path

open IdealSecret

abbrev Block (P : Suite) (r : Nat) :=
  (Pair P × (Fin r → Pair P)) × (Fin r → P.DK) × (Fin r → P.Coins)

abbrev Blocks (P : Suite) {h : Nat} (width : Fin h → Nat) :=
  ∀ j, Block P (width j)

abbrev Sample (P : Suite) (W : Type) (n : Nat) {h : Nat} (width : Fin h → Nat) :=
  (Root.Seed P n × W) × Blocks P width

abbrev Observer (P : Suite) (W : Type) (n h : Nat) :=
  W → P.PK → P.PK → (Fin h → Version P) → Bits n → Bool

variable {P : Suite} {h n r : Nat} {W : Type} {width : Fin h → Nat}

def parent (root : Pair P) (x : Blocks P width) (j : Fin h) : Pair P :=
  if hj : j.val + 1 < h then (x ⟨j.val + 1, hj⟩).1.1 else root

def frame (a : Block P r) (pk : P.PK) (msg : P.SK) (real : Bool) : Version P :=
  let t : Tape P Unit r := ((), a)
  (view t).pack pk (encrypt (P := P) (derived t real) msg a.2.2)

def frames (fill : P.SK) (root : Pair P) (x : Blocks P width) (cutoff : Nat)
    (j : Fin h) : Version P :=
  let p := parent root x j
  if j.val < cutoff then frame (P := P) (x j) p.1 fill false
  else frame (P := P) (x j) p.1 p.2 true

structure Delivery (P : Suite) (W : Type) (n h : Nat) where
  encode : P.SK ↪ Bits n
  fill : P.SK
  observe : Observer P W n h

namespace Delivery

variable (D : Delivery P W n h)

def inspect (b : Bool) (s : Root.Seed P n × W) (vs : Fin h → Version P) : Bool :=
  D.observe s.2 s.1.1.1 s.1.1.2.1 vs (Root.candidate D.encode b s.1)

def run (cutoff : Nat) (b : Bool) (x : Sample P W n width) : Bool :=
  D.inspect b x.1 (frames D.fill x.1.1.1.2 x.2 cutoff)

end Delivery

theorem parent_update (root : Pair P) (x : Blocks P width) (i j : Fin h)
    (hij : i ≤ j) (a : Block P (width i)) :
    parent root (Function.update x i a) j = parent root x j := by
  unfold parent
  split
  · rename_i hj
    have ne : (⟨j.val + 1, hj⟩ : Fin h) ≠ i := by
      intro e
      have : j.val + 1 = i.val := congrArg Fin.val e
      omega
    rw [Function.update_of_ne ne]
  · rfl

theorem parent_pk (root root' : Pair P) (x y : Blocks P width)
    (eq : root.1 = root'.1) (agree : ∀ i, (x i).1.1.1 = (y i).1.1.1) (j : Fin h) :
    (parent root x j).1 = (parent root' y j).1 := by
  unfold parent
  split
  · exact agree _
  · exact eq

theorem frames_final (fill : P.SK) (root : Pair P) (x : Blocks P width) :
    frames fill root x h = frames fill (root.1, fill) x h := by
  funext j
  simp only [frames, ite_eq_left j.isLt]
  rw [parent_pk root (root.1, fill) x x rfl (fun _ ↦ rfl) j]

def disclose (a : Block P r) (pk : P.PK) : Block P r :=
  (((pk, a.1.1.2), a.1.2), a.2)

theorem frames_other (fill : P.SK) (root : Pair P) (x : Blocks P width)
    (i j : Fin h) (ne : j ≠ i) (a : Block P (width i)) (k : Nat)
    (lo : i.val ≤ k) (hi : k ≤ i.val + 1) :
    frames fill root (Function.update x i (disclose (P := P) (x i) a.1.1.1)) i.val j =
      frames fill root (Function.update x i a) k j := by
  have eq : ∀ l, ((Function.update x i (disclose (P := P) (x i) a.1.1.1)) l).1.1.1 =
       ((Function.update x i a) l).1.1.1 := by
    intro l
    by_cases e : l = i
    · subst l
      simp [disclose]
    · rw [Function.update_of_ne e, Function.update_of_ne e]
  by_cases lt : j.val < i.val
  · simp only [frames, ite_eq_left lt, ite_eq_left (lt.trans_le lo), Function.update_of_ne ne]
    rw [parent_pk root root _ _ rfl eq j]
  · have gt : i < j := by omega
    have nk : ¬j.val < k := by omega
    simp only [frames, ite_eq_right lt, ite_eq_right nk, Function.update_of_ne ne, parent_update _ _ _ _ gt.le]

end Proofs.BeeKEM.Security.Batch.Path
