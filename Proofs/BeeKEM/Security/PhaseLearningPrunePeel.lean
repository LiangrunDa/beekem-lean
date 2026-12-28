module

public import Proofs.BeeKEM.Security.PhaseLearningColorPolarBudget
public import Proofs.BeeKEM.Security.PhaseLearningPruneExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

variable {m q W n B r k t : Nat}

abbrev Active (n : Nat) := Fin n → Bool
abbrev Selector (n : Nat) := Active n → Active n
abbrev Action (m : Nat) := ∀ n : Nat, (Fin n → Trace m) → Selector n

def bit (b : Bool) : Nat := if b then 1 else 0

def size (a : Active n) := ∑ i, bit (a i)

def chosen (a : Active n) (D : Selector n) : Active n := fun i ↦ a i && D a i

def leave (a : Active n) (D : Selector n) : Active n := fun i ↦ a i && !(D a i)

theorem partition (a : Active n) (D : Selector n) :
    size (chosen a D) + size (leave a D) = size a := by
  rw [size,size,size,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    unfold chosen leave
    cases a i <;> cases D a i <;> rfl

theorem size_le (a : Active n) : size a ≤ n := by
  have le (i : Fin n) : bit (a i) ≤ 1 := by unfold bit; split <;> decide
  simpa [size] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ le i)

def start (Y : Fin n → Trace m) : Active n := fun i ↦ !(Y i).log.isEmpty

def fresh (a : Active n) (v : Fin n → Nat) : Active n :=
  fun i ↦ a i && decide (v i = 0)

def update (a : Active n) (D : Selector n) (d : Nat) (v : Fin n → Nat) : Fin n → Nat :=
  fun i ↦ if chosen (fresh a v) D i then d+1 else v i

def rows (a : Active n) (D : Selector n) : Nat → Fin n → Nat
  | 0 => fun _ ↦ 0
  | d+1 => update a D d (rows a D d)

def pending (a : Active n) (D : Selector n) (d : Nat) : Active n :=
  fresh a (rows a D d)

variable (a : Active n) (D : Selector n)

theorem rows_le (d : Nat) (i : Fin n) : rows a D d i ≤ d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [rows,update]
    split <;> omega

theorem pending_succ (d : Nat) :
    pending a D (d+1) = leave (pending a D d) D := by
  funext i
  simp only [pending,rows,update,leave,chosen,fresh]
  by_cases t : a i = true <;> by_cases h : rows a D d i = 0 <;> simp [t,h]

theorem pending_sub (d : Nat) {i : Fin n} (yes : pending a D d i = true) : a i = true :=
  (Bool.and_eq_true ..).mp yes |>.1

theorem first (d : Nat) {i j : Fin n} (hit : 0 < rows a D d i)
    (same : rows a D d i = rows a D d j) :
    ∃ s, chosen (pending a D s) D i = true ∧ chosen (pending a D s) D j = true := by
  induction d with
  | zero => exact (Nat.lt_irrefl _ hit).elim
  | succ d ih =>
    have left := rows_le a D d i
    have right := rows_le a D d j
    simp only [rows, update] at same hit
    split at same <;> split at same
    · exact ⟨d,by assumption,by assumption⟩
    · omega
    · omega
    rename_i ni nj
    rw [ite_eq_right ni] at hit
    exact ih hit same

def Gain (B : Nat) : Prop :=
  ∀ v : Active n, (∀ i, v i = true → a i = true) → size v ≤ B * size (chosen v D)

variable {a D}

theorem Gain.shrink (gain : Gain a D B) (d : Nat) :
    size (pending a D d) + B * size (pending a D (d+1)) ≤ B * size (pending a D d) := by
  rw [pending_succ]
  have le := gain (pending a D d) fun _ h ↦ pending_sub a D d h
  exact (Nat.add_le_add_right le _).trans_eq
    ((Nat.mul_add B _ _).symm.trans (congrArg (B * ·) (partition (pending a D d) D)))

theorem Gain.remaining (gain : Gain a D B) (pos : 0 < B) (r : Nat) :
    2^r * size (pending a D (B*r)) ≤ n := by
  induction r with
  | zero => simpa using size_le (pending a D (B*0))
  | succ r ih =>
    rw [pow_succ,Nat.mul_assoc,Nat.mul_succ]
    exact (Nat.mul_le_mul_left _ (Polar.Board.shrink pos gain.shrink _)).trans ih

theorem Gain.done (gain : Gain a D B) (pos : 0 < B) (enough : n < 2^r)
    {i : Fin n} (on : a i = true) : 0 < rows a D (B*r) i := by
  by_contra! no
  have yes : 1 ≤ size (pending a D (B*r)) := by
    have le := Finset.single_le_sum (f := fun j ↦ bit (pending a D (B*r) j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simpa only [size,pending,fresh,on,Nat.eq_zero_of_le_zero no,decide_true,
      Bool.true_and,bit,↓reduceIte] using le
  exact (Nat.not_lt_of_le ((Nat.le_mul_of_pos_right _ yes).trans (gain.remaining pos r))) enough

def label (a : Active n) (D : Selector n) (p : 0 < B) (i : Fin n) : Fin B :=
  ⟨(rows a D B i - 1) % B,Nat.mod_lt _ p⟩

theorem label_val (p : 0 < B) (i : Fin n) :
    (label a D p i).val = rows a D B i - 1 := by
  have le := rows_le a D B i
  exact Nat.mod_eq_of_lt (by omega)

theorem Gain.together (gain : Gain a D B) (pos : 0 < B) (enough : n < 2^r)
    (p : 0 < B*r) {i j : Fin n} (left : a i = true) (right : a j = true)
    (same : label a D p i = label a D p j) :
    ∃ s, chosen (pending a D s) D i = true ∧ chosen (pending a D s) D j = true := by
  have l := gain.done pos enough left
  have u := gain.done pos enough right
  have eq := congrArg Fin.val same
  rw [label_val,label_val] at eq
  exact first a D _ l (by omega)

variable {F : Feature m q W} {A : Action m} {pool : Set (Trace m)} {Y : Fin n → Trace m}

def On (pool : Set (Trace m)) (Y : Fin n → Trace m) (v : Active n) : Prop :=
  ∀ i, v i = true → Y i ∈ pool

structure Good (F : Feature m q W) (k B : Nat) (pool : Set (Trace m)) (A : Action m) : Prop where
  gain : ∀ n Y v, On pool Y v → size v ≤ B * size (chosen v (A n Y))
  free : ∀ n Y v, On pool Y v → ∀ i j, chosen v (A n Y) i = true →
    chosen v (A n Y) j = true → edge F k (Y i) (Y j) = false

theorem Good.mono (ok : Good F k B pool A) {s : Set (Trace m)} (sub : s ⊆ pool) :
    Good F k B s A :=
  ⟨fun n Y v on ↦ ok.gain n Y v (fun i yes ↦ sub (on i yes)),
    fun n Y v on ↦ ok.free n Y v (fun i yes ↦ sub (on i yes))⟩

theorem start_on (inside : ∀ i, Y i ∈ Greedy.allowed pool) : On pool Y (start Y) := by
  intro i yes
  rcases inside i with mem | nil
  · exact mem
  simp [start,nil] at yes

theorem Good.progress (ok : Good F k B pool A) (inside : ∀ i, Y i ∈ Greedy.allowed pool) :
    Gain (start Y) (A n Y) B :=
  fun v sub ↦ ok.gain n Y v (fun i yes ↦ start_on inside i (sub i yes))

theorem starts {i j : Fin n} (e : edge F k (Y i) (Y j) = true) : start Y i = true := by
  by_cases nil : (Y i).log = []
  · simp [edge,clash,Polar.no_low nil,Polar.all_high nil] at e
  simp [start,nil]

def plan (F : Feature m q W) (A : Action m) (p : 0 < B) : Plan m q B W where
  pos := p
  field := F
  label _ n Y := label (start Y) (A n Y) p

theorem Good.proper (ok : Good F k B pool A) (inside : ∀ i, Y i ∈ Greedy.allowed pool)
    (pos : 0 < B) (enough : n < 2^r) (p : 0 < B*r) :
    (F.data Y ((plan F A p).label k n Y) (Common.all m)).WalletPairs k := by
  apply wallet_iff.mpr
  intro i j e same
  have other : edge F k (Y j) (Y i) = true := (Prune.symm ..).trans e
  obtain ⟨s,left,right⟩ := (ok.progress inside).together pos enough p (starts e) (starts other) same
  have mem : On pool Y (pending (start Y) (A n Y) s) :=
    fun i yes ↦ start_on inside i (pending_sub _ _ s yes)
  exact Bool.noConfusion (e.symm.trans (ok.free n Y _ mem i j left right))

theorem Good.ready (ok : Good F k B pool A) (pos : 0 < B)
    (enough : t*2 < 2^r) (p : 0 < B*r) :
    Ready (plan F A p) k t {v | Joint.Eligible k pool v} :=
  fun Y hit ↦ ok.proper (Y := Joint.combine k Y) (fun _ ↦ Greedy.screened (hit _ _))
    pos enough p

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel
