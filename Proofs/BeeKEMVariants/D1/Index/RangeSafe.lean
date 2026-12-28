module

public import Proofs.BeeKEMVariants.D1.Index.RangeCost

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Range.Program

abbrev bound (m : Nat) := 2 * (m + 1)

abbrev Value (M : Nat) : (α : Kind) → α.ty → Prop
  | .word, v => v ≤ M
  | .flag, _ => True

def Op.guard (m : Nat) {α : Kind} : Op α → Nat → Nat → Prop
  | .add, a, b => a + b ≤ bound m
  | .bor, a, b => a ||| b ≤ bound m
  | .bit, _, b => 2^b ≤ bound m
  | _, _, _ => True

theorem Op.within {α : Kind} (o : Op α) {m a b M : Nat} (cap : bound m ≤ M)
    (ha : a ≤ M) (ok : o.guard m a b) : Value M α (o.run a b) := by
  cases o
  · exact ok.trans cap
  · exact (Nat.sub_le a b).trans ha
  · exact (Nat.min_le_left _ _).trans ha
  · exact Nat.and_le_left.trans ha
  · exact ok.trans cap
  all_goals trivial

structure Memory (s : Index) (m : Nat) : Prop where
  count : s.n ≤ m
  head : s.b ≤ m
  off : s.r ≤ m
  words : ∀ f i, Lane.view s f i ≤ bound m

namespace Expr

def Safe (s : Index) (x m : Nat) {α : Kind} : Expr α → Prop
  | .zero | .one | .countReg | .headReg | .offReg | .arg | .yes | .no => True
  | .half a => Safe s x m a
  | .pow a => Safe s x m a ∧ 2 ^ eval s x a ≤ bound m
  | .peek _ a => Safe s x m a ∧ eval s x a < m
  | .op o a b => Safe s x m a ∧ Safe s x m b ∧ o.guard m (eval s x a) (eval s x b)
  | .branch c a b => Safe s x m c ∧
      (eval s x c = true → Safe s x m a) ∧ (eval s x c ≠ true → Safe s x m b)

variable {s : Index} {x m M : Nat} {α : Kind}

theorem Safe.within (mem : Memory s m) (cap : bound m ≤ M) (input : x ≤ M) {e : Expr α}
    (safe : Safe s x m e) : Value M α (eval s x e) := by
  induction e with
  | zero => exact Nat.zero_le _
  | one => exact show 1 ≤ M by unfold bound at cap; omega
  | countReg => exact mem.count.trans (by unfold bound at cap; omega)
  | headReg => exact mem.head.trans (by unfold bound at cap; omega)
  | offReg => exact mem.off.trans (by unfold bound at cap; omega)
  | arg => exact input
  | yes | no => trivial
  | half a ih => exact (Nat.div_le_self _ _).trans (ih safe)
  | pow a ih => exact safe.2.trans cap
  | peek f a ih => exact (mem.words _ _).trans cap
  | op o a b ih _ => exact o.within cap (ih safe.1) safe.2.2
  | branch c a b _ ha hb =>
    rw [eval]
    split
    · exact ha (safe.2.1 (by assumption))
    · exact hb (safe.2.2 (by assumption))

theorem Safe.both {a b : Expr .flag} (ha : Safe s x m a) (hb : Safe s x m b) :
    Safe s x m (Expr.both a b) :=
  ⟨ha, fun _ ↦ hb, fun _ ↦ trivial⟩

end Expr

open Expr Index

def Write.Safe (s : Index) (x m : Nat) (w : Write) : Prop :=
  w.enable.Safe s x m ∧ (eval s x w.enable = true →
    w.addr.Safe s x m ∧ eval s x w.addr < m ∧ w.value.Safe s x m)

structure Batch.Safe (s : Index) (x m : Nat) (a : Batch) : Prop where
  n : a.n.Safe s x m
  b : a.b.Safe s x m
  r : a.r.Safe s x m
  logs : a.logs.Safe s x m
  owner : a.owner.Safe s x m
  starts : a.starts.Safe s x m
  masks : a.masks.Safe s x m
  mins : a.mins.Safe s x m
  prev : a.prev.Safe s x m
  last : a.last.Safe s x m

def BankFits (m : Nat) (a : Bank) : Prop :=
  (∀ i, m ≤ i → a i = 0) ∧ ∀ i, a i ≤ bound m

def Stored (s : Index) : Prop := ∀ f, BankFits s.n (Lane.view s f)

variable {s : Index} {x m : Nat}

theorem Stored.memory (h : Stored s) (built : Built s) (cap : s.n ≤ m) : Memory s m := by
  obtain ⟨p, valid⟩ := built.valid
  have count := valid.count
  refine ⟨cap, valid.cap.trans cap, by omega, fun f i ↦ ((h f).2 i).trans ?_⟩
  unfold bound
  omega

theorem BankFits.grow {a : Bank} (h : BankFits m a) : BankFits (m + 1) a := by
  refine ⟨fun i hi ↦ h.1 _ (by omega), fun i ↦ (h.2 i).trans ?_⟩
  unfold bound
  omega

theorem Write.Safe.stored {w : Write} {a : Bank} (safe : w.Safe s x m)
    (mem : Memory s m) (input : x ≤ bound m) (old : BankFits m a) :
    BankFits m (w.run s x a) := by
  unfold run
  split
  · rename_i en
    obtain ⟨_, addr, data⟩ := safe.2 en
    constructor
    · intro i hi
      rw [put_other (Nat.ne_of_lt (Nat.lt_of_lt_of_le addr hi)).symm, old.1 i hi]
    · intro i
      by_cases eq : i = eval s x w.addr
      · rw [eq, put_here]
        exact data.within mem (Nat.le_refl _) input
      · rw [put_other eq]
        exact old.2 i
  · exact old

theorem Stored.push (h : Stored s) (built : Built s) (input : x ≤ s.n)
    (safe : append.Safe s x (s.n + 1)) : Stored (s.push x) := by
  have mem := h.memory built (Nat.le_succ _)
  have cut : x ≤ bound (s.n + 1) := by unfold bound; omega
  intro f
  rw [push_n, ← append_eq]
  cases f
  · exact safe.logs.stored mem cut (h .logs).grow
  · exact safe.owner.stored mem cut (h .owner).grow
  · exact safe.starts.stored mem cut (h .starts).grow
  · exact safe.masks.stored mem cut (h .masks).grow
  · exact safe.mins.stored mem cut (h .mins).grow
  · exact safe.last.stored mem cut (safe.prev.stored mem cut (h .tab).grow)

end Proofs.BeeKEM.Variants.C1.Range.Program
