module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

variable {k a : Nat} {M N : Profile m q} {R : Profile m q → Transcript (User m)}

structure Follows (k : Nat) (R : Profile m q → Transcript (User m)) : Prop where
  clean : ∀ M j, 0 ∉ (R M).dag.past j
  compare : ∀ j : Slot q, ∀ M N, M.leaves.OutsideWallet (R M).log k → Agree j.val M N →
    Joint (j.val+1) (R M) (R N)

section

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Slot q) (b : Bool) (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (B : Player P n m) (vs : Fin h → Version P) (d : Fin h → Bits n)

theorem follows : Follows (q := q) k (record hh g fill k pad i j b pool w aux B vs d) :=
  ⟨clean hh g fill k pad i j b pool w aux B vs d,fun l _ _ safe eq ↦ joint hh g fill k pad i j b pool w aux B vs d eq l.isLt.le safe⟩

end

namespace Policy

variable (hh : 0 < h)

variable (C : Policy m q)

def start : Profile m q := ⟨C.initial,fun _ ↦ 0⟩

def step (hh : 0 < h) (R : Profile m q → Transcript (User m)) (M : Profile m q) :=
  C.best hh (R M)

def finish (hh : 0 < h) (R : Profile m q → Transcript (User m)) : Profile m q :=
  (C.step hh R)^[q+1] C.start

theorem advance (ok : Follows k R) (safe : M.leaves.OutsideWallet (R M).log k)
    (eq : Agree a M N) : Agree (a+1) (C.step hh R M) (C.step hh R N) :=
  C.best_eq hh (ok.clean M) fun j lt ↦
    ok.compare j M N safe (eq.restrict (Nat.le_of_lt_succ lt))

theorem iter (ok : Follows k R) (safe : M.leaves.OutsideWallet (R M).log k)
    (fixed : C.step hh R M = M) (r : Nat) :
    Agree r M ((C.step hh R)^[r] C.start) := by
  induction r with
  | zero =>
    have eq : (C.step hh R M).initial = C.initial := rfl
    exact ⟨fixed ▸ eq,fun _ lt ↦ (Nat.not_lt_zero _ lt).elim⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have next := C.advance hh ok safe ih
    rwa [fixed] at next

theorem recover (ok : Follows k R) (safe : M.leaves.OutsideWallet (R M).log k)
    (fixed : C.step hh R M = M) : M = C.finish hh R := by
  have eq : Agree (q+1) M (C.finish hh R) := C.iter hh ok safe fixed (q+1)
  exact congrArg₂ Profile.mk eq.init (funext fun j ↦ eq.keep j j.isLt)

theorem unique (ok : Follows k R) (s : M.leaves.OutsideWallet (R M).log k)
    (t : N.leaves.OutsideWallet (R N).log k) (left : C.step hh R M = M)
    (right : C.step hh R N = N) : M = N :=
  (C.recover hh ok s left).trans (C.recover hh ok t right).symm

end Policy

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
