module

public import Proofs.BeeKEM.Security.CommonPackFeatureQuotas

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature.Recovery.Quotas

open Phase

section Fixed

variable {m q r : Nat}

def size (m q r : Nat) := (q+2) * width m q ^ r

theorem positive (m q r : Nat) : 0 < size m q r :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))

def symbol (m q : Nat) : Fin (width m q) ≃ Entry m q :=
  (finSuccEquiv _).trans (Equiv.optionCongr finProdFinEquiv.symm)

def directory (m q r : Nat) : Fin (size m q r) ≃ Fin (q+2) × (Fin r → Entry m q) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _)
    (finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) (symbol m q))))

def policy (m q r : Nat) (i : Fin (size m q r)) : Renew.Policy m :=
  let z := directory m q r i
  ⟨z.1.val,lookup z.2⟩

theorem policy_sparse (i : Fin (size m q r)) : (limited (policy m q r i)).card ≤ r :=
  sparse _ _

theorem index_of_sparse (q : Nat) {R : Renew.Policy m} (few : (limited R).card ≤ r) :
    ∃ i, policy m q r i = clip q R := by
  obtain ⟨f,eq⟩ := list_of_limited q few
  let c : Fin (q+2) := ⟨min R.cut (q+1),by omega⟩
  refine ⟨(directory m q r).symm (c,f),?_⟩
  simp only [policy,Equiv.apply_symm_apply,eq]
  rfl

def Allowed (r : Nat) (t : Transcript (User m)) : Prop :=
  ∃ R, (limited R).card ≤ r ∧ Renew.Trace R t.dag t.log

theorem exists_iff {t : Transcript (User m)} (len : t.log.length ≤ q+1)
    (hist : Serial 1 t.log) :
    (∃ i, Renew.Trace (policy m q r i) t.dag t.log) ↔ Allowed r t := by
  constructor
  · exact fun ⟨i,ok⟩ ↦ ⟨_,policy_sparse i,ok⟩
  rintro ⟨R,few,ok⟩
  obtain ⟨i,eq⟩ := index_of_sparse q few
  exact ⟨i,eq.symm ▸ (trace_clip len hist).mpr ok⟩

end Fixed

variable {m q : Nat → Nat} (r : Nat)

theorem poly (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ size (m z) (q z) r) := by
  unfold size
  apply (pq.add (PolyBound.const 2)).mul
  induction r with
  | zero => simpa only [pow_zero] using PolyBound.const 1
  | succ r ih => simpa only [pow_succ] using ih.mul (width_poly pm pq)

def bank (m q : Nat → Nat) (r : Nat) : Bank m (fun z ↦ size (m z) (q z) r) :=
  ⟨fun z ↦ positive (m z) (q z) r,fun z _ ↦ policy (m z) (q z) r⟩

theorem check_iff {z k : Nat} (t : Transcript (User (m z))) (len : t.log.length ≤ q z+1)
    (hist : Serial 1 t.log) :
    (bank m q r).check z k t = true ↔ Allowed r t :=
  ((bank m q r).check_iff z k t).trans (exists_iff len hist)

open IdealSecret SingleChallenge Batch.Path

variable {P : Nat → Suite} {bits h : Nat → Nat}
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

theorem accepts_iff (limit : ∀ z x, Game.QueryBound (A z x) (q z+1)) :
    (bank m q r).Accepts hh K e f A ↔
      ∀ z k, 1 ≤ k → ∀ t : Labeling.Scored hh K e f A z k, Allowed r t.val := by
  refine forall_congr' fun z ↦ forall_congr' fun k ↦ forall_congr' fun _ ↦
    forall_congr' fun t ↦ ?_
  obtain ⟨_,x,y,_,rfl,_⟩ := t
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let w : Nat → Bool := fun _ ↦ false
  exact check_iff r _ ((limit z (Derived.tags x)).length (D.derived (f z)).game k w (x,y))
    (serial_derived D (f z) (A z (Derived.tags x)) k w (x,y))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature.Recovery.Quotas
