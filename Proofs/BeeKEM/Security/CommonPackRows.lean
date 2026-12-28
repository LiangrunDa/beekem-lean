module

public import Proofs.BeeKEM.Security.CommonPackOrder
public import Proofs.BeeKEM.Security.CommonPackPrefix
public import Proofs.BeeKEM.Security.CommonPackVector

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h k L M B : Nat}

structure ScanRows (P : Suite) (n m q h B : Nat) where
  initial : Slot q → Bool → Fin B → Input P n m q h → User m → Bool
  read : Slot q → Bool → Fin B → Input P n m q h → Slot q → List (Query (User m)) → Bool

namespace ScanRows

variable (D : ScanRows P n m q h B)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n)

def start : Search.Init (Slot q) P n m q h B :=
  fun _ _ _ _ _ ↦ false

def next : Search.Step (Slot q) P n m q h B :=
  fun j b i v a s ↦
    let M := partialMask s ⟨D.initial j b i v,a⟩
    let t := transcript M hh g fill k A pad j b v
    D.read j b i v s (beforeRow s t.log)

def search : Search (Slot q) P n m q h (B*2^(q+1)) B :=
  Search.rows start (D.next hh g fill k A pad) (q+1)

theorem group_eq (j : Slot q) (b : Bool) (r : Fin (B*2^(q+1))) :
    (D.search hh g fill k A pad).group j b r = group r := rfl

theorem code_eq (r : Fin (B*2^(q+1))) :
    (D.search hh g fill k A pad).code r = row r := rfl

theorem correct : (D.search hh g fill k A pad).Correct :=
  Search.rows_correct _ _ _

variable (J : Design m q k (B*2^(q+1)) M)

def Assigned (j : Slot q) (b : Bool) (r : Fin (B*2^(q+1))) (v : Input P n m q h)
    (t : Transcript (User m)) : Prop :=
  (J.mask r).initial = D.initial j b (group r) v ∧
    (J.mask r).row = row r ∧
    ∀ s, D.read j b (group r) v s (beforeRow s t.log) = row r s

def Learned : Prop :=
  ∀ j b r v, Agrees v.side.1.1.1 → active J hh g fill A pad j b r v = true →
    D.Assigned k J j b r v (transcript (J.mask r) hh g fill k A pad j b v)

def Repeats : Prop :=
  ∀ j b r v, Agrees v.side.1.1.1 → active J hh g fill A pad j b r v = true →
    ∀ s N, Before s (J.mask r) N →
      beforeRow s (transcript (partialMask s N) hh g fill k A pad j b v).log =
      beforeRow s (transcript (J.mask r) hh g fill k A pad j b v).log

theorem learned_of_choice
    (choice : ∀ j b r v t, Agrees v.side.1.1.1 → J.choose t r = true →
      D.Assigned k J j b r v t) : D.Learned hh g fill k A pad J :=
  fun j b r v valid yes ↦ choice j b r v _ valid (active_chosen J hh g fill A pad j b r v yes)

theorem recover (knows : D.Learned hh g fill k A pad J)
    (agree : Repeats hh g fill k A pad J)
    (j : Slot q) (b : Bool) (r : Fin (B*2^(q+1))) (v : Input P n m q h)
    (valid : Agrees v.side.1.1.1) (yes : active J hh g fill A pad j b r v = true) :
    let R := D.search hh g fill k A pad
    R.guess j b (R.group j b r) v R.steps = R.code r := by
  obtain ⟨init,rows,pick⟩ := knows j b r v valid yes
  refine Search.recover_at _ j b r v Fin.val (fun s ↦ s.isLt) ?_
  intro s a earlier
  let N : Mask m q := ⟨D.initial j b (group r) v,a⟩
  have same : Before s (J.mask r) N := by
    refine ⟨init,fun l lt ↦ ?_⟩
    exact (congrFun rows l).trans (earlier l lt).symm
  change D.read j b (group r) v s
    (beforeRow s (transcript (partialMask s N) hh g fill k A pad j b v).log) = row r s
  rw [agree j b r v valid yes s N same,pick s]

theorem safeComplete (knows : D.Learned hh g fill k A pad J)
    (agree : Repeats hh g fill k A pad J) :
    SafeComplete (D.search hh g fill k A pad).decoder (active J hh g fill A pad) := by
  intro j b r v valid yes
  let R := D.search hh g fill k A pad
  change R.gather j b (R.group j b r) (R.guess j b (R.group j b r) v R.steps) = some r
  rw [D.recover hh g fill k A pad J knows agree j b r v valid yes]
  exact D.correct hh g fill k A pad j b r

end ScanRows
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
