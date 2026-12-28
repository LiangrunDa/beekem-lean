module

public import Proofs.BeeKEM.Security.CommonPackOnline

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h k B M : Nat}

abbrev Slice (m q : Nat) := Slot q → List (Query (User m)) → List (Query (User m))

def throughRow (s : Slot q) : List (Query (User m)) → List (Query (User m))
  | [] => []
  | r :: qs => r :: (if endsAt s r then [] else throughRow s qs)

theorem before_through (s : Slot q) (xs : List (Query (User m))) :
    beforeRow s (throughRow s xs) = beforeRow s xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih => cases eq : endsAt s r <;> simp [throughRow,beforeRow,eq,ih]

theorem before_of_through_eq {s : Slot q} {xs ys : List (Query (User m))}
    (eq : throughRow s xs = throughRow s ys) : beforeRow s xs = beforeRow s ys := by
  rw [← before_through s xs,eq,before_through]

theorem through_through (s : Slot q) (xs : List (Query (User m))) :
    throughRow s (throughRow s xs) = throughRow s xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih => cases eq : endsAt s r <;> simp [throughRow,eq,ih]

theorem through_prefix (s : Slot q) (xs : List (Query (User m))) :
    throughRow s xs <+: xs := by
  induction xs with
  | nil => exact List.prefix_rfl
  | cons r xs ih =>
    rw [throughRow]
    split
    · exact ⟨xs,rfl⟩
    · obtain ⟨tail,eq⟩ := ih
      exact ⟨tail,congrArg (r :: ·) eq⟩

theorem through_length (s : Slot q) (xs : List (Query (User m))) :
    (throughRow s xs).length ≤ xs.length := (through_prefix s xs).length_le

variable (cut : Slice m q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n)

namespace ScanRows

def nextWith (D : ScanRows P n m q h B) : Search.Step (Slot q) P n m q h B :=
  fun j b i v a s ↦
    let M := partialMask s ⟨D.initial j b i v,a⟩
    let t := transcript M hh g fill k A pad j b v
    D.read j b i v s (cut s t.log)

def searchWith (D : ScanRows P n m q h B) :
    Search (Slot q) P n m q h (B*2^(q+1)) B :=
  Search.rows start (D.nextWith cut hh g fill k A pad) (q+1)

def RepeatsWith (J : Design m q k (B*2^(q+1)) M) : Prop :=
  ∀ j b r v, Agrees v.side.1.1.1 → active J hh g fill A pad j b r v = true →
    ∀ s N, Before s (J.mask r) N →
      cut s (transcript (partialMask s N) hh g fill k A pad j b v).log =
      cut s (transcript (J.mask r) hh g fill k A pad j b v).log

theorem before_search (D : ScanRows P n m q h B) :
    D.searchWith beforeRow hh g fill k A pad = D.search hh g fill k A pad := rfl

theorem before_repeats (J : Design m q k (B*2^(q+1)) M)
    (rep : RepeatsWith throughRow hh g fill k A pad J) :
    Repeats hh g fill k A pad J :=
  fun j b r v good hit s N pre ↦ before_of_through_eq (rep j b r v good hit s N pre)

end ScanRows

namespace Online

def planWith (D : Online m q B) : RowPlan m q B where
  initial := D.initial
  decisions i t s := D.read i s (cut s t.log)

theorem before_plan (D : Online m q B) : D.planWith beforeRow = D.plan := rfl

end Online
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
