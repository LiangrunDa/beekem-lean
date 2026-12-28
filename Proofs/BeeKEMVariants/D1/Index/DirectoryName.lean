module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryReserve
public import Proofs.BeeKEMVariants.D1.Transport.NamePacket
public import Proofs.BeeKEMVariants.D1.Wire.WireHeadFrame

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory

open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire.Meta (binary width binary_length)

variable {M : Nat} {s u : Book} {h : Handle} {p q : Ptr (Fin M)}

def person (x : Fin M) : Bits := (binary.put x.val).toArray

def signer : Ptr (Fin M) → Fin M
  | .inl a | .inr a => a.1

def serial : Ptr (Fin M) → Nat
  | .inl a | .inr a => a.2

def label : Ptr (Fin M) → Bits
  | .inl a => (false :: binary.put a.2).toArray
  | .inr a => (true :: binary.put a.2).toArray

def weight (p : Ptr (Fin M)) := width (signer p).val + (1 + width (serial p))

def refBits : Ref (Fin M) → Nat
  | .inl a => weight (.inl a)
  | .inr n => 1 + width n

theorem binary_inj : Function.Injective binary.put := by
  intro x y eq
  have undo := binary.undo x []
  rw [eq,binary.undo] at undo
  exact (Prod.mk.inj undo).1.symm

theorem person_inj : Function.Injective (person (M := M)) := by
  intro x y same
  exact Fin.ext (binary_inj (List.toArray_inj same))

theorem pair_inj (a : person (signer p) = person (signer q)) (b : label p = label q) : p = q := by
  have who := person_inj a
  cases p <;> cases q <;> have eq := List.toArray_inj b <;>
    simp only [List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and,
      true_and] at eq <;> exact congrArg _ (Prod.ext who (binary_inj eq))

theorem person_size (x : Fin M) : (person x).size = width x.val := by
  rw [person,List.size_toArray,binary_length]

theorem label_size (p : Ptr (Fin M)) : (label p).size = 1 + width (serial p) := by
  cases p <;> simp only [label,serial,List.size_toArray,List.length_cons,binary_length,Nat.add_comm]

theorem weight_eq (p : Ptr (Fin M)) : weight p = (person (signer p)).size + (label p).size := by
  rw [weight,person_size,label_size]

theorem width_fit {n w : Nat} (fits : n < 2^w) : width n ≤ 2*w+1 := by
  have := Nat.size_le.mpr fits
  unfold width
  omega

theorem weight_fit {w : Nat} (author : (signer p).val < 2^w)
    (counter : serial p < 2^w) : weight p ≤ 4*w + 3 := by
  have := width_fit author
  have := width_fit counter
  unfold weight
  omega

namespace Book

def resolve (s : Book) (p : Ptr (Fin M)) := s.locate (person (signer p)) (label p)

def search (s : Book) (p : Ptr (Fin M)) := s.query (person (signer p)) (label p)

theorem Valid.resolve_unique (ok : Valid s) (a : s.resolve p = some h) (b : s.resolve q = some h) :
    p = q := by
  obtain ⟨who,num⟩ := ok.unique a b
  exact pair_inj who num

theorem Valid.search (ok : Valid s) (p : Ptr (Fin M)) :
    (s.search p).1 = s.resolve p ∧ (s.search p).2 ≤ 4*weight p + 12 := by
  rw [weight_eq]
  exact ok.query_spec _ _

theorem Extends.address (ext : Extends s u) (found : s.resolve p = some h) :
    u.resolve p = some h := ext.hit found

theorem Valid.back (before : Valid s) (after : Valid u) (ext : Extends s u)
    (live : s.live h) (found : u.resolve p = some h) : s.resolve p = some h := by
  obtain ⟨x,t,old⟩ := (before.live_iff _).mp live
  obtain ⟨rfl,rfl⟩ := after.unique found (ext.hit old)
  exact old

abbrev Bound (s : Book) (p : Ptr (Fin M)) (o : Result) :=
  Reserved s (person (signer p)) (label p) o

def openName (s : Book) (p : Ptr (Fin M)) := s.reserve (person (signer p)) (label p)

def follow (s : Book) (i : Nat) : Ref (Fin M) → Result
  | .inl a => s.openName (.inl a)
  | .inr n => s.reserveAt i (true :: binary.put n).toArray

theorem openName_spec (ok : Valid s) (p : Ptr (Fin M)) :
    let a := s.openName p
    Bound s p a ∧ a.book.people.used ≤ s.people.used + 1 ∧
      a.book.bits ≤ s.bits + weight p ∧ a.frames ≤ 6*weight p + 21 := by
  rw [weight_eq,← Nat.add_assoc]
  exact reserve_spec ok _ _

theorem follow_spec (ok : Valid s) {y : Fin M} {i : Nat}
    (known : s.people.lookup (person y) = some i) (r : Ref (Fin M)) :
    let a := s.follow i r
    Bound s (ptr y r) a ∧ a.book.people.used ≤ s.people.used + 1 ∧
      a.book.bits ≤ s.bits + refBits r ∧ a.frames ≤ 6*refBits r + 21 := by
  cases r with
  | inl a => exact openName_spec ok (.inl a)
  | inr n =>
    let t := label (.inr (y,n))
    obtain ⟨done,people,space,cost⟩ := reserveAt_spec ok known t
    have sz : t.size = refBits (.inr n : Ref (Fin M)) := label_size (.inr (y,n))
    rw [sz] at space cost
    refine ⟨done,?_,?_,cost.trans (Nat.add_le_add_left (by decide) _)⟩
    · change (s.reserveAt i t).book.people.used ≤ _
      rw [people]
      exact Nat.le_succ _
    change (s.reserveAt i t).book.bits ≤ _
    rw [space]
    split <;> omega

end Book
end BeeKEMVariants.Dynamic.Directory
