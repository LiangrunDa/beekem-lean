module

public import Proofs.BeeKEM.Security.CommonPackRotationValid
public import Proofs.BeeKEM.Security.CommonPackSyntaxPacking

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation

open IdealSecret Live.Wave SingleChallenge Batch.Path

structure Plan (m : Nat) where
  founder : User m
  guests : List (User m)
  jobs : List (Turn (User m))
  distinct : (founder :: guests).Nodup
  listed : Listed (founder :: guests) jobs

section Single
variable {m q N n : Nat} {P : Suite} (plans : Fin N → Plan m)

def Plan.steps (p : Plan m) := program p.founder p.guests p.jobs

def form := Syntax.lines (fun i ↦ (plans i).steps)

theorem bound (short : ∀ i, (plans i).steps.length ≤ q+1) : (form plans).limit ≤ q+1 :=
  Syntax.lines_limit short

theorem admits (pick : Response (User m) P n → Fin N)
    (judge : Fin N → Round.Judge (User m) P n) :
    (form plans).Allows (fun y ↦ Growing.play (plans (pick y)).steps (judge (pick y)) y) :=
  Syntax.lines_allows (fun _ ↦ List.cons_ne_nil _ _) pick judge

theorem witness (q k : Nat) (use : Access m) (t : Transcript (User m))
    (hit : t ∈ (form plans).scored k) : (feature m q).Accepts use k (table m q) t := by
  have win := ((Syntax.Form.mem_scored k t).mp hit).2
  obtain ⟨i,eq⟩ := Syntax.lines_scored (Syntax.reference m) Data.unchanged k ()
    (fun _ _ ↦ false) (fun _ ↦ false) hit
  rw [← eq] at win ⊢
  exact accepts q k (Syntax.reference m) Data.unchanged () (fun _ _ ↦ false)
    (fun _ ↦ false) (plans i).distinct (plans i).listed (fun _ ↦ true) win

theorem pass (q : Nat) (use : Access m) :
    (form plans).checkAll (feature m q) use 1 = true := by
  rw [(form plans).checkAll_iff _ _ _ (by decide)]
  intro k _
  exact ((form plans).build_iff _ _ _ _ (by decide)).mpr
    ⟨table m q,witness plans q k use⟩
end Single

variable (m q : Nat → Nat)

def schema : Feature.Schema m q (fun _ ↦ 1) (fun _ ↦ 2) :=
  ⟨fun _ ↦ Nat.zero_lt_one,fun z _ ↦ feature (m z) (q z),fun z _ ↦ all (m z)⟩

def tables : Feature.Tables m q (fun _ ↦ 1) (fun _ ↦ 2) := fun z _ ↦ table (m z) (q z)

def schedule := (schema m q).schedule (tables m q)

def bundle : Meter.Bundle (schedule m q) :=
  (schema m q).bundle (tables m q) (fun z _ ↦ reader (m z) (q z))
    (Compile.unrestrictedReaders m)

theorem fast (pq : PolyBound q) : (bundle m q).Cheap :=
  (schema m q).cheap (tables m q) pq ⟨_,price_poly pq,fun z _ _ ↦ cheap (m z) (q z)⟩
    ⟨_,PolyBound.const 1,Compile.read_all m⟩

variable {m q} {P : Nat → Suite} {bits h N : Nat → Nat}
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

theorem reads : (schedule m q).Reads A := (schedule m q).reads_all (fun _ _ ↦ rfl) A

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

theorem covered (plans : ∀ z, Fin (N z) → Plan (m z))
    (runs : ∀ z tag, (form (plans z)).Allows (A z tag)) :
    (schedule m q).Covered hh K e S f A := by
  intro z k _
  apply Filter.Eventually.of_forall
  intro x y D t win
  exact witness (plans z) (q z) k (all (m z)) _ ((runs z _).scored k D (f z) x y _ win)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation
