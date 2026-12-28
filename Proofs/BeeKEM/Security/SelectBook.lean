module

public import Proofs.BeeKEM.Security.SelectRefresh

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret

variable {P : Suite} {n m q h : Nat} (M : Mask m q)

abbrev Book (P : Suite) := List (Batch.Pair P)

def book (x : Draw P m q h) : Book P :=
  (List.ofFn (code m q h).symm).filterMap fun a ↦
    if M.mark a then none else some (x.1 a)

def known (b : Book P) (p : P.PK) : Bool := decide (p ∈ b.map Prod.fst)

def lookup (fill : P.SK) (b : Book P) (p : P.PK) : P.SK :=
  ((b.find? fun t ↦ decide (t.1 = p)).map Prod.snd).getD fill

def expose (fill : P.SK) (b : Book P) (I : Public.Inputs (User m) P) :
    Public.Inputs (User m) P :=
  { I with compromise := fun _ ps ↦ ps.map fun p ↦ (p, lookup fill b p) }

theorem lists (fill : P.SK) (b : Book P) (I : Public.Inputs (User m) P) :
    Screen.Lists (expose fill b I) := by
  intro u ps
  simp [expose, Function.comp_def]

theorem book_length (x : Draw P m q h) : (book M x).length ≤ count m q h := by
  simpa only [book, List.length_ofFn] using
    List.length_filterMap_le (l := List.ofFn (code m q h).symm)
      (f := fun a ↦ if M.mark a then none else some (x.1 a))

theorem book_mem (x : Draw P m q h) (r : Batch.Pair P) :
    r ∈ book M x ↔ ∃ a, M.mark a = false ∧ x.1 a = r := by
  rw [book, List.mem_filterMap]
  constructor
  · rintro ⟨a, _, eq⟩
    cases used : M.mark a <;> simp [used] at eq
    exact ⟨a, used, eq⟩
  · rintro ⟨a, keep, rfl⟩
    exact ⟨a, List.mem_ofFn.mpr ⟨code m q h a, Equiv.symm_apply_apply _ _⟩,
      by simp only [keep, Bool.false_eq_true, ↓reduceIte]⟩

theorem known_iff (x : Draw P m q h) {p : P.PK} :
    known (book M x) p = true ↔ ∃ a, M.mark a = false ∧ table x a = p := by
  rw [known, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨r, mem, rfl⟩
    obtain ⟨a, keep, eq⟩ := (book_mem M x r).mp mem
    exact ⟨a, keep, congrArg Prod.fst eq⟩
  · rintro ⟨a, keep, rfl⟩
    exact ⟨x.1 a, (book_mem M x _).mpr ⟨a, keep, rfl⟩, rfl⟩

theorem recognizes (x : Draw P m q h) {p : P.PK}
    (src : ∃ a, M.mark a = false ∧ table x a = p) : known (book M x) p = true :=
  (known_iff M x).mpr src

theorem book_same (K : Keys P) (j : Slot q) (x : Sample P n m q h) :
    book M (world M K j x) = book M x.1.1.2.1.1 := by
  unfold book
  apply congrArg (fun f ↦ List.filterMap f (List.ofFn (code m q h).symm))
  funext a
  cases keep : M.mark a with
  | true => rfl
  | false =>
    exact congrArg some (assign_keep M j (x.1.1.2.1.1.1, (parts K x).2.1) keep)

theorem book_eq (K : Keys P) (j : Slot q) (x : Sample P n m q h) (_active : M.row j = true) :
    book M (world M K j x) = book M x.1.1.2.1.1 :=
  book_same M K j x

theorem book_recoinAll (x : Draw P m q h) (mask : Slot q → Address m q h → Bool) :
    book M (recoinAll mask x) = book M x := rfl

variable (hh : 0 < h) (fill : P.SK) {x : Draw P m q h} {K : Keys P}

theorem lookup_eq (v : Valid K x) {p : P.PK} (hit : known (book M x) p = true) :
    lookup fill (book M x) p = K.sk p := by
  unfold lookup
  cases eq : (book M x).find? (fun t ↦ decide (t.1 = p)) with
  | none =>
    obtain ⟨r, mem, val⟩ := List.mem_map.mp (of_decide_eq_true hit)
    exact (List.find?_eq_none.mp eq r mem (decide_eq_true val)).elim
  | some r =>
    have key : r.1 = p := by simpa only [decide_eq_true_eq] using List.find?_some eq
    obtain ⟨a, _, src⟩ := (book_mem M x _).mp (List.mem_of_find?_eq_some eq)
    exact (congrArg Prod.snd src.symm).trans
      ((v.1 a).symm.trans (congrArg K.sk ((congrArg Prod.fst src).trans key)))

theorem agrees (v : Valid K x) (e : P.SK ↪ Bits n) (J : Public.Inputs (User m) P) :
    ((generate m q h hh K e).publicInputs x).Agrees (expose fill (book M x) J)
      (fun _ p ↦ known (book M x) p = true) := by
  intro u ps ok
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p) (lookup_eq M fill v (ok p hp)).symm

theorem agrees_recoinAll (v : Valid K x) (e : P.SK ↪ Bits n) (J : Public.Inputs (User m) P) :
    ((generate m q h hh K e).publicInputs (recoinAll M.allow x)).Agrees
      (expose fill (book M x) J) (fun _ p ↦ known (book M x) p = true) :=
  agrees M hh fill v e J

end Proofs.BeeKEM.Security.Live.Wide.Select
