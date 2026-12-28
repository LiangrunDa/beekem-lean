module

public import Proofs.BeeKEMVariants.D1.Transport.RelayLoad
public import Proofs.BeeKEMVariants.D1.Transport.Name

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Relay.Depot

open Security

variable {U Sig : Type} {ps : Archive U Sig} {rs : List Link}
  {f : ℕ → LocalName.Name U}

abbrev Slots (U Sig : Type) := ℕ → Option (LocalName.Note U Sig)

def refs (xs : List (LocalName.Ref U)) :=
  xs.filterMap (fun x ↦ match x with | .inr k => some k | .inl _ => none)

theorem refs_eq (f : ℕ → LocalName.Name U) (rs : List Link) :
    refs (LocalName.links f rs) = rs.filterMap Fan.aux := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | real i => exact ih
    | note k => exact congrArg (List.cons k) ih

def part : Archive U Sig → Archive U Sig
  | [] => []
  | p :: ps => if (p.body.filterMap Fan.aux).isEmpty then [p] else p :: part ps

def needed (ps : Archive U Sig) (ask : List ℕ) := if ask = [] then [] else part ps

theorem part_real (ps : Archive U Sig) :
    (part ps).flatMap (fun p ↦ p.body.filterMap Fan.real) = direct ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [part, direct]
    split <;> simp [ih]

theorem needed_cons (p : Note U Sig) (ps : Archive U Sig) (k : ℕ) :
    needed (p :: ps) [k] = p :: needed ps (p.body.filterMap Fan.aux) := by
  unfold needed
  by_cases hit : p.body.filterMap Fan.aux = [] <;> simp [part, hit]

def pull (slot : Slots U Sig) :
    ℕ → List ℕ → Option (List (LocalName.Note U Sig)) × ℕ
  | _, [] => (some [], 0)
  | n + 1, [k] =>
      match slot k with
      | none => (none, 1)
      | some p =>
          let rest := pull slot n (refs p.body)
          (rest.1.map (p :: ·), rest.2 + 1)
  | _, _ => (none, 0)

def get (slot : Slots U Sig) (xs : List (LocalName.Ref U)) :=
  let ask := refs xs
  pull slot (ask.headD 0 + 1) ask

def Stored (slot : Slots U Sig) (f : ℕ → LocalName.Name U) (ps : Archive U Sig) :=
  ∀ p ∈ ps, slot p.seq = some (LocalName.note f p)

variable {slot : Slots U Sig} {gas : ℕ}

theorem read (line : Fan.Line ps) (head : Fan.Last ps.length rs)
    (haveIt : Stored slot f (needed ps (rs.filterMap Fan.aux)))
    (fuel : rs.filterMap Fan.aux ≠ [] → ps.length ≤ gas) :
    let wanted := needed ps (rs.filterMap Fan.aux)
    pull slot gas (rs.filterMap Fan.aux) = (some (wanted.map (LocalName.note f)), wanted.length) := by
  induction line generalizing rs gas with
  | nil =>
    rcases head with bare | ⟨k, size, _⟩
    · simp [bare, needed, pull]
    · simp at size
  | @cons p ps old order prior ih =>
    rcases head with bare | ⟨k, size, ask⟩
    · simp [bare, needed, pull]
    · have id : k = p.seq := by rw [order]; exact (Nat.succ.inj size).symm
      subst k
      rw [ask, needed_cons] at haveIt
      have full := fuel (by simp [ask])
      have hit := haveIt p (List.mem_cons_self ..)
      cases gas with
      | zero => simp at full
      | succ n =>
        have tail : Stored slot f (needed ps (p.body.filterMap Fan.aux)) :=
          fun a ha ↦ haveIt a (List.mem_cons_of_mem _ ha)
        have recEq := ih prior tail (gas := n) (fun _ ↦ Nat.le_of_succ_le_succ full)
        dsimp only
        rw [ask, needed_cons, pull, hit]
        simp only [LocalName.note, refs_eq, recEq, Option.map_some, List.map_cons, List.length_cons]

theorem get_eq (line : Fan.Line ps) (head : Fan.Last ps.length rs)
    (haveIt : Stored slot f (needed ps (rs.filterMap Fan.aux))) :
    let wanted := needed ps (rs.filterMap Fan.aux)
    get slot (LocalName.links f rs) = (some (wanted.map (LocalName.note f)), wanted.length) := by
  unfold get
  rw [refs_eq]
  apply read line head haveIt
  intro hit
  obtain ⟨k, size, ask⟩ := head.resolve_left hit
  simp [size, ask]

def index (f : ℕ → LocalName.Name U) : Archive U Sig → Slots U Sig
  | [] => fun _ ↦ none
  | p :: ps => Function.update (index f ps) p.seq (some (LocalName.note f p))

theorem below (line : Fan.Line ps) : ∀ p ∈ ps, p.seq < ps.length := by
  induction line with
  | nil => simp
  | @cons p ps old order prior ih =>
    intro q hq
    rcases List.mem_cons.mp hq with eq | mem
    · simp [eq, order]
    · exact (ih q mem).trans (Nat.lt_succ_self _)

theorem covers (line : Fan.Line ps) (f : ℕ → LocalName.Name U) :
    Stored (index f ps) f ps := by
  induction line with
  | nil => simp [Stored]
  | @cons p ps old order prior ih =>
    intro q hq
    rcases List.mem_cons.mp hq with eq | mem
    · simp [eq, index]
    · have ne : q.seq ≠ p.seq := by rw [order]; exact (below old q mem).ne
      rw [index, Function.update_of_ne ne]
      exact ih q mem

theorem subset (ps : Archive U Sig) (ask : List ℕ) : needed ps ask ⊆ ps := by
  unfold needed
  split
  · exact List.nil_subset _
  · induction ps with
    | nil => exact List.Subset.refl _
    | cons p ps ih =>
      rw [part]
      split
      · exact List.cons_subset_cons _ (List.nil_subset _)
      · exact List.cons_subset_cons _ ih

variable [LinearOrder U]

theorem endpoint (sign : Sign U Sig) (author anchor : U) (xs : List (Request U))
    (f : ℕ → LocalName.Name U) :
    let q := Trace.endpoint sign author anchor xs
    let ask := q.top.wire.filterMap Fan.aux
    let wanted := needed q.files ask
    get (index f q.files) (LocalName.links f q.top.wire) =
      (some (wanted.map (LocalName.note f)), wanted.length) ∧
      (ask ≠ [] → wanted.flatMap (fun p ↦ p.body.filterMap Fan.real) = direct q.files) := by
  intro q ask wanted
  have ok := Fan.history sign author anchor xs
  refine ⟨get_eq ok.papers ok.wire (fun p hp ↦ covers ok.papers f p (subset _ _ hp)), ?_⟩
  intro hit
  simpa [wanted, needed, hit] using part_real q.files

end Proofs.BeeKEM.Variants.C1.Head.Relay.Depot
