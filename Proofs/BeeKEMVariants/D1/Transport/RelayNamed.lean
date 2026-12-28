module

public import Proofs.BeeKEMVariants.D1.Transport.RelayArchive
public import Proofs.BeeKEMVariants.D1.Transport.NameStable

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Relay.Depot

open Security LocalName

variable {U Sig : Type}

def keep : List (LocalName.Note U Sig) → Slots U Sig
  | [] => fun _ ↦ none
  | p :: ps => Function.update (keep ps) p.seq (some p)

theorem keep_eq (f : ℕ → Name U) (ps : Archive U Sig) :
    keep (ps.map (LocalName.note f)) = index f ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, keep, ih]
    rfl

def names (rs : List (LocalName.Ref U)) :=
  rs.filterMap (fun x ↦ match x with | .inl j => some j | .inr _ => none)

def entries (ps : List (LocalName.Note U Sig)) := ps.flatMap (fun p ↦ names p.body)

theorem names_links (f : ℕ → Name U) (rs : List Link) :
    names (links f rs) = (rs.filterMap Fan.real).map f := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | note k => exact ih
    | real i => exact congrArg (List.cons (f i)) ih

theorem entries_map (f : ℕ → Name U) (ps : Archive U Sig) :
    entries (ps.map (LocalName.note f)) =
      (ps.flatMap (fun p ↦ p.body.filterMap Fan.real)).map f := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold entries at *
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih, List.map_append]
    exact congrArg (· ++ _) (names_links f p.body)

theorem cut [LinearOrder U] (sign : Sign U Sig) (s : Ledger.State U) (qs : Decode.Stations U Sig)
    (xs tail : List (Request U)) {r : Request U} {e : Event U}
    (sent : Ledger.plan (Ledger.run s xs) r = .publish e) :
    let q := Trace.drive sign e.author s (qs e.author) xs
    let full := xs ++ r :: tail
    ⟨e.author, (Ledger.run s xs).hist.rank, q.top.wire⟩ ∈ Decode.headers sign s qs full ∧
      q.files ⊆ (Trace.drive sign e.author s (qs e.author) full).files := by
  induction xs generalizing s qs with
  | nil =>
    obtain ⟨ps, eq⟩ := Trace.drive_append sign e.author s (qs e.author) (r :: tail)
    refine ⟨?_, ?_⟩
    · change Ledger.plan s r = _ at sent
      simp [Decode.headers, Decode.emit, sent, Ledger.run, Trace.drive]
    · intro p hp
      change p ∈ (Trace.drive sign e.author s (qs e.author) (r :: tail)).files
      rw [eq]
      exact List.mem_append_right ps hp
  | cons x xs ih =>
    obtain ⟨mem, sub⟩ := ih (Ledger.step s x) (Decode.stations sign s qs x) sent
    exact ⟨List.mem_append_right (Decode.emit s qs x) mem, sub⟩

variable {M : ℕ} {r : Request (Fin M)} {e : Event (Fin M)}

theorem named (sign : Hot.Authorize (Fin M) Sig) (anchor : Fin M)
    (xs tail : List (Request (Fin M)))
    (sent : Ledger.plan (final anchor xs) r = .publish e) :
    let full := xs ++ r :: tail
    let f := address (final anchor full)
    let q := Trace.endpoint (Hot.labels sign anchor full) e.author anchor xs
    let h := header f ⟨e.author, (final anchor xs).hist.rank, q.top.wire⟩
    let saved := Hot.notesOut sign anchor full e.author
    let rows := (needed q.files (refs h.refs)).map (LocalName.note f)
    h ∈ Hot.mainOut sign anchor full e.author ∧
      get (keep saved) h.refs = (some rows, rows.length) ∧
      (∀ p ∈ rows, p ∈ saved ∧ p.signer = e.author ∧ p.tag = sign e.author p.seq p.body) ∧
      (refs h.refs ≠ [] → entries rows = (direct q.files).map f) := by
  intro full f q h saved rows
  let tag := Hot.labels sign anchor full
  let files := publicFiles tag anchor full e.author
  obtain ⟨main, contained⟩ := cut tag (Ledger.init anchor) (fun _ ↦ State.empty) xs tail sent
  have incl : q.files ⊆ files := contained
  have ok := Fan.history tag e.author anchor xs
  have all := (Fan.history tag e.author anchor full).papers
  have savedEq : saved = files.map (LocalName.note f) := Hot.notes_eq ..
  have refsEq : refs h.refs = q.top.wire.filterMap Fan.aux := refs_eq f q.top.wire
  have listed : rows ⊆ saved := by
    rw [savedEq]
    exact List.map_subset _ (List.Subset.trans (subset _ _) incl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Hot.main_eq]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨main, by simp⟩)
  · have avail : Stored (index f files) f (needed q.files (q.top.wire.filterMap Fan.aux)) :=
      fun p hp ↦ covers all f p (incl (subset _ _ hp))
    rw [savedEq, keep_eq]
    unfold rows
    rw [refsEq, List.length_map]
    exact get_eq ok.papers ok.wire avail
  · exact fun p hp ↦ ⟨listed hp, Hot.notes_signed (listed hp)⟩
  · intro hit
    unfold rows
    simp only [entries_map, needed, hit, ite_false, part_real]

theorem keep_hit (xs : List (LocalName.Note U Sig)) {k : ℕ} {p : LocalName.Note U Sig}
    (h : keep xs k = some p) : p.seq = k := by
  induction xs with
  | nil => simp [keep] at h
  | cons x xs ih =>
    rw [keep] at h
    by_cases eq : k = x.seq
    · rw [eq, Function.update_self] at h
      exact (congrArg LocalName.Note.seq (Option.some.inj h).symm).trans eq.symm
    · rw [Function.update_of_ne eq] at h
      exact ih h

theorem keep_part {xs ys : List (LocalName.Note U Sig)} (sub : ys ⊆ xs)
    (distinct : (xs.map LocalName.Note.seq).Nodup) {p : LocalName.Note U Sig}
    (hit : p ∈ ys) : keep ys p.seq = some p := by
  induction ys with
  | nil => simp at hit
  | cons y ys ih =>
    rw [keep]
    by_cases same : p.seq = y.seq
    · have eq := List.inj_on_of_nodup_map distinct (sub hit) (sub (List.mem_cons_self ..)) same
      rw [eq, Function.update_self]
    · rw [Function.update_of_ne same]
      exact ih (fun _ mem ↦ sub (List.mem_cons_of_mem _ mem))
        ((List.mem_cons.mp hit).resolve_left (fun h ↦ same (congrArg LocalName.Note.seq h)))

theorem pull_part {xs ys rows : List (LocalName.Note U Sig)} (gas : ℕ) (ask : List ℕ)
    (sub : ys ⊆ xs) (distinct : (xs.map LocalName.Note.seq).Nodup)
    (here : rows ⊆ ys) {cost : ℕ} (ok : pull (keep xs) gas ask = (some rows, cost)) :
    pull (keep ys) gas ask = (some rows, cost) := by
  induction gas generalizing ask rows cost with
  | zero =>
    match ask with
    | [] => exact ok
    | [_] => exact ok
    | _ :: _ :: _ => exact ok
  | succ n ih =>
    match ask with
    | [] => exact ok
    | a :: b :: more => exact ok
    | [k] =>
      rw [pull] at ok ⊢
      cases hit : keep xs k with
      | none => simp [hit] at ok
      | some p =>
        cases rest : pull (keep xs) n (refs p.body) with
        | mk data reads =>
          cases data with
          | none => simp [hit, rest] at ok
          | some older =>
            simp only [hit, rest, Option.map_some, Prod.mk.injEq, Option.some.injEq] at ok
            obtain ⟨rfl, rfl⟩ := ok
            have yes := keep_part sub distinct (here (List.mem_cons_self ..))
            rw [keep_hit xs hit] at yes
            have back := ih (refs p.body) (rows := older)
              (fun _ mem ↦ here (List.mem_cons_of_mem _ mem)) rest
            simp [yes, back]

theorem cached {xs ys rows : List (LocalName.Note U Sig)} (rs : List (Ref U))
    (sub : ys ⊆ xs) (distinct : (xs.map LocalName.Note.seq).Nodup)
    (here : rows ⊆ ys) {cost : ℕ} (ok : get (keep xs) rs = (some rows, cost)) :
    get (keep ys) rs = (some rows, cost) :=
  pull_part _ _ sub distinct here ok

end Proofs.BeeKEM.Variants.C1.Head.Relay.Depot
