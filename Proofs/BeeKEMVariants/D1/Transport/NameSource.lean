module

public import Proofs.BeeKEMVariants.D1.Transport.NameIndex

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName

open Security
open Proofs.BeeKEM.Variants.C1.Head.Decode

variable {U Sig : Type} {g : History U} {sign : Head.Sign U Sig}
  {cert : U → Archive U Sig} {h : Decode.Header U}

structure Origin (sign : Head.Sign U Sig) (g : History U)
    (cert : U → Archive U Sig) (h : Decode.Header U) : Prop where
  known : h.number ∈ g.seen
  author : (g.event h.number).author = h.author
  old : ∃ later ps, cert h.author = later ++ ps ∧ Signed sign h.author (g.dag.past h.number) ps ∧
    (∀ r ∈ h.refs, InScope (g.dag.past h.number) ps.length r) ∧
    expand g.dag (archive g.dag ps) h.refs = g.dag.past h.number

variable [LinearOrder U] {st : Ledger.State U} {qs : Stations U Sig}
  {a : Event U} {r : Request U}

theorem first_origin (mirror : Mirrors sign st qs) (sent : Ledger.plan st r = .publish a)
    (rs : List (Request U)) :
    Origin sign (Ledger.run st (r :: rs)).hist (certificates sign st qs (r :: rs))
      ⟨a.author, st.hist.rank, (qs a.author).top.wire⟩ := by
  let f := Ledger.run st (r :: rs)
  obtain ⟨_, now⟩ := mirror a.author
  have ok := now.valid.extend (Ledger.run_extends st (r :: rs))
  have later : (st.hist.publish a).Extends f.hist := by
    rw [← Ledger.history_publish sent]
    exact Ledger.run_extends _ _
  have head : st.hist.rank ∈ (st.hist.publish a).seen := Finset.mem_insert_self ..
  have eq : f.hist.dag.past st.hist.rank = st.hist.inbox a.author :=
    (later.past _ head).trans (st.hist.publish_past a)
  obtain ⟨tail, append⟩ := Head.Trace.drive_append sign a.author st (qs a.author) (r :: rs)
  refine ⟨later.seen head, ?_, tail, (qs a.author).files, append, ?_⟩
  · exact congrArg Event.author ((later.event _ head).trans (st.hist.publish_event a))
  · change Signed sign a.author (f.hist.dag.past st.hist.rank) (qs a.author).files ∧
      (∀ z ∈ (qs a.author).top.wire,
        InScope (f.hist.dag.past st.hist.rank) (qs a.author).files.length z) ∧
      (qs a.author).view f.hist = f.hist.dag.past st.hist.rank
    rw [eq]
    exact ⟨ok.papers, wire_safe ok, ok.exactView⟩

theorem origins (mirror : Mirrors sign st qs) (rs : List (Request U)) :
    ∀ h ∈ headers sign st qs rs,
      Origin sign (Ledger.run st rs).hist (certificates sign st qs rs) h := by
  induction rs generalizing st qs with
  | nil => simp [headers]
  | cons r rs ih =>
    intro h mem
    rw [headers, List.mem_append] at mem
    rcases mem with head | tail
    · unfold emit at head
      cases sent : Ledger.plan st r with
      | publish a =>
        rw [sent] at head
        obtain rfl := List.mem_singleton.mp head
        exact first_origin mirror sent rs
      | _ => simp [sent] at head
    · exact ih (mirror.step r) h tail

theorem number_set (sign : Head.Sign U Sig) (st : Ledger.State U) (qs : Stations U Sig)
    (rs : List (Request U)) :
    let ids := (headers sign st qs rs).map Decode.Header.number
    ids.Nodup ∧ ids.toFinset = (Ledger.run st rs).hist.seen \ st.hist.seen := by
  induction rs generalizing st qs with
  | nil => simp [headers]
  | cons r rs ih =>
    dsimp only
    let s := Ledger.step st r
    let us := stations sign st qs r
    obtain ⟨nd, eq⟩ := ih s us
    rw [headers, Ledger.run_cons]
    cases sent : Ledger.plan st r with
    | publish a =>
      have more : s.hist.seen = insert st.hist.rank st.hist.seen := by
        dsimp only [s]
        rw [Ledger.history_publish sent, History.publish_seen]
      have live : st.hist.rank ∈ s.hist.seen := by rw [more]; exact Finset.mem_insert_self ..
      have old : st.hist.rank ∈ (Ledger.run s rs).hist.seen :=
        (Ledger.run_extends s rs).seen live
      simp only [emit, sent, List.singleton_append, List.map_cons, List.nodup_cons,
        List.toFinset_cons]
      refine ⟨⟨?_, nd⟩, ?_⟩
      · intro hit
        have mem := List.mem_toFinset.mpr hit
        rw [eq] at mem
        exact (Finset.mem_sdiff.mp mem).2 live
      · rw [eq, more]
        ext j
        by_cases same : j = st.hist.rank
        · subst j
          simp [old, s, st.hist.fresh]
        · simp [same, s]
    | _ =>
      have same : s.hist.seen = st.hist.seen := by
        dsimp only [s]
        rw [Head.Trace.history, sent]
        rfl
      simp only [emit, sent, List.nil_append]
      exact ⟨nd, eq.trans (by rw [same])⟩

def final (anchor : U) (rs : List (Request U)) := Ledger.run (Ledger.init anchor) rs

def publicHeaders (sign : Head.Sign U Sig) (anchor : U) (rs : List (Request U)) :=
  headers sign (Ledger.init anchor) (fun _ ↦ Head.State.empty) rs

def publicFiles (sign : Head.Sign U Sig) (anchor : U) (rs : List (Request U)) (y : U) :=
  (Head.Trace.endpoint sign y anchor rs).files

theorem published (sign : Head.Sign U Sig) (anchor : U) (rs : List (Request U)) :
    ∀ i ∈ (final anchor rs).hist.seen,
      ∃ h ∈ publicHeaders sign anchor rs, h.number = i ∧
        Origin sign (final anchor rs).hist (publicFiles sign anchor rs) h := by
  have m : Mirrors sign (Ledger.init anchor) (fun _ ↦ Head.State.empty) :=
    fun y ↦ ⟨_, Head.Trace.start sign y anchor⟩
  obtain ⟨_, eq⟩ := number_set sign (Ledger.init anchor) (fun _ ↦ Head.State.empty) rs
  change ((publicHeaders sign anchor rs).map Decode.Header.number).toFinset =
    (final anchor rs).hist.seen \ ∅ at eq
  rw [Finset.sdiff_empty] at eq
  intro k hk
  rw [← eq, List.mem_toFinset, List.mem_map] at hk
  obtain ⟨head, mem, hit⟩ := hk
  exact ⟨head, mem, hit, origins m rs head mem⟩

end Proofs.BeeKEM.Variants.C1.Head.LocalName
