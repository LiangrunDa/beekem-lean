module

public import Proofs.BeeKEMVariants.D1.Transport.NamePacket

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName

open Security

variable {U Sig : Type} {g : History U} {sign : Head.Sign U Sig}
  {cert : U → Archive U Sig} {hs : List (Head.Decode.Header U)}
  {h : Head.Decode.Header U} {st : Ledger.State U} {u : U}
  {ps : Archive U Sig} {rs : List Head.Link} {s : View}

theorem expand_older (later : Archive U Sig) (d : DAG)
    (safe : ∀ r ∈ rs, InScope s ps.length r) :
    expand d (archive d (later ++ ps)) rs = expand d (archive d ps) rs := by
  induction later with
  | nil => rfl
  | cons p tail ih =>
    have le : ps.length ≤ (tail ++ ps).length := by simp
    rw [List.cons_append, expand_prior safe le, ih]

theorem Origin.past (ok : Origin sign g cert h) :
    expand g.dag (archive g.dag (cert h.author)) h.refs = g.dag.past h.number := by
  obtain ⟨later, before, eq, _, safe, past⟩ := ok.old
  rw [eq, expand_older later _ safe, past]

theorem Origin.real (ok : Origin sign g cert h) (j : ℕ) (mem : Link.real j ∈ h.refs) :
    j ∈ g.dag.past h.number := by
  obtain ⟨_, _, _, _, safe, _⟩ := ok.old
  exact safe _ mem

theorem Origin.count (ok : Origin sign g cert h) :
    (∀ k, Link.note k ∈ h.refs → k < (cert h.author).length) := by
  obtain ⟨later, before, eq, _, safe, _⟩ := ok.old
  intro k m
  have lt : k < before.length := safe _ m
  rw [eq, List.length_append]
  omega

variable [DecidableEq U]

def expected (st : Ledger.State U) (cert : U → Archive U Sig) : Values U
  | .inl (x, n) =>
      (st.hist.dag.atEvent ((st.index x n).getD 0)).image (address st)
  | .inr (x, n) => (archive st.hist.dag (cert x) n).image (address st)

theorem expected_real (ok : Ledger.Valid st) (cert : U → Archive U Sig)
    {j : ℕ} (known : j ∈ st.hist.seen) :
    expected st cert (.inl (address st j)) =
      (st.hist.dag.atEvent j).image (address st) := by
  have hit : st.index (address st j).1 (address st j).2 = some j :=
    (address_iff ok).mpr ⟨known, rfl⟩
  simp [expected, hit]

theorem gather_expansion (ok : Ledger.Valid st) (cert : U → Archive U Sig) (u : U)
    (safe : ∀ j, Link.real j ∈ rs → j ∈ st.hist.seen) :
    gather (expected st cert) ((links (address st) rs).map (ptr u)) =
    (expand st.hist.dag (archive st.hist.dag (cert u)) rs).image (address st) := by
  induction rs with
  | nil => simp [links, gather, expand]
  | cons r rs ih =>
    have tail := ih fun k hk ↦ safe k (List.mem_cons_of_mem r hk)
    cases r with
    | real j =>
      have same := expected_real ok cert (safe j (List.mem_cons_self ..))
      simp only [links, List.map_cons, link, ptr, gather, same, expand, read, Finset.image_union]
      exact congrArg (fun a ↦ (st.hist.dag.atEvent j).image (address st) ∪ a) tail
    | note k =>
      simp only [links, List.map_cons, link, ptr, gather, expand, read, Finset.image_union]
      exact congrArg (fun a ↦ (archive st.hist.dag (cert u) k).image (address st) ∪ a) tail

theorem Origin.correct (ok : Origin sign st.hist cert h) (valid : Ledger.Valid st) :
    Correct (expected st cert) (Packet.real (Sig := Sig) (header (address st) h)) := by
  have safe := fun j m ↦ st.hist.closed _ ok.known (ok.real j m)
  simp only [Correct, Packet.id, Packet.refs, header, close]
  rw [expected_real valid cert ok.known, address_author, ok.author,
    gather_expansion valid cert _ safe, ok.past, DAG.atEvent, Finset.image_insert]

theorem aux_correct (valid : Ledger.Valid st)
    (signed : Signed sign u (st.hist.inbox u) (cert u))
    (p : Head.Note U Sig) (mem : p ∈ cert u) :
    Correct (expected st cert) (.aux (note (address st) p)) := by
  obtain ⟨_, who, _, _, scope, same⟩ := signed.readback st.hist.dag p mem
  have safe (j : ℕ) (m : Link.real j ∈ p.body) : j ∈ st.hist.seen :=
    st.hist.sub u (scope _ m)
  simp only [Correct, Packet.id, Packet.refs, note, close, who]
  rw [gather_expansion valid cert u safe, ← same]
  rfl

inductive Pool (st : Ledger.State U) (hs : List (Head.Decode.Header U))
    (cert : U → Archive U Sig) : Packet U Sig → Prop
  | main {h : Head.Decode.Header U} (mem : h ∈ hs) :
      Pool st hs cert (.real (header (address st) h))
  | aux {y : U} {p : Head.Note U Sig} (mem : p ∈ cert y) :
      Pool st hs cert (.aux (note (address st) p))

structure Public (sign : Head.Sign U Sig) (st : Ledger.State U)
    (hs : List (Head.Decode.Header U)) (cert : U → Archive U Sig) : Prop where
  valid : Ledger.Valid st
  origins : ∀ h ∈ hs, Origin sign st.hist cert h
  covered : ∀ i ∈ st.hist.seen, ∃ h ∈ hs, h.number = i
  notes : ∀ y, Signed sign y (st.hist.inbox y) (cert y)

theorem Public.correct (ok : Public sign st hs cert) :
    ∀ p, Pool st hs cert p → Correct (expected st cert) p := by
  intro p src
  cases src with
  | main mem => exact (ok.origins _ mem).correct ok.valid
  | aux mem => exact aux_correct ok.valid (ok.notes _) _ mem

theorem Public.order {xs : List (Packet U Sig)} {out : Cache U}
    (ok : Public sign st hs cert) (localOrder : Path (Pool st hs cert) (fun _ ↦ none) xs out) :
    Sound out (expected st cert) := localOrder.sound (sound_empty _) ok.correct

variable {V : Type} [LinearOrder V]

theorem actual (sign : Head.Sign V Sig) (anchor : V) (rs : List (Request V)) :
    Public sign (final anchor rs) (publicHeaders sign anchor rs) (publicFiles sign anchor rs) := by
  have m : Decode.Mirrors sign (Ledger.init anchor) (fun _ ↦ Head.State.empty) :=
    fun y ↦ ⟨_, Head.Trace.start sign y anchor⟩
  refine ⟨Ledger.valid_run (Ledger.valid_init anchor) rs, origins m rs, ?_,
    fun y ↦ (Head.Trace.tracked sign y anchor rs).valid.papers⟩
  intro i hi
  obtain ⟨h, mem, eq, _⟩ := published sign anchor rs i hi
  exact ⟨h, mem, eq⟩

end Proofs.BeeKEM.Variants.C1.Head.LocalName
