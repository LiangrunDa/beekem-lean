module

public import Proofs.BeeKEMVariants.D1.Transport.NameSchedule

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName

open Security Boundary

variable {U Sig : Type} [DecidableEq U] {v w : Values U}
  {db out : Cache U} {p : Packet U Sig} {xs : List (Packet U Sig)}
  {pool : Packet U Sig → Prop}

def fill (v : Values U) (p : Packet U Sig) : Values U :=
  Function.update v p.id (close v p.id p.refs)

def replay (xs : List (Packet U Sig)) : Values U :=
  xs.foldl fill (fun _ ↦ ∅)

def Agree (db : Cache U) (v w : Values U) : Prop := ∀ k, Known db k → v k = w k

theorem Agree.fill (old : Agree db v w) (ready : Ready db p) (ok : Correct w p) :
    Agree (store db p) (LocalName.fill v p) w := by
  intro k hit
  by_cases same : k = p.id
  · subst k
    have eq := gather_eq (w := v) (v := w) (rs := p.refs)
      (fun k hk ↦ old k (ready k hk))
    rw [LocalName.fill, Function.update_self, show w p.id = _ from ok]
    unfold close
    rw [eq]
  · rw [LocalName.fill, Function.update_of_ne same]
    apply old
    obtain ⟨rs, got⟩ := hit
    refine ⟨rs, ?_⟩
    unfold store at got
    split at got
    · exact got
    · rwa [Function.update_of_ne same] at got

theorem Path.fill (path : Path pool db xs out) (old : Agree db v w)
    (ok : ∀ p, pool p → Correct w p) :
    Agree out (xs.foldl LocalName.fill v) w := by
  induction path generalizing v with
  | nil => exact old
  | cons src step _ ih =>
    obtain ⟨ready, rfl⟩ := receive_iff.mp step
    exact ih (old.fill ready (ok _ src))

variable {sign : Head.Sign U Sig} {st : Ledger.State U} {cert : U → Archive U Sig}
  {hs : List (Head.Decode.Header U)} {i : ℕ}

theorem Public.read (ok : Public sign st hs cert)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs out)
    (known : i ∈ st.hist.seen) (here : Known out (.inl (address st i))) :
    let id := address st i
    let got := replay xs (.inl id)
    got = (st.hist.dag.atEvent i).image (address st) ∧
      got.erase id = (st.hist.dag.past i).image (address st) := by
  have init : Agree (fun _ ↦ none) (fun _ ↦ ∅) (expected st cert) := by simp [Agree, Known]
  have hit := (path.fill init ok.correct) _ here
  have eq := hit.trans (expected_real ok.valid cert known)
  have fresh : address st i ∉ (st.hist.dag.past i).image (address st) := by
    intro mem
    obtain ⟨j, hj, same⟩ := Finset.mem_image.mp mem
    have h := address_injective ok.valid (st.hist.closed i known hj) known same
    exact st.hist.dag.not_past i (h ▸ hj)
  refine ⟨eq, ?_⟩
  dsimp only [replay]
  rw [eq, DAG.atEvent, Finset.image_insert, Finset.erase_insert fresh]

theorem direct_cost (received : receive db p = some out) :
    (check db p.refs).2 = p.refs.length ∧
      (∀ k, k ≠ p.id → out k = db k) ∧ Known out p.id := by
  obtain ⟨ready, rfl⟩ := receive_iff.mp received
  have eq := (check_cost db p.refs).2 ((check_iff db p.refs).mpr ready)
  refine ⟨eq, ?_, store_known ..⟩
  intro k ne
  unfold store
  split
  · rfl
  · exact Function.update_of_ne ne _ _

variable {V : Type} [LinearOrder V]

theorem local_order (sign : Head.Sign V Sig) (anchor : V) (rs : List (Request V))
    {s : View} {ids : List ℕ}
    (sub : s ⊆ (final anchor rs).hist.seen)
    (closed : (final anchor rs).hist.dag.Closed s)
    (top : Topo (final anchor rs).hist.dag s ids) :
    let st := final anchor rs
    let f := address st
    let pool := Pool st (publicHeaders sign anchor rs) (publicFiles sign anchor rs)
    ∃ xs out, Path pool (fun _ ↦ none) xs out ∧ visible xs = ids.map f ∧
      ∀ i ∈ s, let got := replay xs (.inl (f i))
               got = (st.hist.dag.atEvent i).image f ∧
               got.erase (f i) = (st.hist.dag.past i).image f := by
  have ok := actual sign anchor rs
  obtain ⟨xs, out, path, visits, complete⟩ := ok.schedule sub closed top
  exact ⟨xs, out, path, visits, fun i hi ↦ ok.read path (sub hi) (complete i hi)⟩

theorem any_delivery (sign : Head.Sign V Sig) (anchor : V) (rs : List (Request V))
    {xs : List (Packet V Sig)} {out : Cache V}
    (path : Path (Pool (final anchor rs) (publicHeaders sign anchor rs)
      (publicFiles sign anchor rs)) (fun _ ↦ none) xs out)
    (known : i ∈ (final anchor rs).hist.seen)
    (here : Known out (.inl (address (final anchor rs) i))) :
    let st := final anchor rs
    (replay xs (.inl (address st i))).erase (address st i) =
      (st.hist.dag.past i).image (address st) :=
  ((actual sign anchor rs).read path known here).2

end Proofs.BeeKEM.Variants.C1.Head.LocalName
