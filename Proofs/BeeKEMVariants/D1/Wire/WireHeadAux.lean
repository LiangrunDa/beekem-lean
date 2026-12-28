module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadMessage
public import Proofs.BeeKEMVariants.D1.Transport.NameMeaning

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open PPT Stage

variable {Q M i : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} (tr : Trace Q M α β γ A)

def cachePacket (v : Frame (Fin M)) : Head.LocalName.Packet (Fin M) Unit :=
  let h := v.info.header
  match v.info.kind with
  | .inl _ => .aux ⟨h.name.1,h.name.2,h.refs,()⟩
  | .inr _ => .real h

theorem named_past (pub : tr.Posted q a) :
    let st := (tr.idx q).state
    let cert := fun u ↦ (station tr q u).files
    let h := causal tr q a
    Head.LocalName.gather (Head.LocalName.expected st cert)
      (h.refs.map (Head.LocalName.ptr h.name.1)) =
        (st.hist.inbox a.author).image (Head.LocalName.address st) := by
  have safe (j : ℕ) (mem : Head.Link.real j ∈ (station tr q a.author).top.wire) :
      j ∈ (tr.idx q).state.hist.seen :=
    (tr.idx q).state.hist.sub a.author
      (Head.Decode.wire_safe (tracked tr q a.author).valid _ mem)
  dsimp only
  rw [author_count tr pub,prior_links,
    Head.LocalName.gather_expansion (tr.certified q).valid _ _ safe]
  exact congrArg (fun s : View ↦ s.image (Head.LocalName.address (tr.idx q).state))
    (tracked tr q a.author).valid.exactView

def attach (s : Ledger.State (Fin M)) (p : Head.Note (Fin M) Unit)
    (group auth : Word) : Frame (Fin M) :=
  let rs := Head.LocalName.links (Head.LocalName.address s) p.body
  ⟨group,⟨⟨(p.signer,p.seq),rs⟩,.inl ()⟩,[],auth⟩

variable (s : Ledger.State (Fin M)) (p : Head.Note (Fin M) Unit) (group auth : Word)
    (anchor : Fin M)

theorem cache_attach :
    cachePacket (attach s p group auth) =
      .aux (Head.LocalName.note (Head.LocalName.address s) p) := rfl

theorem checked_attach :
    checked anchor (encode anchor (attach s p group auth)) = some (attach s p group auth) :=
  (checked_iff ..).mpr ⟨rfl,rfl⟩

theorem verify_attach (authentic : Fin M → Word → Word → Bool) :
    verify anchor authentic (encode anchor (attach s p group auth)) = some (attach s p group auth)
      ↔ authentic p.signer (signed anchor (attach s p group auth)) auth = true := by
  rw [verify_iff]
  exact and_iff_right ⟨rfl,rfl⟩

theorem length_attach :
    (encode anchor (attach s p group auth)).length = contextBits group auth +
      metadataBits anchor (attach s p group auth).info := by
  rw [length_exact]
  rfl

theorem bound_attach :
    (encode anchor (attach s p group auth)).length ≤ contextBits group auth +
      (5 + 3*p.body.length)*indexBits anchor (attach s p group auth).info := by
  rw [length_attach]
  apply Nat.add_le_add_left
  have h := attachment_bound anchor (attach s p group auth).info.header
  dsimp only [attach] at h ⊢
  rw [Head.LocalName.length_links] at h
  exact h

theorem drive_snoc (y : Fin M) (u : Head.State (Fin M) Unit) (rs : List (Request (Fin M)))
    (r : Request (Fin M)) :
    Head.Trace.drive (token M) y s u (rs ++ [r]) =
      Head.Trace.advance (token M) y (Ledger.run s rs) r (Head.Trace.drive (token M) y s u rs) := by
  induction rs generalizing s u with
  | nil => rfl
  | cons x xs ih => exact ih (Ledger.step s x) (Head.Trace.advance (token M) y s x u)

def afterStation (q : Fin Q) (y : Fin M) :=
  Head.Trace.endpoint (token M) y tr.anchor (requests tr (q.val+1))

theorem step_station {r : Request (Fin M)} (cmd : tr.cmd q = .inr r) (y : Fin M) :
    afterStation tr q y =
      Head.Trace.advance (token M) y (tr.idx q).state r (station tr q y) := by
  rw [afterStation,Head.Trace.endpoint,requests,dite_eq_left q.isLt,cmd]
  dsimp only
  rw [drive_snoc,requests_run tr _ q.isLt.le,← tr.old]
  rfl

theorem quiet (q : Fin Q) (y : Fin M)
    (other : ∀ i, (tr.idx q).plan (tr.cmd q) ≠ .receive y i) :
    (afterStation tr q y).files = (station tr q y).files := by
  cases cmd : tr.cmd q with
  | inl _ =>
    rw [afterStation,requests,dite_eq_left q.isLt,cmd]
    dsimp only
    rw [List.append_nil]
    rfl
  | inr r =>
    rw [step_station tr cmd]
    rw [cmd] at other
    change ∀ i, Ledger.plan (tr.idx q).state r ≠ .receive y i at other
    cases h : Ledger.plan (tr.idx q).state r with
    | publish _ => exact (Head.Trace.published h _ _ _).1
    | receive x i =>
      have ne : y ≠ x := by
        intro eq
        exact other i (eq.symm ▸ h)
      simp [Head.Trace.advance,Head.Trace.touch,h,ne]
    | _ => simp [Head.Trace.advance,Head.Trace.touch,h]

variable {y : Fin M}

def missing (q : Fin Q) (y : Fin M) (i : ℕ) :=
  let h := (tr.idx q).state.hist
  Head.debt h (h.inbox y) i

def issued (q : Fin Q) (y : Fin M) (rs : List Head.Link) :=
  Head.signBody (token M) y (station tr q y).files rs

theorem received (got : (tr.idx q).plan (tr.cmd q) = .receive y i) :
    let new := (afterStation tr q y).files
    let old := (station tr q y).files
    new = old ∨
      ∃ rs : List Head.Link, 3 ≤ rs.length ∧ rs.length ≤ missing tr q y i + 4 ∧
        new = issued tr q y rs :: old := by
  dsimp only
  cases cmd : tr.cmd q with
  | inl _ => simp [cmd,Stage.Index.plan] at got
  | inr r =>
    rw [cmd] at got
    rw [step_station tr cmd]
    exact (tracked tr q y).received (r := r) got

theorem receipt_bound (got : (tr.idx q).plan (tr.cmd q) = .receive y i)
    (group auth : Word) :
    let new := (afterStation tr q y).files
    let old := (station tr q y).files
    new = old ∨
      ∃ rs : List Head.Link, new = issued tr q y rs :: old ∧
        let v := attach (tr.idx q).state (issued tr q y rs) group auth
        (encode tr.anchor v).length ≤ contextBits group auth +
          (17 + 3*missing tr q y i)*indexBits tr.anchor v.info := by
  rcases received tr got with same | ⟨rs,_,bound,eq⟩
  · exact .inl same
  refine .inr ⟨rs,eq,?_⟩
  apply (bound_attach _ _ _ _ _).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  change 5 + 3*rs.length ≤ 17 + 3*missing tr q y i
  omega

theorem ordinary_bound (got : (tr.idx q).plan (tr.cmd q) = .receive y i)
    (ready : (tr.idx q).state.hist.dag.past i ⊆ (tr.idx q).state.hist.inbox y)
    (group auth : Word) :
    let new := (afterStation tr q y).files
    let old := (station tr q y).files
    new = old ∨
      ∃ rs : List Head.Link, new = issued tr q y rs :: old ∧
        let v := attach (tr.idx q).state (issued tr q y rs) group auth
        (encode tr.anchor v).length ≤ contextBits group auth + 17*indexBits tr.anchor v.info := by
  have zero : missing tr q y i = 0 := by
    simp only [missing,Head.debt,Finset.card_eq_zero,Finset.sdiff_eq_empty_iff_subset]
    exact ready
  simpa only [zero,Nat.mul_zero,Nat.add_zero] using receipt_bound tr got group auth

end BeeKEMVariants.Dynamic.D1Wire.Meta
