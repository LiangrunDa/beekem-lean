module

public import Proofs.BeeKEMVariants.D1.History.PaidReady
public import Proofs.BeeKEMVariants.D1.Protocol.PermitRun

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Paid

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Head.LocalName

variable {Q M i j n k : ℕ} {x : Fin M} {A α β γ Sig : Type}
    {g t : Variants.C1.History (Fin M)} {st ft : Ledger.State (Fin M)}
variable {hs : List (Head.Decode.Header (Fin M))}
    {sign : Head.Sign (Fin M) Sig} {cert : Fin M → Head.Archive (Fin M) Sig}
    {h : Head.Decode.Header (Fin M)} {db : Cache (Fin M)} {xs : List (Packet (Fin M) Sig)}

def missing (seen : Finset (Name (Fin M))) (xs : List (Packet (Fin M) Sig))
    (e : Packet (Fin M) Sig) : Finset (Name (Fin M)) :=
  close (replay xs) e.id e.refs \ seen

theorem gather_strict (auth : Public sign st hs cert)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db)
    (sent : h ∈ hs) (ready : Ready db (headerPacket (Sig := Sig) st h)) :
    gather (replay xs) (headerPacket (Sig := Sig) st h).refs =
      (st.hist.dag.past h.number).image (address st) := by
  have init : Agree (fun _ ↦ none) (fun _ ↦ ∅) (expected st cert) := by simp [Agree,Known]
  have acc := path.fill init auth.correct
  exact (gather_eq (fun a ha ↦ acc a (ready a ha))).trans (strict auth sent)

theorem missing_eq (auth : Public sign st hs cert)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db)
    (sent : h ∈ hs) (ready : Ready db (headerPacket (Sig := Sig) st h)) (x : Fin M) :
    missing (received st x) xs (headerPacket st h) =
      (st.hist.dag.atEvent h.number \ st.hist.inbox x).image (address st) := by
  let g := st.hist
  have sub := g.dag.event_subset g.closed (auth.origins h sent).known
  have same : close (replay xs) (headerPacket (Sig := Sig) st h).id
      (headerPacket (Sig := Sig) st h).refs = (g.dag.atEvent h.number).image (address st) := by
    change insert (address st h.number) (gather (replay xs) _) = _
    rw [gather_strict auth path sent ready,DAG.atEvent,Finset.image_insert]
  rw [missing,same,received]
  ext a
  rw [Finset.mem_sdiff,Finset.mem_image,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,miss⟩
    exact ⟨j,Finset.mem_sdiff.mpr ⟨hj,fun bad ↦ miss ⟨j,bad,rfl⟩⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨inside,fresh⟩ := Finset.mem_sdiff.mp hj
  refine ⟨⟨j,inside,rfl⟩,?_⟩
  rintro ⟨i,got,eq⟩
  exact fresh ((address_injective auth.valid (g.sub x got) (sub inside) eq) ▸ got)

private theorem gather_visible {v : Values (Fin M)} {S : Finset (Name (Fin M))}
    (held : ∀ a, v a ⊆ S) (rs : List (Ptr (Fin M))) : gather v rs ⊆ S := by
  induction rs with
  | nil => exact Finset.empty_subset _
  | cons a rs ih => exact Finset.union_subset (held a) ih

private theorem fold_visible {v : Values (Fin M)} {S : Finset (Name (Fin M))}
    (xs : List (Packet (Fin M) Sig)) (held : ∀ a, v a ⊆ S)
    (extra : ∀ a ∈ visible xs, a ∈ S) :
    ∀ a, xs.foldl fill v a ⊆ S := by
  induction xs generalizing v with
  | nil => exact held
  | cons p xs ih =>
    have tail : ∀ a ∈ visible xs, a ∈ S := by
      intro a ha
      obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp ha
      exact extra _ (List.mem_filterMap.mpr ⟨_,List.mem_cons_of_mem _ he,eq⟩)
    rw [List.foldl_cons]
    refine ih ?_ tail
    intro a
    by_cases eq : a = p.id
    · rw [eq,fill,Function.update_self]
      have hits := gather_visible held p.refs
      cases p with
      | real h =>
        exact Finset.insert_subset (extra h.name
          (List.mem_filterMap.mpr ⟨_,List.mem_cons_self ..,rfl⟩)) hits
      | aux _ => exact hits
    rw [fill,Function.update_of_ne eq]
    exact held _

def names (seen : Finset (Name (Fin M))) (xs : List (Packet (Fin M) Sig))
    (e : Packet (Fin M) Sig) : List (Name (Fin M)) :=
  ((visible (xs ++ [e])).filter fun a ↦ a ∈ missing seen xs e).dedup

theorem names_eq (S : Finset (Name (Fin M))) (xs : List (Packet (Fin M) Sig))
    (e : Packet (Fin M) Sig) : (names S xs e).toFinset = missing S xs e := by
  have held : ∀ a, replay xs a ⊆ (visible xs).toFinset :=
    fold_visible xs (fun _ ↦ Finset.empty_subset _) (fun a ha ↦ List.mem_toFinset.mpr ha)
  have haveRefs := gather_visible held e.refs
  ext a
  simp only [names,List.mem_toFinset,List.mem_dedup,List.mem_filter,decide_eq_true_eq,
    and_iff_right_iff_imp,visible_append,List.mem_append]
  intro ha
  have main := (Finset.mem_sdiff.mp ha).1
  cases e with
  | real h =>
    rcases Finset.mem_insert.mp main with eq | old
    · exact .inr (by simp [visible,message,eq])
    exact .inl (List.mem_toFinset.mp (haveRefs old))
  | aux _ => exact .inl (List.mem_toFinset.mp (haveRefs main))

def resolve (st : Ledger.State (Fin M)) (a : Name (Fin M)) :=
  (st.index a.1 a.2).getD 0

theorem resolve_eq (ok : Ledger.Valid st) (known : i ∈ st.hist.seen) :
    resolve st (address st i) = i := by
  have idx : st.index (address st i).1 (address st i).2 = some i :=
    (address_iff ok).mpr ⟨known,rfl⟩
  rw [resolve,idx]
  rfl

theorem delta (auth : Public sign st hs cert)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db)
    (sent : h ∈ hs) (ready : Ready db (headerPacket (Sig := Sig) st h)) (x : Fin M) :
    Variants.C1.Permit.Delta st.hist x h.number
      ((names (received st x) xs (headerPacket st h)).map (resolve st)) := by
  let fresh := st.hist.dag.atEvent h.number \ st.hist.inbox x
  let ns := names (received st x) xs (headerPacket st h)
  have eq : ns.toFinset = fresh.image (address st) :=
    (names_eq _ _ _).trans (missing_eq auth path sent ready x)
  have sub : fresh ⊆ st.hist.seen :=
    fun _ mem ↦ st.hist.dag.event_subset st.hist.closed (auth.origins _ sent).known
      (Finset.mem_sdiff.mp mem).1
  have entry (a : Name (Fin M)) (mem : a ∈ ns) :
      resolve st a ∈ fresh ∧ address st (resolve st a) = a := by
    have hit : a ∈ fresh.image (address st) := eq ▸ List.mem_toFinset.mpr mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hit
    rw [resolve_eq auth.valid (sub hi)]
    exact ⟨hi,rfl⟩
  constructor
  · have nd : ns.Nodup := List.nodup_dedup _
    exact nd.map_on fun a ha b hb e ↦
      (entry a ha).2.symm.trans ((congrArg _ e).trans (entry b hb).2)
  change (ns.map (resolve st)).toFinset = fresh
  ext i
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (entry a ha).1
  intro hi
  exact ⟨address st i,List.mem_toFinset.mp (eq.symm ▸ Finset.mem_image_of_mem _ hi),
    resolve_eq auth.valid (sub hi)⟩

end BeeKEMVariants.Dynamic.D1Paid
end
