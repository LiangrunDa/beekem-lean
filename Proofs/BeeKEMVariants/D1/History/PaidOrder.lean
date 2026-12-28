module

public import Proofs.BeeKEMVariants.D1.History.PaidTrace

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

theorem delta_order (auth : Public sign st hs cert)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db)
    (sent : h ∈ hs) (ready : Ready db (headerPacket (Sig := Sig) st h))
    {ids : List ℕ} (top : Boundary.Topo st.hist.dag (st.hist.dag.past h.number) ids)
    (vis : visible xs = ids.map (address st)) (x : Fin M) :
    Boundary.Topo st.hist.dag (st.hist.dag.atEvent h.number \ st.hist.inbox x)
      ((names (received st x) xs (headerPacket st h)).map (resolve st)) := by
  have inc := delta auth path sent ready x
  refine ⟨inc.exact,inc.unique,?_⟩
  have old := (auth.origins _ sent).known
  have whole := top.push (st.hist.dag.past_closed h.number) (st.hist.dag.not_past h.number)
  let p := headerPacket (Sig := Sig) st h
  have seq : (visible (xs ++ [p])).map (resolve st) = ids ++ [h.number] := by
    have auths : visible (xs ++ [p]) = (ids ++ [h.number]).map (address st) := by
      rw [visible_append,vis,List.map_append]
      rfl
    rw [auths,List.map_map]
    apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
    intro i hi
    have inside : i ∈ st.hist.dag.atEvent h.number := by
      rw [DAG.atEvent,← whole.listed]
      exact List.mem_toFinset.mpr hi
    exact resolve_eq auth.valid (st.hist.dag.event_subset st.hist.closed old inside)
  have sub : (names (received st x) xs p).Sublist (visible (xs ++ [p])) :=
    (List.dedup_sublist _).trans List.filter_sublist
  have order := whole.order
  rw [← seq] at order
  exact order.sublist (sub.map _)

end BeeKEMVariants.Dynamic.D1Paid
end
