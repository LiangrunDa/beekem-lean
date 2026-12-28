module

public import Proofs.BeeKEMVariants.D1.History.PaidDelta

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
variable {homes : Fin M → Permit.Home (Fin M)}

def gate (x : Fin M) (p : Permit.Packet (Fin M)) (processed : Bool)
    (db : Fin M → Permit.Row) (home : Permit.Home (Fin M))
    (extra : Unit → List (Variants.C1.Event (Fin M)))
    (after : Fin M → Option ℕ) : Option Flags → Option Bool
  | none => none
  | some f =>
    if f.predecessor then some (Permit.accepts x p processed db)
    else if f.paid then
      some (Permit.delayed x p processed true home (extra ()) (after x) (after p.event.author))
    else some false

def evaluate (st : Ledger.State (Fin M)) (homes : Fin M → Permit.Home (Fin M)) (x : Fin M)
    (db : Cache (Fin M)) (xs : List (Packet (Fin M) Sig)) (h : Head.Decode.Header (Fin M)) :=
  let g := st.hist
  let seen := received st x
  let e := headerPacket (Sig := Sig) st h
  gate x (Permit.packet g h.number) (done seen (address st h.number))
    (Permit.expected g homes x) (homes x)
    (fun _ ↦ (names seen xs e).map (g.event ∘ resolve st))
    (Permit.seat g (Permit.merged g x h.number))
    (inspect db seen (localRecords st x xs) xs e)

private theorem gate_value (ok : Permit.Valid st homes) (known : i ∈ st.hist.seen)
    {ids : List ℕ} (new : Permit.Delta st.hist x i ids) :
    let g := st.hist
    gate x (Permit.packet g i) (done (received st x) (address st i))
      (Permit.expected g homes x) (homes x) (fun _ ↦ ids.map g.event)
      (Permit.seat g (Permit.merged g x i)) (some (checks st x i)) =
      some (Policy.ready g.dag g.event g.seen g.inbox i x) := by
  have tracked : done (received st x) (address st i) = decide (i ∈ st.hist.inbox x) := by
    rw [Bool.eq_iff_iff,done_iff ok.control known,decide_eq_true_eq]
  dsimp only [gate,checks]
  by_cases full : st.hist.dag.past i ⊆ st.hist.inbox x
  · rw [decide_eq_true full,ite_eq_left rfl,ok.accepts_eq known full rfl tracked (fun _ _ ↦ rfl)]
  rw [decide_eq_false full,ite_eq_right (by decide : false ≠ true),tracked]
  rw [← Permit.delayed_eq ok.good (ok.fits x) known full new]
  cases h : Policy.paid st.hist.dag st.hist.event (st.hist.inbox x) x i
  · simp [Permit.delayed,Permit.vote]
  rfl

theorem evaluate_eq (auth : Public sign st hs cert) (locs : Located st.hist)
    (ok : Permit.Valid st homes)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db) (sent : h ∈ hs) (x : Fin M) :
    evaluate st homes x db xs h = if (check db (headerPacket (Sig := Sig) st h).refs).1
      then some (Policy.ready st.hist.dag st.hist.event st.hist.seen st.hist.inbox h.number x)
      else none := by
  dsimp only [evaluate]
  rw [inspect_eq auth locs path sent]
  split
  · rename_i full
    have new := delta auth path sent ((check_iff _ _).mp full) x
    have done := gate_value ok (auth.origins _ sent).known new
    simpa only [List.map_map] using done
  rfl

theorem evaluate_known (auth : Public sign st hs cert) (locs : Located st.hist)
    (ok : Permit.Valid st homes)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db)
    (sent : h ∈ hs) (ready : Ready db (headerPacket (Sig := Sig) st h)) (x : Fin M) :
    evaluate st homes x db xs h =
      some (Policy.ready st.hist.dag st.hist.event st.hist.seen st.hist.inbox h.number x) := by
  rw [evaluate_eq auth locs ok path sent,(check_iff _ _).mpr ready,ite_eq_left rfl]

theorem plan (auth : Public sign st hs cert) (locs : Located st.hist)
    (ok : Permit.Valid st homes)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db)
    (sent : h ∈ hs) (ready : Ready db (headerPacket (Sig := Sig) st h)) {u : Fin M}
    (idx : st.index u j = some h.number) (x : Fin M) :
    Ledger.plan st (.deliver u j x) =
      if evaluate st homes x db xs h = some true then .receive x h.number else .deny := by
  rw [evaluate_known auth locs ok path sent ready,Ledger.plan,Ledger.delivery,idx]
  simp only [Option.filter,Option.some.injEq]
  split <;> rfl

end BeeKEMVariants.Dynamic.D1Paid
end
