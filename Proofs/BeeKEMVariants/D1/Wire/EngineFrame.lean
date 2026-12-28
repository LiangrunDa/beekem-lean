module

public import Proofs.BeeKEMVariants.D1.Wire.EngineRoute

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

open Birth Heap

variable {Q M i : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} {bank : Bank Q} {e : ℕ → Fin Q}

def jobAt (flags : Fin Q → Bool) (e : ℕ → Fin Q)
    (j : ℕ × Symbol Q M × Symbol Q M) : Job Q :=
  (j.1,locate flags e j.2.1,locate flags e j.2.2)

variable (f : α → Word) (g : γ → Word) (tr : Trace Q M α β γ A)

def interpret (q : Fin Q) (e : ℕ → Fin Q) (root : Node (Symbol Q M))
    (entries : List (ℕ × Symbol Q M × Symbol Q M)) : Input Q :=
  ⟨e (tr.idx q).state.hist.rank,locate tr.flags e (D1Path.label root),
    entries.map (jobAt tr.flags e)⟩

theorem alignment (pub : tr.Posted q a) (slots : Slots tr q a e)
    (loaded : Loaded f g tr q a e bank)
    {root : Node (Symbol Q M)} {es : List (ℕ × Symbol Q M × Symbol Q M)}
    (sorted : es.map Prod.fst = (tr.frame q).dirty.sort (· ≥ ·))
    (head : root = (tr.frame q).nodes 1)
    (sidesAt : ∀ i l r, (i,l,r) ∈ es → i ∈ (tr.frame q).dirty ∧
      l = D1Path.label ((tr.frame q).nodes (2*i)) ∧
      r = D1Path.label ((tr.frame q).nodes (2*i+1))) :
    Aligned bank a.row.isSome (interpret tr q e root es)
      (tr.frame q).dirty (needed f g tr q a) := by
  constructor
  · rw [interpret,List.map_map]
    exact sorted
  · intro j mem
    obtain ⟨⟨i,l,r⟩,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨dirty,rfl,rfl⟩ := sidesAt i l r inside
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp ((frame_cost tr pub).1 dirty)
    exact Prod.ext (pick_eq f g tr pub slots loaded (i := 2*i) (by omega) (by omega))
      (pick_eq f g tr pub slots loaded (i := 2*i+1) (by omega) (by omega))
  intro _
  have pos := tr.positive pub
  rw [head]
  exact pick_eq f g tr pub slots loaded (i := 1) (by decide) (by omega)

theorem path_aligned (pub : tr.Posted q a) (slots : Slots tr q a e)
    (loaded : Loaded f g tr q a e bank)
    {n : ℕ} {p : D1Path.Plan (Symbol Q M)}
    (ok : D1Path.Verified q n (tr.frame q) p) :
    Aligned bank a.row.isSome (interpret tr q e p.out.root p.instructions)
      (tr.frame q).dirty (needed f g tr q a) :=
  alignment f g tr pub slots loaded ok.schedule.1 ok.exactData.root
    (fun _ l r ↦ (ok.command l r).mp)

theorem frame_aligned (pub : tr.Posted q a) (slots : Slots tr q a e)
    (loaded : Loaded f g tr q a e bank)
    {x : Fin M} {h : Variants.C1.History (Fin M)} {s : View} {p : D1Reset.Frame Q M}
    (ok : D1Reset.Coherent x q h s (tr.frame q) p) :
    Aligned bank a.row.isSome (interpret tr q e p.out.root p.commands)
      (tr.frame q).dirty (needed f g tr q a) :=
  alignment f g tr pub slots loaded ok.schedule.1 ok.output.root
    (fun _ l r ↦ (ok.command l r).mp)

noncomputable section

def here (q : Fin Q) (a : Variants.C1.Event (Fin M)) (e : ℕ → Fin Q) :=
  let v := D1Reset.OnTrace.history tr a.author (q.val+1) (tr.idx q).state.hist.rank
  interpret tr q e v.out.root v.commands

theorem here_aligned (pub : tr.Posted q a) (slots : Slots tr q a e)
    (loaded : Loaded f g tr q a e bank) :
    Aligned bank a.row.isSome (here tr q a e) (tr.frame q).dirty (needed f g tr q a) :=
  frame_aligned f g tr pub slots loaded (D1Reset.OnTrace.actual tr a.author pub)

end

end BeeKEMVariants.Dynamic.D1Wire.Engine
