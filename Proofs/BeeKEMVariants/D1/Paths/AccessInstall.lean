module

public import Proofs.BeeKEMVariants.D1.Paths.AccessSite

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Traverse
variable {α β γ A : Type} {Q M n i j k : ℕ} {x : Fin M} {q : Fin Q}
  {e : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}

inductive Operation (Q : ℕ) where
  | first (births : List ℕ)
  | revise (origin : Fin Q) (change : Change)

structure Packet (Q M : ℕ) (α γ : Type) where
  id : Fin Q
  event : Variants.C1.Event (Fin M)
  patch : Patch α γ
  op : Operation Q

def Site.reader (s : Site Q M α γ) (id : Fin Q) (a : Variants.C1.Event (Fin M)) :
    D1Reset.Reader M Unit := fun j ↦
  (if j = id.val then a.author
    else ((get s.entries j).map Entry.owner).getD a.author,())

def Site.render (s : Site Q M α γ) (x : Fin M) (id : Fin Q)
    (a : Variants.C1.Event (Fin M)) : Operation Q → Option (D1Reset.Header Q M)
  | .first births => some (Address.resetHeader id x (s.reader id a) births)
  | .revise old c => (s.entry old).map fun r ↦ (Address.advance id a x r.frame c).header

def Site.applyOne (s : Site Q M α γ) (x : Fin M) (p : Packet Q M α γ) : Site Q M α γ :=
  match s.render x p.id p.event p.op with
  | none => s
  | some head => s.commit p.id p.patch ⟨head,p.event.row.isSome,p.event.author⟩

noncomputable section

theorem Stored.commit (ok : Stored tr e n x ids s)
    (unique : Address.Distinct e (insert i ids)) (hdr : D1Reset.Header Q M)
    (same : Address.Same tr.flags e (D1Reset.OnTrace.history tr x n i).header hdr)
    (size : hdr.size = (D1Reset.OnTrace.history tr x n i).header.size) :
    let a := (tr.base n).state.hist.event i
    Stored tr e n x (insert i ids)
      (s.commit (e i) (Recover.messages tr n i) ⟨hdr,a.row.isSome,a.author⟩) := by
  obtain ⟨vld,saved⟩ := Arrays.loadOne_ok ok.valid (e i).isLt.le (e i)
    (Recover.messages tr n i)
  have room : (e i).val < s.entries.size := (e i).isLt.trans_eq ok.headers.symm
  dsimp only [Site.commit]
  refine ⟨by simp [ok.headers],vld,?_,?_⟩
  · dsimp only
    rw [saved]
    exact Address.add ok.covered unique
  intro j mem
  rw [Site.entry]
  dsimp only
  rw [get_write _ _ _ room]
  by_cases eq : j = i
  · subst j
    rw [Function.update_self]
    exact ⟨_,rfl,rfl,same,size,rfl⟩
  have diff : (e j).val ≠ (e i).val :=
    fun h ↦ eq (unique j mem i (Finset.mem_insert_self ..) (Fin.ext h))
  rw [Function.update_of_ne diff]
  exact ok.localAt _ ((Finset.mem_insert.mp mem).resolve_left eq)

theorem Stored.apply (ok : Stored tr e n x ids s)
    (unique : Address.Distinct e (insert i ids)) (op : Operation Q)
    {hdr : D1Reset.Header Q M}
    (render : s.render x (e i) ((tr.base n).state.hist.event i) op = some hdr)
    (same : Address.Same tr.flags e (D1Reset.OnTrace.history tr x n i).header hdr)
    (size : hdr.size = (D1Reset.OnTrace.history tr x n i).header.size) :
    Stored tr e n x (insert i ids)
      (s.applyOne x ⟨e i,(tr.base n).state.hist.event i,Recover.messages tr n i,op⟩) := by
  dsimp only [Site.applyOne]
  rw [render]
  exact ok.commit unique hdr same size

end
end BeeKEMVariants.Dynamic.D1Access
