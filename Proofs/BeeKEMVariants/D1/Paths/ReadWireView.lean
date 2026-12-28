module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireLayout

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}
variable (pk : α → Word) (box : γ → Word)

def shown (msg : Named M α γ) : Named M Word Word :=
  ⟨msg.label,msg.event,represent pk box msg.patch,msg.op⟩

def project (db : Arrays Q M α γ) : Arrays Q M Word Word :=
  ⟨db.nodes.map (Option.map (render pk box)),db.tops.map (Option.map (render pk box))⟩

def archive (s : Site Q M α γ) : Site Q M Word Word :=
  ⟨project pk box s.packets,s.entries⟩

def deviceView (u : Device Q M α β γ) : Device Q M Word β Word :=
  ⟨u.names,archive pk box u.records,u.privateKeys⟩

def station (s : Station Q M α β γ) : Station Q M Word β Word :=
  ⟨s.size,deviceView pk box s.device⟩

theorem get_map {Y Z : Type} (xs : Array (Option Y)) (f : Y → Z) (i : ℕ) :
    get (xs.map (Option.map f)) i = (get xs i).map f := by
  dsimp only [D1Traverse.get]
  rw [Array.getElem?_map]
  cases xs[i]? <;> rfl

theorem load_map (db : Arrays Q M α γ) (i : ℕ) (q : Fin Q) (xs : Patch α γ) :
    project pk box (db.loadOne i q xs) =
      (project pk box db).loadOne i q (represent pk box xs) := by
  induction xs with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨o,v⟩ := head
    change project pk box (db.loadOne i q ((o,v)::rest)) =
      (project pk box db).loadOne i q ((o,render pk box v)::represent pk box rest)
    rw [Arrays.loadOne,Arrays.loadOne]
    dsimp only
    rw [← ih]
    split_ifs <;> simp only [project,Array.map_setIfInBounds,Option.map_some]

theorem archive_commit (s : Site Q M α γ) (q : Fin Q)
    (xs : Patch α γ) (cell : Entry Q M) :
    archive pk box (s.commit q xs cell) =
      (archive pk box s).commit q (represent pk box xs) cell := by
  dsimp only [archive,Site.commit]
  rw [load_map]

noncomputable section

theorem extracted (ok : Origin tr n i q) (length : ℕ) (fallback : Fin Q) :
    let a := (tr.base n).state.hist.event i
    extract (Meta.record tr q a length) (represent pk box (tr.patch q)) =
      some (shown pk box (named tr n i fallback)) := by
  dsimp only
  rw [extract_record ok,named,ok.born,ok.raw]
  rfl

end
end BeeKEMVariants.Dynamic.D1ReadWire
