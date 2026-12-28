module

public import Proofs.BeeKEM.Security.CommonPackLookup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {n m q h : Nat} {s i : Slot q} {M N : Mask m q}

variable (same : Before s M N) (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (pad : Bits n)
    (j : Slot q) (v : Input P n m q h)

local notation "x" => Prod.fst (Prod.fst (Prod.fst (Input.side v)))
local notation "tm" => Select.rebuild M j x (Input.pool v) (Input.frames v)
local notation "tn" => Select.rebuild N j x (Input.pool v) (Input.frames v)

include same

theorem Before.targets_eq (u : User m) (t : Tree (User m) P) (l : Fin h) :
    targets tm i u t l = targets tn i u t l := by
  rw [targets,targets,same.tab_eq j v (a := spare i l) (by trivial)]

theorem Before.cells_eq (lt : i < s) : cells tm x i = cells tn x i := by
  funext l
  rw [cells,cells,same.tab_eq j v (a := focus i l) lt]

theorem Before.projection (lt : i < s) (ps : List P.PK) (l : Fin h) :
    project M hh i tm ps ((if i = j then v.frames else Select.rest M fill j tm x i) l) =
    project N hh i tn ps ((if i = j then v.frames else Select.rest N fill j tn x i) l) := by
  rw [project,project,same.route_eq hh j v lt]
  split
  · rfl
  · rw [Select.rest,Select.rest,same.2 i lt,same.cells_eq j v lt]
    apply congrArg (label ps)
    apply extract_congr
    intro r mem
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    exact same.tab_eq j v (earlier lt (route_old N hh tn p))

theorem Before.packet_eq (lt : i < s) (u : User m) (t : Tree (User m) P) :
    Select.packet M hh tm i (if i = j then v.frames else Select.rest M fill j tm x i) u t =
    Select.packet N hh tn i (if i = j then v.frames else Select.rest N fill j tn x i) u t := by
  rw [Select.packet,Select.packet,same.tab_eq j v (a := focus i ⟨0,hh⟩) lt]
  congr 3
  funext l
  rw [same.targets_eq j v (i := i)]
  exact same.projection hh fill j v lt _ l

local notation "lm" => Select.render M hh fill j (Input.pool v) x (Input.frames v)
local notation "ln" => Select.render N hh fill j (Input.pool v) x (Input.frames v)

theorem Before.initial :
    (Plain.clip q h lm).initial = (Plain.clip q h ln).initial := by
  funext u
  exact same.tab_eq j v (a := init u) (by trivial)

theorem Before.published (u : User m) {op : Nat} (t : Tree (User m) P)
    (pos : 0 < op) (le : op ≤ s.val) : (lm).patch u op t = (ln).patch u op t :=
  same.packet_eq hh fill j v (prior_slot pos le) u t

theorem Before.patch (u : User m) {op : Nat} (t : Tree (User m) P)
    (pos : 0 < op) (le : op ≤ s.val) :
    (Plain.clip q h lm).patch u op t = (Plain.clip q h ln).patch u op t := by
  simp only [Plain.clip,same.published hh fill j v u t pos le]

theorem Before.grid (lt : i < s) :
    blend g M x v.side.2 j v.keys i = blend g N x v.side.2 j v.keys i := by
  by_cases eq : i = j
  · subst i
    simp only [blend, Function.update_self]
  · rw [blend,blend,Function.update_of_ne eq,Function.update_of_ne eq,
      matrix,matrix,same.2 i lt]

theorem Before.read (p : Public.Root (User m) P) (le : p.op ≤ s.val) :
    Plain.read hh pad (blend g M x v.side.2 j v.keys) p =
    Plain.read hh pad (blend g N x v.side.2 j v.keys) p := by
  rw [Plain.read,Plain.read]
  split
  · rename_i hit
    rw [same.grid g j v (prior_slot hit.1 le)]
  · rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
