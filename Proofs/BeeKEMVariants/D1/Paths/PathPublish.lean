module

public import Proofs.BeeKEMVariants.D1.Paths.PathStage
public import Proofs.BeeKEMVariants.D1.Paths.PathCost
public import Proofs.BeeKEMVariants.D1.Stage.Dispatch

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster

variable {α : Type} {Q M n i j : ℕ} {q : Fin Q} {v w : Version Q M} {c : Change}
  {g : Variants.C1.History (Fin M)} {a : Variants.C1.Event (Fin M)}
  {creator : Fin M} {r : Request (Fin M)} {db : Book Q M}
  {p : Plan (Symbol Q M)} {d : Index Q M} {u : Command M}

def label : Node α → α
  | .leaf x | .fork x _ _ => x

def instruction (entry : ℕ × Node α) : ℕ × α × α :=
  let i := entry.1
  (i,label (branch entry.2 (2*i)),label (branch entry.2 (2*i+1)))

def Plan.instructions (p : Plan α) := p.out.writes.map instruction

theorem Verified.bounds (ok : Verified q n w p) : Limits p (Nat.clog 2 (n+1)) :=
  limits ok.bounded ok.depth ok.width

theorem Verified.schedule (ok : Verified q n w p) :
    p.instructions.map Prod.fst = w.dirty.sort (· ≥ ·) ∧
    p.instructions.length = w.dirty.card := by
  constructor
  · rw [Plan.instructions,List.map_map,ok.exactData.sorted]
    rfl
  rw [Plan.instructions,List.length_map,ok.exactData.size,ok.exactData.count]

theorem Verified.command (ok : Verified q n w p) (x y : Symbol Q M) :
    (i,x,y) ∈ p.instructions ↔ i ∈ w.dirty ∧
      x = label (w.nodes (2*i)) ∧ y = label (w.nodes (2*i+1)) := by
  have aux (j : ℕ) (z : Node (Symbol Q M)) (h : (j,z) ∈ p.out.writes) :
      instruction (j,z) = (j,label (w.nodes (2*j)),label (w.nodes (2*j+1))) := by
    have l : branch z (2*j) = w.nodes (2*j) := ok.children h false
    have r : branch z (2*j+1) = w.nodes (2*j+1) := ok.children h true
    dsimp only [instruction]
    rw [l,r]
  constructor
  · intro inside
    obtain ⟨⟨k,z⟩,mem,eq⟩ := List.mem_map.mp inside
    rw [aux k z mem] at eq
    obtain ⟨rfl,same⟩ := Prod.mk.inj eq
    exact ⟨((ok.exactData.written z).mp mem).1,Prod.mk.inj same.symm⟩
  rintro ⟨dirty,rfl,rfl⟩
  have mem := (ok.exactData.written (i := i) (w.nodes i)).mpr ⟨dirty,rfl⟩
  exact List.mem_map.mpr ⟨_,mem,aux i _ mem⟩

theorem dispatch_spec (q : Fin Q) (cat : Catalog d.state.hist d.book) (hit : d.event u = some a)
    (source : sourceVersion d.book d.state.hist a.author = some v)
    (known : c = action d.state.hist v a) :
    Verified q v.n (d.work q u) (run q d.state.hist.rank v.n (v.nodes 1) c) := by
  obtain ⟨_,_,_,legal⟩ := Index.origin hit
  rw [Index.work,hit]
  exact publish_spec q cat legal source known

theorem label_eq (f : Fin Q → Bool) (q : Fin Q) (z : Node (Symbol Q M)) :
    ref (rename (project M f q) z) = project M f q (label z) := by cases z <;> rfl

theorem offsets (ok : Verified q n (d.work q u) p) (lo : 0 < j) (hi : j < M) :
    d.active q u j = true ↔ ∃ x y, (M-j,x,y) ∈ p.instructions := by
  simp only [Index.active,ite_eq_right (by omega : ¬ (j = 0 ∨ j = M)),
    decide_eq_true_eq,ok.command]
  constructor
  · exact fun h ↦ ⟨_,_,h,rfl,rfl⟩
  rintro ⟨_,_,h,_⟩
  exact h

theorem parent_targets (cat : Catalog d.state.hist d.book) (hit : d.event u = some a)
    (ok : Verified q n (d.work q u) p) {x y : Symbol Q M}
    (item : (i,x,y) ∈ p.instructions) :
    0 < M-i ∧ M-i < M ∧ d.active q u (M-i) = true ∧
      ∀ s, d.target q u (M-i) s = some (project M (d.amend q u) q (if s then y else x)) := by
  obtain ⟨dirty,rfl,rfl⟩ := (ok.command x y).mp item
  have internal := ok.inside dirty
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp internal
  have bound : (d.work q u).n ≤ M :=
    Version.size (g := d.state.hist.publish a) (s := post d.state.hist a) (Index.work_ok cat hit q)
  have h₁ : 0 < M-i := by omega
  have h₂ : M-i < M := by omega
  refine ⟨h₁,h₂,(offsets ok h₁ h₂).mpr ?_,?_⟩
  · rw [show M-(M-i) = i by omega]
    exact ⟨_,_,item⟩
  intro s
  rw [Index.target_parent internal bound dirty,Version.addresses,Function.comp_apply,label_eq]
  cases s <;> rfl

theorem session_target (ok : Verified q n (d.work q u) p) (live : d.live u) :
    d.target q u M false = some (project M (d.amend q u) q (label p.out.root)) ∧
      d.target q u M true = none := by
  refine ⟨?_,Index.target_skip ..⟩
  rw [Index.target_root q live,Version.addresses,Function.comp_apply,label_eq,ok.exactData.root]

theorem publish_time (q : Fin Q) (cat : Catalog g db) (permit : Permit g creator r a)
    (source : sourceVersion db g a.author = some v) (known : c = action g v a) :
    let h := Nat.clog 2 (v.n+1)
    let z := run q g.rank v.n (v.nodes 1) c
    let w := publish db q g a
    z.out.root = w.nodes 1 ∧ z.instructions.map Prod.fst = w.dirty.sort (· ≥ ·) ∧
    z.instructions.length = w.dirty.card ∧ z.probes ≤ 2 ∧ z.down ≤ 2*h ∧
    z.steps ≤ 4+4*h ∧ z.permanent ≤ 2+2*h ∧ z.records ≤ 2+6*h ∧ z.frames ≤ 3+4*h ∧
    ∀ r : Rates, z.cost r ≤ r.base + 2*r.start + 2*h*r.edge + r.leaf + 2*h*r.parent := by
  have ok := publish_spec q cat permit source known
  have b := ok.bounds
  exact ⟨ok.exactData.root,ok.schedule.1,ok.schedule.2,b.starts,b.edges,b.steps,
    b.permanent,b.records,b.frames,b.weighted⟩

end BeeKEMVariants.Dynamic.D1Path
