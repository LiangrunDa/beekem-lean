module

public import Proofs.BeeKEMVariants.D1.Paths.ResetIndex

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster D1Path

variable {K : Type} {M Q i j : ℕ} {q b : Fin Q} {xs : List ℕ} {read : Reader M K}
  {g h : Variants.C1.History (Fin M)} {s : View} {key : ℕ → K}
  {x creator : Fin M} {a : Variants.C1.Event (Fin M)} {r : Request (Fin M)}
  {v w : Version Q M} {db : Book Q M} {z : Result Q M K}

structure Frame (Q M : ℕ) where
  size : ℕ
  out : Output (Symbol Q M)
  mark : Option ℕ
  pos : ℕ → Option ℕ
  addr : Fin M → Option ℕ

def Result.frame (z : Result Q M K) (x : Fin M) : Frame Q M :=
  ⟨z.size,z.work.out,(z.seat x).value,z.pos,z.addr⟩

def Frame.commands (f : Frame Q M) := f.out.writes.map instruction

def patch (q : Fin Q) (j : ℕ) (x : Fin M) (a : Variants.C1.Event (Fin M))
    (old : Frame Q M) : Frame Q M :=
  let hot := D1Path.hot q j old.size old.out.root old.addr old.pos a
  ⟨hot.size,hot.plan.out,localStep old.size hot.change a x old.mark,
    atKey old.pos hot.delta,readOne old.addr (bindOne j a)⟩

structure Coherent (x : Fin M) (q : Fin Q) (g : Variants.C1.History (Fin M)) (s : View)
    (w : Version Q M) (f : Frame Q M) : Prop where
  fit : w.ok (roster g s)
  size : f.size = w.n
  output : Correct f.out w.nodes (names M q) w.dirty
  inside : w.dirty ⊆ parents w.n
  station : f.mark = loc g s w x
  index : D1Recovery.Index (tag Q M) w.n w.nodes f.pos
  table : ∀ y, f.addr y = address g s y

variable {f : Frame Q M}

theorem Rebuilt.frame_ok (ok : Rebuilt q read xs w z) (fit : w.ok (roster g s))
    (seen : Available g s key read) (nd : xs.Nodup) (x : Fin M) :
    Coherent x q g s w (z.frame x) :=
  ⟨fit,ok.size,ok.output,ok.dirty.subset,(ok.station fit seen nd x).1,
    ok.index nd,ok.identity fit seen nd⟩

theorem from_scratch (q : Fin Q) (x : Fin M) (no : sourceVersion db g a.author = none)
    (input : xs = listAt (g.publish a) (post g a))
    (seen : Available (g.publish a) (post g a) key read) :
    Coherent x q (g.publish a) (post g a) (publish db q g a) ((make q read xs).frame x) := by
  have nd : xs.Nodup := input.symm ▸ (listAt_spec _).1
  have fit : (publish db q g a).ok (after g a) := by
    rw [publish,no]
    exact reset_ok
  exact (publish_spec q read no input).frame_ok fit seen nd x

theorem from_single (q : Fin Q) (cat : Catalog g db) (permit : Permit g creator r a)
    (source : sourceVersion db g a.author = some v)
    (old : Coherent x b g (g.inbox a.author) v f) :
    Coherent x q (g.publish a) (post g a) (publish db q g a) (patch q g.rank x a f) := by
  obtain ⟨known,hot⟩ := hot_spec q cat permit source old.table old.index
  dsimp only [patch]
  rw [old.size,old.output.root,old.station]
  exact ⟨publish_ok _ cat permit,hot.size,hot.verified.exactData,hot.verified.inside,
    localStep_spec q cat permit source known x,hot.next,bindOne_spec permit old.table⟩

theorem address_fixed (ext : g.Extends h) (sub : s ⊆ g.seen) (y : Fin M) :
    address h s y = address g s y := by
  have ac : Policy.active h.dag h.event s y = Policy.active g.dag g.event s y := by
    rw [Bool.eq_iff_iff,Policy.active_iff,Policy.active_iff,ext.active sub]
  simp only [address,ac,latest,ext.rows_eq sub]

namespace Coherent

theorem retain (ok : Coherent x q g s w f) (ext : g.Extends h) (sub : s ⊆ g.seen) :
    Coherent x q h s w f := by
  refine ⟨Version.old ok.fit ext sub,ok.size,ok.output,ok.inside,?_,ok.index,?_⟩
  · rw [ok.station,loc,loc,address_fixed ext sub]
  intro y
  rw [ok.table,address_fixed ext sub]

theorem active (ok : Coherent x q g s w f) :
    (∃ i, f.mark = some i) ↔ Active g.dag g.event s x := by
  rw [ok.station]
  exact loc_active ok.fit

theorem root_read (ok : Coherent x q g s w f) (lo : 0 < i) (hi : i < 2*w.n) :
    (seek f.out.root i).here = w.nodes i := by
  rw [ok.output.root,seek_spec ok.fit.wired lo hi]

theorem schedule (ok : Coherent x q g s w f) :
    f.commands.map Prod.fst = w.dirty.sort (· ≥ ·) ∧ f.commands.length = w.dirty.card := by
  constructor
  · rw [Frame.commands,List.map_map,ok.output.sorted]
    rfl
  rw [Frame.commands,List.length_map,ok.output.size,ok.output.count]

theorem command (ok : Coherent x q g s w f) (l r : Symbol Q M) :
    (i,l,r) ∈ f.commands ↔ i ∈ w.dirty ∧
      l = label (w.nodes (2*i)) ∧ r = label (w.nodes (2*i+1)) := by
  have aux (k : ℕ) (y : Node (Symbol Q M)) (hit : (k,y) ∈ f.out.writes) :
      instruction (k,y) = (k,label (w.nodes (2*k)),label (w.nodes (2*k+1))) := by
    have e := (ok.output.stored k y hit).2
    rw [e]
    simp [instruction,branch,Nat.add_mod]
  constructor
  · intro hit
    obtain ⟨⟨k,y⟩,mem,eq⟩ := List.mem_map.mp hit
    rw [aux k y mem] at eq
    obtain ⟨rfl,en⟩ := Prod.mk.inj eq
    exact ⟨((ok.output.written y).mp mem).1,Prod.mk.inj en.symm⟩
  rintro ⟨hi,rfl,rfl⟩
  have hit := (ok.output.written (i := i) (w.nodes i)).mpr ⟨hi,rfl⟩
  exact List.mem_map.mpr ⟨_,hit,aux i _ hit⟩

end Coherent
end BeeKEMVariants.Dynamic.D1Reset
