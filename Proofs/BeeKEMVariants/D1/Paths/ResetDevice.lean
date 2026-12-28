module

public import Proofs.BeeKEMVariants.D1.Paths.ResetStore

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster D1Path

variable {K : Type} {M Q i : ℕ} {q : Fin Q} {g : Variants.C1.History (Fin M)}
  {key : ℕ → K} {x y creator : Fin M} {input : Input M K} {t : Tables M}
  {a : Variants.C1.Event (Fin M)} {r : Request (Fin M)}
  {bank remote : Bank Q M} {db : Book Q M}

structure Header (Q M : ℕ) where
  size : ℕ
  out : Output (Symbol Q M)
  mark : Option ℕ

def Frame.header (f : Frame Q M) : Header Q M := ⟨f.size,f.out,f.mark⟩

structure Emitted (Q M : ℕ) where
  header : Header Q M
  tables : Tables M
  change : Change

def emit (q : Fin Q) (j : ℕ) (x : Fin M) (a : Variants.C1.Event (Fin M))
    (old : ℕ → Header Q M) (t : Tables M) (input : Input M K) : Emitted Q M :=
  match input.source with
  | none =>
    let z := make q input.read input.births
    ⟨⟨z.size,z.work.out,(z.seat x).value⟩,install t z,.keep⟩
  | some i =>
    let f := old i
    let z := hot q j f.size f.out.root (D1Pool.read t.byOwner) (D1Pool.read t.byBirth) a
    ⟨⟨z.size,z.plan.out,localStep f.size z.change a x f.mark⟩,
      commit t z.delta j a,z.change⟩

def receive (q : Fin Q) (j : ℕ) (y : Fin M) (a : Variants.C1.Event (Fin M))
    (old : ℕ → Header Q M) (input : Input M K) (change : Change) : Header Q M :=
  match input.source with
  | none =>
    let z := make q input.read input.births
    ⟨z.size,z.work.out,(z.seat y).value⟩
  | some i =>
    let f := old i
    let z := D1Path.run q j f.size f.out.root change
    ⟨nextSize f.size change,z.out,localStep f.size change a y f.mark⟩

theorem emit_equal (q : Fin Q) (j : ℕ) (x : Fin M) (a : Variants.C1.Event (Fin M))
    (ready : CacheReady t bank input.source) :
    let e := emit q j x a (Frame.header ∘ bank) t input
    e.header = (D1Reset.advance q j x a bank input).header ∧
      e.tables = store q j a bank t input := by
  dsimp only [emit,D1Reset.advance,store]
  cases origin : input.source with
  | none => exact ⟨rfl,rfl⟩
  | some i =>
    rw [origin] at ready
    refine ⟨?_,rfl⟩
    dsimp only [Function.comp_apply,Frame.header,patch]
    rw [(Tables.cached ready j a q).1]

theorem Archive.emit_ok (ok : Archive x g db bank) (q : Fin Q)
    (permit : Permit g creator r a) (good : input.good g a key)
    (ready : CacheReady t bank input.source) :
    let e := emit q g.rank x a (Frame.header ∘ bank) t input
    let f := D1Reset.advance q g.rank x a bank input
    e.header = f.header ∧ e.tables.matchesFrame f ∧
      Coherent x q (g.publish a) (post g a) (publish db q g a) f ∧
      Archive x (g.publish a) (Function.update db g.rank (publish db q g a))
        (Function.update bank g.rank f) := by
  obtain ⟨header,installed⟩ := emit_equal q g.rank x a ready
  exact ⟨header,by rw [installed]; exact ok.current_table q permit good ready,
    ok.fresh q permit good,ok.send q permit good⟩

theorem Archive.chosen (ok : Archive x g db bank) (q : Fin Q)
    (good : input.good g a key) (ready : CacheReady t bank input.source)
    (source : input.source = some i) :
    (emit q g.rank x a (Frame.header ∘ bank) t input).change = action g (db i) a := by
  rw [Input.good,source] at good
  rw [source] at ready
  obtain ⟨mem,eq⟩ := good
  obtain ⟨b,f⟩ := ok i mem
  rw [← eq] at f
  rw [emit,source]
  dsimp only [Function.comp_apply,Frame.header]
  rw [(Tables.cached ready g.rank a q).1]
  exact choose_eq f.fit f.index f.table

theorem Archive.receive_ok (ok : Archive x g db bank) (dest : Archive y g db remote) (q : Fin Q)
    (good : input.good g a key) (ready : CacheReady t bank input.source) :
    let c := (emit q g.rank x a (Frame.header ∘ bank) t input).change
    receive q g.rank y a (Frame.header ∘ remote) input c =
      (D1Reset.advance q g.rank y a remote input).header := by
  dsimp only [receive,D1Reset.advance]
  cases origin : input.source with
  | none => rfl
  | some i =>
    have chosen := ok.chosen q good ready origin
    rw [Input.good,origin] at good
    obtain ⟨mem,eq⟩ := good
    obtain ⟨b,f⟩ := dest i mem
    rw [← eq] at f
    rw [chosen,← choose_eq f.fit f.index f.table]
    dsimp only [Function.comp_apply,Frame.header,patch,hot]
    rw [withSlots_fst]

theorem Archive.remote_ok (ok : Archive x g db bank) (dest : Archive y g db remote)
    (q : Fin Q) (permit : Permit g creator r a) (good : input.good g a key)
    (ready : CacheReady t bank input.source) :
    let c := (emit q g.rank x a (Frame.header ∘ bank) t input).change
    let d := receive q g.rank y a (Frame.header ∘ remote) input c
    let w := publish db q g a
    d.size = w.n ∧ Correct d.out w.nodes (names M q) w.dirty ∧
      d.mark = loc (g.publish a) (post g a) w y ∧
      ((∃ i, d.mark = some i) ↔ Active (g.publish a).dag (g.publish a).event (post g a) y) := by
  have f := dest.fresh q permit good
  have eq := ok.receive_ok dest q good ready
  dsimp only at eq ⊢
  rw [eq]
  exact ⟨f.size,f.output,f.station,f.active⟩

end BeeKEMVariants.Dynamic.D1Reset
