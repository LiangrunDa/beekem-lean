module

public import Proofs.BeeKEMVariants.D1.Paths.ResetPatch

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster D1Path

variable {K : Type} {M Q n : ℕ} {q : Fin Q} {g : Variants.C1.History (Fin M)}
  {s : View} {key : ℕ → K} {x creator : Fin M} {w : Version Q M} {f : Frame Q M}
  {input : Input M K} {t : Tables M} {a : Variants.C1.Event (Fin M)}
  {r : Request (Fin M)} {bank : Bank Q M} {db : Book Q M}

def CacheReady (t : Tables M) (bank : Bank Q M) (head : Option ℕ) :=
  match head with
  | none => ∃ n, t.Valid n
  | some i => t.matchesFrame (bank i)

def current (t : Tables M) (f : Frame Q M) (q : Fin Q) (j : ℕ)
    (a : Variants.C1.Event (Fin M)) :=
  D1Path.hot q j f.size f.out.root (D1Pool.read t.byOwner) (D1Pool.read t.byBirth) a

def commit (t : Tables M) (delta : Batch) (j : ℕ) (a : Variants.C1.Event (Fin M)) : Tables M :=
  ⟨applyRows t.byBirth delta,applyRows t.byOwner (bindOne j a).toList⟩

def store (q : Fin Q) (j : ℕ) (a : Variants.C1.Event (Fin M))
    (bank : Bank Q M) (t : Tables M) (input : Input M K) : Tables M :=
  match input.source with
  | none => install t (make q input.read input.births)
  | some i => commit t (current t (bank i) q j a).delta j a

theorem owner_read (t : Tables M) (valid : t.Valid n) (j : ℕ)
    (a : Variants.C1.Event (Fin M)) :
    D1Pool.read (applyRows t.byOwner (bindOne j a).toList) =
      readOne (D1Pool.read t.byOwner) (bindOne j a) := by
  funext y
  rw [(patch_ok valid.2 _).exactRead]
  cases h : bindOne j a with
  | none => rfl
  | some e =>
    obtain ⟨u,val⟩ := e
    by_cases eq : y = u
    · subst y
      simp [readOne]
    simp [List.lookup_cons,readOne,eq,beq_eq_false_iff_ne.mpr eq]

theorem patch_tables (matchFrame : t.matchesFrame f)
    {x' : Fin M} {b : Fin Q} {j : ℕ}
    (new : Coherent x' b g s w (patch q j x a f)) :
    (commit t (current t f q j a).delta j a).matchesFrame (patch q j x a f) := by
  rw [current,(Tables.cached matchFrame j a q).1]
  let z := D1Path.hot q j f.size f.out.root f.addr f.pos a
  have birth := patch_ok matchFrame.1.1 z.delta
  have owner := patch_ok matchFrame.1.2 (bindOne j a).toList
  obtain ⟨_,_,bv⟩ := birth.valid
  obtain ⟨_,_,ov⟩ := owner.valid
  apply new.tables bv ov
  · funext k
    exact (birth.exactRead k).trans (by rw [matchFrame.2.1]; rfl)
  exact (owner_read t matchFrame.1 j a).trans (by rw [matchFrame.2.2]; rfl)

theorem Archive.current_table (ok : Archive x g db bank) (q : Fin Q)
    (permit : Permit g creator r a) (good : input.good g a key)
    (ready : CacheReady t bank input.source) :
    (store q g.rank a bank t input).matchesFrame
      (D1Reset.advance q g.rank x a bank input) := by
  have new := ok.fresh q permit good
  rw [store]
  rw [D1Reset.advance] at new ⊢
  cases origin : input.source with
  | none =>
    rw [origin] at new ready
    obtain ⟨n,valid⟩ := ready
    rw [Input.good,origin] at good
    obtain ⟨off,list,seen⟩ := good
    have no := (no_source db g a.author).mpr off
    have done := publish_spec q input.read no list
    have nd : input.births.Nodup := list.symm ▸ (listAt_spec _).1
    exact (done.install_ok new.fit seen nd valid x).2.2
  | some i =>
    rw [origin] at new ready
    exact patch_tables ready new

theorem owner_length (j : ℕ) (a : Variants.C1.Event (Fin M)) :
    (bindOne j a).toList.length ≤ 1 := by
  cases a <;> simp [bindOne]

theorem commit_cost (valid : t.Valid n) (j : ℕ) (a : Variants.C1.Event (Fin M))
    {delta : Batch} (small : delta.length ≤ 3) :
    let b := D1Pool.run (applyCode delta) t.byBirth
    let o := D1Pool.run (applyCode (bindOne j a).toList) t.byOwner
    b.state = (commit t delta j a).byBirth ∧ o.state = (commit t delta j a).byOwner ∧
    b.reads + o.reads ≤ 16 ∧ b.writes + o.writes ≤ 24 ∧
    b.state.h.cap ≤ max t.byBirth.h.cap (n+3) ∧
    o.state.h.cap ≤ max t.byOwner.h.cap (n+1) := by
  have h := owner_length j a
  have bp := patch_ok valid.1 delta
  have op := patch_ok valid.2 (bindOne j a).toList
  obtain ⟨be,_,br,bw⟩ := bp.program.correct
  obtain ⟨oe,_,orr,ow⟩ := op.program.correct
  refine ⟨be,oe,by omega,by omega,?_,?_⟩
  · rw [be]
    have cap := bp.capacity
    omega
  rw [oe]
  have cap := op.capacity
  omega

end BeeKEMVariants.Dynamic.D1Reset
