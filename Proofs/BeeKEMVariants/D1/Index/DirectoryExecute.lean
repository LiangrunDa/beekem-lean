module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryPhysical
public import Proofs.BeeKEMVariants.D1.Index.DirectorySpace

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Depot

open Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1.Head.LocalName

variable {M : Nat} {Sig : Type} {s : Archive M Sig} {h : Depot M Sig}

structure Loaded (M : Nat) (Sig : Type) where
  state : Depot M Sig
  frames : Nat
  lines : Nat

def load (h : Depot M Sig) : List (Document M Sig) → Loaded M Sig
  | [] => ⟨h,1,0⟩
  | p :: ps =>
    let a := h.register p
    let tail := a.state.load ps
    ⟨tail.state,a.frames+tail.frames+1,a.lines+tail.lines⟩

theorem load_eq (ok : Layout s h) (v : s.Valid) (ps : List (Document M Sig)) :
    let out := h.load ps
    let ref := s.load ps
    Layout ref.state out.state ∧ out.frames = ref.frames ∧
      out.lines ≤ 4*((s.newDocs ps).length + Archive.mentions (s.newDocs ps)) := by
  induction ps generalizing s h with
  | nil => exact ⟨ok,rfl,le_rfl⟩
  | cons p ps ih =>
    have now := register_eq ok v p
    obtain ⟨done,price,lines⟩ := ih now.layout (Archive.register_spec v p).valid
    refine ⟨done,?_,?_⟩
    · simp only [load,Archive.load,now.frames,price]
    have writes := now.lines
    simp only [load,Archive.newDocs]
    unfold Archive.mentions at lines ⊢
    cases flag : (s.register p).added <;>
      simp only [flag,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.sum_cons,
        List.length_cons] at writes ⊢ <;> omega

theorem arbitrary (m : Memory) (f : Nat → Heap) (c : Handle → Option (Record M Sig))
    (ps : List (Document M Sig)) :
    let out := (empty m f c).load ps
    let ref := ((Archive.empty M Sig).load ps).state
    let n := Archive.recordCount ps + Archive.linkCount ps
    Layout ref out.state ∧ ref.Valid ∧ ref.book.people.used ≤ n ∧ ref.book.files ≤ n ∧
      out.frames ≤ 51*Archive.charged ps + 1 ∧ out.lines ≤ 4*n := by
  obtain ⟨done,frames,lines⟩ := load_eq (initial m f c) (Archive.valid_empty M Sig) ps
  obtain ⟨files,people,_,_,charge⟩ := Archive.empty_space ps
  rw [Archive.distinct] at lines
  exact ⟨done,(Archive.census (Archive.valid_empty M Sig) ps).valid,
    people,files,frames.trans_le charge,lines⟩

def dispatch (h : Depot M Sig) (p : Document M Sig) : Delivery M Sig :=
  let reg := h.register p
  let r := reg.state.release reg.slot
  {r with frames := reg.frames+r.frames+1}

theorem dispatch_eq (ok : Layout s h) (v : s.Valid) (p : Document M Sig) :
    Released (s.dispatch p) (h.dispatch p) ∧ (s.dispatch p).state.Valid := by
  have reg := Archive.register_spec v p
  have step := register_eq ok v p
  have release := release_eq step.layout reg.valid (reg.valid.live reg.saved)
  refine ⟨?_,(Archive.release_spec reg.valid reg.saved).valid⟩
  simp only [dispatch,Archive.dispatch,step.slot,step.frames]
  exact ⟨release.layout,release.success,by rw [release.frames]⟩

def applyAll (h : Depot M Sig) : List (Document M Sig) → Option (Depot M Sig) × Nat
  | [] => (some h,1)
  | p :: ps =>
    let step := h.dispatch p
    if step.success then
      let tail := step.state.applyAll ps
      (tail.1,step.frames+tail.2+1)
    else (none,step.frames+1)

theorem applyAll_eq (ok : Layout s h) (v : s.Valid) (ps : List (Document M Sig)) :
    Option.Rel Layout (s.applyAll ps).1 (h.applyAll ps).1 ∧
      (h.applyAll ps).2 = (s.applyAll ps).2 := by
  induction ps generalizing s h with
  | nil => exact ⟨.some ok,rfl⟩
  | cons p ps ih =>
    obtain ⟨step,valid⟩ := dispatch_eq ok v p
    simp only [Archive.applyAll,applyAll,step.success,step.frames]
    split
    · obtain ⟨done,frames⟩ := ih step.layout valid
      exact ⟨done,by rw [frames]⟩
    exact ⟨.none,rfl⟩

theorem path {sign : Hot.Authorize (Fin M) Sig} {x : Fin M}
    {rs : List (Request (Fin M))} {ps : List (Document M Sig)} {out : Cache (Fin M)}
    (steps : Path (Hot.OnWire sign x rs) (fun _ ↦ none) ps out)
    (m : Memory) (f : Nat → Heap) (c : Handle → Option (Record M Sig)) :
    let run := (empty m f c).applyAll ps
    ∃ u h, run.1 = some h ∧ Layout u h ∧ u.Valid ∧ u.cache = out ∧
      run.2 ≤ 54*Archive.charged ps + 1 := by
  obtain ⟨u,result,v,_,_,same,price⟩ :=
    Archive.applyAll_spec steps (Archive.valid_empty M Sig) rfl
      (Archive.origin_empty _) (Archive.onWire_consistent ..)
  obtain ⟨layout,eq⟩ := applyAll_eq (initial m f c) (Archive.valid_empty M Sig) ps
  rw [result] at layout
  cases hit : ((empty m f c).applyAll ps).1 with
  | none =>
    rw [hit] at layout
    cases layout
  | some h =>
    rw [hit] at layout
    cases layout with
    | some l => exact ⟨u,h,hit,l,v,same,eq.trans_le price⟩

end BeeKEMVariants.Dynamic.Directory.Depot
