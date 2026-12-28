module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceAdmission

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space.Archives

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory Delivery

variable {M b : ℕ} {x y : Fin M} {k : Code Word} {pool : Frame M → Prop}
    {s : IndexState M} {d : Store M} {vs ws : List (Frame M)} {v w : Frame M}
    {h : Handle} {a : Directory.Record M Unit}

theorem duplicate (ok : s.Valid) (saved : Identified s pool)
    (made : pool v) (old : (Wire.process s v).added = false) :
    let t := (Wire.process s v).state
    t.book.files = s.book.files ∧ t.book.people.used = s.book.people.used ∧
    t.book.bits = s.book.bits := by
  let a := Wire.identify s (Wire.who v)
  have good : s.Expansion a.state := (Wire.identify_spec ok _).1
  have reg := Archive.register_spec good.valid (Meta.cachePacket v)
  have eq : (Wire.process s v).state = a.state := (reg.duplicate old).1
  have present : s.read (address v) ≠ none := by
    intro none
    have add := (Wire.process_spec ok v).added.mpr none
    rw [old] at add
    contradiction
  dsimp only
  rw [eq]
  refine ⟨(Wire.identify_spec ok (Wire.who v)).2.2.1,?_⟩
  unfold a
  cases hit : Wire.who v with
  | none => exact ⟨rfl,rfl⟩
  | some y =>
    obtain ⟨i,hi⟩ := saved v made present y hit
    have en := Book.enroll_spec ok.book (person y)
    have found : (s.book.enroll (person y)).fresh = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have miss := en.fresh.mp yes
      rw [hi] at miss
      contradiction
    dsimp only [Wire.identify]
    rw [en.number,en.space,found]
    exact ⟨rfl,rfl⟩

def refs (vs : List (Frame M)) := (vs.map fun v ↦ (Meta.cachePacket v).refs.length).sum

theorem growth (x : Fin M) (ok : s.Valid) (unq : Unique pool)
    (saved : Identified s pool) (src : ∀ v ∈ vs, pool v) :
    let paid := fresh s vs
    let t := (extend s vs).book
    t.files ≤ s.book.files + paid.length + refs paid ∧
    t.people.used ≤ s.book.people.used + 2*paid.length + refs paid ∧
    t.bits ≤ s.book.bits + weightBits x paid := by
  induction vs generalizing s with
  | nil => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | cons v vs ih =>
    have step := Wire.process_spec ok v
    have made := src v List.mem_cons_self
    obtain ⟨files,users,bits⟩ := ih step.valid (next ok unq saved made)
      (fun w hw ↦ src w (List.mem_cons_of_mem v hw))
    dsimp only [extend_cons,fresh]
    cases charged : (Wire.process s v).added with
    | false =>
      obtain ⟨fa,ua,ba⟩ := duplicate ok saved made charged
      rw [fa] at files
      rw [ua] at users
      rw [ba] at bits
      exact ⟨files,users,bits⟩
    | true =>
      have fa := step.records
      have ua := step.users
      have ba := step.bits
      have bound := Wire.combined_bits x v
      rw [ite_eq_left charged] at fa ua
      simp only [ite_true,refs,weightBits,List.length_cons,List.map_cons,List.sum_cons]
      unfold refs at files users
      unfold weightBits at bits
      omega

abbrev blank (M : ℕ) := Archive.empty M Unit

def retained (vs : List (Frame M)) := fresh (blank M) vs

theorem keep (unq : Unique pool) (src : ∀ v ∈ vs, pool v) (v : Frame M) :
    v ∈ retained vs ↔ v ∈ vs :=
  ⟨fun h ↦ (subsequence (blank M) vs).subset h,fun h ↦
    present (Archive.valid_empty ..) unq src h (by rfl)⟩

theorem bounds (x : Fin M) (unq : Unique pool) (src : ∀ v ∈ vs, pool v) :
    let paid := retained vs
    let t := (extend (blank M) vs).book
    t.files ≤ paid.length + refs paid ∧
    t.people.used ≤ 2*paid.length + refs paid ∧
    t.bits ≤ weightBits x paid := by
  have start : Identified (blank M) pool := by
    intro _ _ seen
    exact False.elim (seen rfl)
  have r := growth x (Archive.valid_empty M Unit) unq start src
  simpa [retained,blank,Archive.empty,Book.empty,Book.files,Book.bits,Index.empty,Index.bits]
    using r

end BeeKEMVariants.Dynamic.Space.Archives
