module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryReady
public import Proofs.BeeKEMVariants.D1.Transport.NameStable

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Archive

open Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1.Head.LocalName

variable {M : Nat} {Sig : Type} {s u : Archive M Sig} {p : Document M Sig}
    {o : Intake M Sig} {pool : Document M Sig → Prop}

def Origin (pool : Document M Sig → Prop) (s : Archive M Sig) : Prop :=
  ∀ {h a}, s.cell h = some a → pool a.packet

def Consistent (pool : Document M Sig → Prop) : Prop :=
  ∀ ⦃p q⦄, pool p → pool q → p.id = q.id → p = q

theorem onWire_consistent (sign : Hot.Authorize (Fin M) Sig) (x : Fin M)
    (rs : List (Request (Fin M))) : Consistent (Hot.OnWire sign x rs) :=
  fun _ _ a b ↦ a.unique b

theorem origin_empty (pool : Document M Sig → Prop) : Origin pool (empty M Sig) :=
  fun e ↦ by contradiction

theorem Registered.origin (r : Registered s p o) (old : Origin pool s) (source : pool p) :
    Origin pool o.state := by
  intro k a hit
  cases eq : o.added
  · rw [(r.duplicate eq).1] at hit
    exact old hit
  by_cases same : k = o.slot
  · rw [same,r.saved,Option.some.injEq] at hit
    rw [← hit,(r.fresh eq).1]
    exact source
  rw [r.old _ same] at hit
  exact old hit

theorem Registered.actual (r : Registered s p o) (old : Origin pool s) (source : pool p)
    (law : Consistent pool) : o.saved.packet = p :=
  law (r.origin old source r.saved) source r.name

theorem release_origin (old : Origin pool s) (h : Handle) :
    Origin pool (s.release h).state := by
  intro k a hit
  have eq := (release_same s h).2.2 k
  rw [hit,Option.map_some] at eq
  obtain ⟨b,stored,same⟩ := Option.map_eq_some_iff.mp eq.symm
  rw [← same]
  exact old stored

def dispatch (s : Archive M Sig) (p : Document M Sig) : Delivery M Sig :=
  let added := s.register p
  let out := added.state.release added.slot
  {out with frames := added.frames + out.frames + 1}

structure Dispatched (pool : Document M Sig → Prop) (s : Archive M Sig) (p : Document M Sig)
    (o : Delivery M Sig) : Prop where
  valid : o.state.Valid
  origin : Origin pool o.state
  extendsBook : s.book.Extends o.state.book
  ready : o.success = true ↔ Ready s.cache p
  meaning : (if o.success then some o.state.cache else none) = receive s.cache p
  cost : o.frames ≤ 53*wireBits p

theorem dispatch_spec (ok : Valid s) (old : Origin pool s) (law : Consistent pool)
    (source : pool p) : Dispatched pool s p (s.dispatch p) := by
  let a := s.register p
  have reg : Registered s p a := register_spec ok p
  have leg := release_spec reg.valid reg.saved
  rw [reg.actual old source law] at leg
  have pass := leg.ready
  have eq := leg.meaning
  rw [reg.cache] at pass eq
  refine ⟨leg.valid, release_origin (reg.origin old source) _,?_,pass,eq,?_⟩
  · change s.book.Extends (a.state.release a.slot).state.book
    rw [(release_same ..).1]
    exact reg.grows
  have front := reg.charge
  have endstep := leg.cost
  have count := refs_le p
  change a.frames + (a.state.release a.slot).frames + 1 ≤ _
  omega

def applyAll (s : Archive M Sig) : List (Document M Sig) → Option (Archive M Sig) × Nat
  | [] => (some s,1)
  | p :: ps =>
    let step := dispatch s p
    if step.success then
      let tail := applyAll step.state ps
      (tail.1,step.frames+tail.2+1)
    else (none,step.frames+1)

variable {db out : Cache (Fin M)} {ps : List (Document M Sig)}

theorem applyAll_spec (path : Path pool db ps out) (ok : Valid s) (same : s.cache = db)
    (old : Origin pool s) (law : Consistent pool) :
    ∃ u, (s.applyAll ps).1 = some u ∧ u.Valid ∧ Origin pool u ∧ s.book.Extends u.book ∧
      u.cache = out ∧ (s.applyAll ps).2 ≤ 54*(ps.map wireBits).sum + 1 := by
  induction path generalizing s with
  | nil => exact ⟨s,rfl,ok,old,.id _,same,le_rfl⟩
  | @cons db mid out p ps source step _ ih =>
    have first := dispatch_spec ok old law source
    have eq := first.meaning
    rw [same,step] at eq
    have pass : (s.dispatch p).success = true := by
      split at eq
      · assumption
      contradiction
    rw [ite_eq_left pass,Option.some.injEq] at eq
    obtain ⟨u,finish,valid,origin,grow,last,cost⟩ := ih first.valid eq first.origin
    simp only [applyAll,pass,ite_true,List.map_cons,List.sum_cons]
    refine ⟨u,finish,valid,origin,first.extendsBook.trans grow,last,?_⟩
    have one := first.cost
    have count := refs_le p
    omega

end BeeKEMVariants.Dynamic.Directory.Archive
