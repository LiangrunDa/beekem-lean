module

public import Proofs.BeeKEMVariants.D1.Protocol.StampWire
public import Proofs.BeeKEMVariants.D1.Protocol.StampLocal

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Stamp

open BeeKEMVariants Security
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M z : ℕ} {q b : Fin Q} {a x : Fin M} {e : Event (Fin M)} {i n : ℕ}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

structure Online (W : Wire P) (b q : Fin Q) (e : Event (Fin M)) (x : Fin M)
    (k : Code Word) (group auth : Word) (out : Work Word) : Prop where
  sent : Broadcast (S := S) tr W b e k group auth out
  author : LocalUpdate tr b e.author (fields tr b e)
  station : Receiver tr q x (tr.idx b).state.hist.rank (fields tr b e)
    (mark tr q x (fields tr b e).name)
  advance : (tr.idx q).plan (tr.cmd q) = .receive x (tr.idx b).state.hist.rank →
    LocalUpdate tr q x (fields tr b e)
  process : ∀ authentic : Meta.Auth M,
    authentic e.author (Meta.signed x (Meta.message tr W b e k group auth)) auth = true →
    let f := fields tr b e
    ∃ result, fromMessage x authentic group k (bits z) out.value f.name (mark tr q x f.name)
        (Home.cache tr q.val x).tally.size ((visits x f).map (Home.rows tr q x)) = some result ∧
      (tr.idx q).plan (tr.cmd q) =
        (if result.isSome then .receive x (tr.idx b).state.hist.rank else .deny) ∧
      Home.cache tr (q.val+1) = result.elim (Home.cache tr q.val)
        fun d ↦ Function.update (Home.cache tr q.val) x (Permit.write (Home.cache tr q.val x) d)

theorem online (pub : tr.Posted b e) (lt : b.val < q.val)
    (cmd : tr.cmd q = .inr (.deliver (fields tr b e).name.1 (fields tr b e).name.2 x))
    {xs : List (Meta.Item M)} {db : Head.LocalName.Cache (Fin M)}
    (path : Head.LocalName.Path (Meta.pool tr q.val) (fun _ ↦ none) xs db)
    {f : D1Paid.Flags} (found : flagsOn tr q x xs db (Meta.causal tr b e) = some f)
    (hot : f.predecessor = true) {group auth : Word} {out : Work Word}
    (frame : Meta.Publication (S := S) tr W b e k group auth out) :
    Online (S := S) tr W b q e x k group auth out := by
  have post := broadcast tr pub frame
  obtain ⟨u,src⟩ := prior tr pub lt
  have full := (predecessor tr src path found).mp hot
  have tok := receiver tr src cmd full (mark_eq tr src x)
  refine ⟨post,posted tr pub,tok,fun hit ↦ arrived tr src hit full,?_⟩
  intro authentic valid
  dsimp only
  rw [fromMessage,post.read x authentic valid,Option.map_some]
  exact ⟨_,rfl,tok.2.2⟩

theorem at_index {j : ℕ} (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = some i)
    (full : Home.Ordinary tr q x i) (group auth : Word)
    {out : Fin Q → Event (Fin M) → Work Word}
    (sent : ∀ {b : Fin Q} {ev : Event (Fin M)}, tr.Posted b ev →
      Meta.Publication (S := S) tr W b ev k group auth (out b ev)) :
    ∃ b u ev, Home.Origin tr q.val i b u ev ∧
      Online (S := S) tr W b q ev x k group auth (out b ev) := by
  obtain ⟨b,u,ev,src,eq⟩ := Home.at_index tr idx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have pub : tr.Posted b ev := Index.event_iff.mpr src.actual
  obtain ⟨xs,db,path,_,ready⟩ := D1Paid.issued_schedule tr pub src.before q.isLt.le
    (Boundary.Topo.sorted _ _)
  have h := D1Paid.issued_flags tr pub src.before q.isLt.le path x
  dsimp only at h
  rw [ite_eq_left ((Head.LocalName.check_iff _ _).mpr ready)] at h
  exact ⟨b,u,ev,src,online tr pub src.before cmd path h
    ((predecessor tr src path h).mpr full) (sent pub)⟩

open Cslib Turing.MultiTapeTM

theorem uniform (p : Frontier.Inputs S W m t r) :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
      ∀ {Q M z : ℕ} {A : Type} (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
        {X : Embedding.Draws S z (Q*(M+1))},
        tr.π = Embedding.primitive S z → tr.lane = Recover.lane S z X →
        let k := padded id (cap z)
        (∀ {b : Fin Q} {ev : Event (Fin M)}, tr.Posted b ev →
          ∀ group auth : Word, Broadcast (S := S) tr W b ev k group auth
            (Meta.submit p tr X b ev k group auth)) ∧
        (∀ {q : Fin Q} {a x : Fin M} {i j : ℕ}, tr.cmd q = .inr (.deliver a j x) →
          (tr.idx q).state.index a j = some i → Home.Ordinary tr q x i →
          ∀ group auth : Word, ∃ b u ev, Home.Origin tr q.val i b u ev ∧
            Online (S := S) tr W b q ev x k group auth
              (Meta.submit p tr X b ev k group auth)) := by
  obtain ⟨cap,time,go⟩ := Meta.uniform p
  refine ⟨cap,time,?_⟩
  intro Q M z A tr X real honest
  obtain ⟨main,_⟩ := go tr real honest
  refine ⟨fun pub group auth ↦ broadcast tr pub (main pub group auth),?_⟩
  intro q a x i j cmd idx full group auth
  exact at_index tr cmd idx full group auth
    (out := fun b ev ↦ Meta.submit p tr X b ev (padded id (cap z)) group auth)
    (fun pub ↦ main pub group auth)

end Proofs.BeeKEM.Variants.C1.Stamp
