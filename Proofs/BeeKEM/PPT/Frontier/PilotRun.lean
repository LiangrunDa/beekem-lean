module

public import Proofs.BeeKEM.PPT.Frontier.PilotTrial

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Lottery.AddressSampler (rank)
open Training (Draws side sit)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q

private def attempt (p : Inputs S W m q r) (f : Cell × ProfileCode → Word)
    (x : Point) : Bool × Word :=
  let z := x.1.1.1.1
  let i := x.1.2
  let src := p.reserve.read (z,ofBits x.2.2.1)
  let args := x.2.2.2
  let w := replaceCode (m z) args.1 args.2.1 args.2.2 src
  let a : Cell := ((x.1,0),(i,x.2.1),Training.view true (H z) i w)
  (uniqueNames w,f (a,Training.empty (m z) (q z)))

private theorem attempt_time (p : Inputs S W m q r) {f : Cell × ProfileCode → Word}
    (time : ComputableInPolyTime f (encProd cellEnc profileEncoding) encBits) :
    ComputableInPolyTime (attempt p f) pointEnc (encProd encBool encBits) := by
  let tail := encProd encBool (encProd encBits (encProd encBits (encProd encBits encBits)))
  have a := ComputableInPolyTime.fst cardEncoding tail
  have y := ComputableInPolyTime.snd cardEncoding tail
  have z := a.fst'.fst'.fst'
  have M := p.size.members.comp z
  have Q := p.size.queries.comp z
  have src := p.reserve.time.comp (z.prod (bitsToNat.comp y.snd'.fst'))
  have args := y.snd'.snd'
  have w := replaceCode_time M args.fst' args.snd'.fst' args.snd'.snd' src
  have v := Training.view_time true (p.size.height.comp z) a.snd' w
  have cell := (a.prod (.const (encOut := encUnary) 0)).prod ((a.snd'.prod y.fst').prod v)
  have init := Moving.startTable_time Q
    (bitTab_time (f := fun _ _ ↦ false) (unary_add' M (.const 1)) (.const false))
  exact (uniqueNames_time.comp w).prod (time.comp (cell.prod init))

private theorem attempt_value (p : Inputs S W m q r) (f : Cell × ProfileCode → Word)
    (t : Seat m q r) (bit : Bool) (j : Draws S m q t.z)
    (ids : Wide.Slot (q t.z) → (P t.z).PK) (pk : User (m t.z) → (P t.z).PK)
    (sk : User (m t.z) → (P t.z).SK) :
    let w := implant ids pk sk (side S m q t.z j)
    attempt p f (card t,bit,List.ofFn ((rank _).symm j),publicCode W t.z ids,
        publicCode W t.z pk,arr fun u ↦ message S t.z (sk u)) =
      (uniqueNames (p.reserve.code t.z w),
        f (Layers.address (L := fun _ ↦ 1) (sit t bit) 0
          (Training.view true (H t.z) t.i.val (p.reserve.code t.z w)),
          profileCode (Training.blank (m t.z) (q t.z)))) := by
  have src : p.reserve.read (t.z,j.val) = p.reserve.code t.z (side S m q t.z j) :=
    p.reserve.value t.z (j.cast (Training.width_pow S m q t.z))
  simp only [attempt, card, rank_word, Equiv.apply_symm_apply, src, replaceCode_value,
    Training.empty_eq]
  rfl

theorem runs (b : Boxes p) (client : FlexClient (channel S W m) W T) :
    Nonempty (Runs S W T) := by
  obtain ⟨f,time,val⟩ := Training.flex_run b client.control
  refine ⟨attempt p f, attempt_time p time, ?_⟩
  intro t bit j ids pk sk
  let w := implant ids pk sk (side S m q t.z j)
  dsimp only
  rw [attempt_value]
  refine ⟨uniqueNames_iff p t.z w, ?_⟩
  obtain ⟨vs,us,eq⟩ := Training.flex_view p t.z t.i w
  dsimp only
  rw [eq]
  have seen := val (sit t bit) (Training.pool w.1.1.1) w (Derived.tags w.1.1.1 t.i)
    vs us (Training.blank (m t.z) (q t.z))
  refine seen.trans ?_
  dsimp only [sit]
  erw [Function.update_eq_self]
  exact congrArg (reportCode (q t.z))
    (Training.stage (Varying.positive q t.z) (flavor S true t.z) (S.fill t.z) t.k
      (Phase.Private.flexPlayer T t.a.val t.z) (S.pad t.z) t.i t.i bit w vs (S.enc t.z ∘ us))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot
