module

public import Proofs.BeeKEM.Security.VisibleRouteSecret
public import Proofs.BeeKEM.Security.VisibleRouteFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret

open IdealSecret SingleChallenge Agreement
open Wide.Select.Meter (Actor)

section

variable {m n : Nat} {Ω σ : Type} {P : Suite}

def Stable (fill : P.SK) (C : Actor (User m) (Response (User m) P n) σ) (q : Nat) : Prop :=
  ∀ d s, C.Reached d s → d < q → ∀ x, (C.move s).value = .inr (.compromise x) →
    ∀ v : Snapshot (User m) P, lit v = false →
      ∀ (pk : P.PK) (sk : P.SK) (l : Nat), 0 < l → v.held = List.replicate l (pk,sk) →
        (C.resume s (.inl (.snapshot {v with held := List.replicate l (pk,fill)}))).value =
          (C.resume s (.inl (.snapshot v))).value

variable {fill : P.SK} {C : Actor (User m) (Response (User m) P n) σ} {q k : Nat}
    (ok : Stable fill C q) (D : Data (User m) Ω P n) (f : Transform Ω n) (pos : 0 < k)
    (ω : Coins Ω (Bits n))

local notation "G" => Source.game (D.derived f)

include ok pos

private theorem Stable.response (a d : Nat) (s : σ) (st : Backend (User m) Ω P)
    (reach : C.Reached d s) (lt : d < q) (src : D.Sourced st.1.1)
    {r : Request (User m)} (go : (C.move s).value = .inr r) (b : Bool) :
    let y := ((G).call k ω st r (resulting r b)).reply
    (C.resume s (reply fill a d r y)).value = (C.resume s y).value := by
  cases r with
  | compromise x =>
    let v := D.snapshot st.1.1 k x
    change (C.resume s (reply fill a d (.compromise x) (.inl (.snapshot v)))).value =
      (C.resume s (.inl (.snapshot v))).value
    rw [reply]
    split
    · rfl
    rename_i no
    have dark : lit v = false := Bool.eq_false_iff.mpr (fun h ↦ no (.inr h))
    have same := repeated D st.1.1 x src dark
    have cover : Redact.cover fill 0 v.held =
        List.replicate v.held.length (D.initial st.1.1.seed x,fill) := by
      simp only [Redact.cover,List.take_zero,List.drop_zero,List.nil_append]
      rw [show v.held = _ from same,List.map_replicate,List.length_replicate]
    rw [cover]
    exact ok d s reach lt x go v dark _ _ _ (held_pos D st.1.1 x pos) same
  | _ => rfl

variable (w : Nat → Bool) (a : Nat)

private theorem Stable.execute (d j l : Nat) (s : σ) (st : Backend (User m) Ω P)
    (reach : C.Reached d s) (room : d+l ≤ q) (src : D.Sourced st.1.1) :
    (G).execute k ω w j st (adapt fill a d (C.compile l s)) =
      (G).execute k ω w j st (C.compile l s) := by
  induction l generalizing d j s st with
  | zero => rfl
  | succ l ih =>
    rw [Actor.compile]
    cases go : (C.move s).value with
    | inl => rfl
    | inr r =>
      let e := (G).call k ω st r (resulting r (w j))
      have src' : D.Sourced e.state.1.1 := by
        dsimp only [e,resulting]
        rw [(D.derived_step f k ω st r (w j)).1]
        exact (D.call_progress k ω st r _).sourced src
      have eq : (C.resume s (reply fill a d r e.reply)).value = (C.resume s e.reply).value :=
        ok.response D f pos ω a d s st reach (by omega) src go (w j)
      apply congrArg (fun t : Transcript (User m) ↦ t.record r e)
      change (G).execute k ω w (j+r.cost) e.state
        (adapt fill a (d+1) (C.compile l (C.resume s (reply fill a d r e.reply)).value)) = _
      rw [eq]
      exact ih (d+1) (j+r.cost) _ e.state (.after reach go e.reply) (by omega) src'

theorem Stable.run :
    (G).run (player fill a (C.player q)) k w ω = (G).run (C.player q) k w ω :=
  ok.execute D f pos ω w a 0 0 q _ ((G).init k ω).1 (.start ((G).init k ω).2)
    (Nat.zero_add q).le (D.empty_sourced _)

end

open Phase.Private

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

def FlexStable (fill : ∀ z, (P z).SK) (T : Tagged P bits m q σ r) : Prop :=
  ∀ z j ids, Stable (fill z) ((T z j).value ids).value (q z+1)

def RawStable (fill : ∀ z, (P z).SK) (q : Nat → Nat)
    (A : Phase.Private.Original P bits m σ r) : Prop :=
  ∀ z j, Stable (fill z) (A z j).value (q z+1)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret
