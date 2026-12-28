module

public import Proofs.BeeKEM.PPT.Frontier.PolarFlags

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar

open Live Live.Wide Live.Wide.Select Levels Agreement
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private (count flexPlayer)
open Select.Meter (Actor)

theorem blend_reply {M n : Nat} {P : Suite} {I J : Finset Nat}
    (fill : P.SK) (Q k d : Nat) (sub : J ⊆ I) (req : Request (User M))
    (y : Response (User M) P n) :
    let v := Redact.deliver fill (mask (User M) k I) d req y
    (if d ∈ J then v else Copies.reply (fun _ : Neighborhood.Coord M Q ↦ fill) req v) =
      Redact.deliver fill (mask (User M) k J) d req y := by
  dsimp only
  cases req with
  | compromise x =>
    rcases y with (_|_|_|_|_|⟨v⟩) | _
    all_goals try (split <;> rfl)
    by_cases keep : d ∈ J
    · simp only [ite_eq_left keep,Redact.deliver,mask,ite_eq_left (sub keep)]
    simp only [ite_eq_right keep,Redact.deliver,Copies.reply,Copies.reissue,mask,Redact.keys,
      List.map_map]
    rfl
  | _ => split <;> rfl

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

theorem blend_compile (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (I J : Flags r) (z k : Nat) (a : Fin (count r z)) (sub : J z a ⊆ I z a)
    (ids : Wide.Slot (q z) → (P z).PK) (l d : Nat) (s : σ z) :
    Redact.adapt (S.fill z) (mask (User (m z)) k (I z a)) d
      (((ghost S J T z a).value ids).value.compile l (d,s)) =
    Redact.adapt (S.fill z) (mask (User (m z)) k (J z a)) d
      (((T z a).value ids).value.compile l s) := by
  induction l generalizing d s with
  | zero => rfl
  | succ l ih =>
    rw [Actor.compile,Actor.compile]
    cases go : (((T z a).value ids).value.move s).value with
    | inl => simp only [ghost,go,Redact.adapt]
    | inr req =>
      simp only [ghost,go,Redact.adapt]
      congr 1
      funext y
      rw [blend_reply (S.fill z) (q z) k d sub req y]
      exact ih _ _

theorem blend (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (I J : Flags r) (z k : Nat) (a : Fin (count r z)) (sub : J z a ⊆ I z a)
    (ids : Wide.Slot (q z) → (P z).PK) :
    Redact.player (S.fill z) (mask (User (m z)) k (I z a))
      (flexPlayer (ghost S J T) a.val z ids) =
    Redact.player (S.fill z) (mask (User (m z)) k (J z a))
      (flexPlayer T a.val z ids) := by
  simp only [flexPlayer,Actor.tagged,Phase.Private.fix_eq,Actor.select]
  funext y
  exact blend_compile S T I J z k a sub ids (q z+1) 0 ((((T z a).value ids).value.boot y).value)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar
