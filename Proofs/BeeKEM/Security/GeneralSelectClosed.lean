module

public import Proofs.BeeKEM.Security.GeneralSelectReady

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {m n q h L : Nat} {hh : 0 < h}
  {M : Mask m q} {x : Draw P m q h} {v : BeeKEM.Sample (User m) P}

def Mask.Views (M : Mask m q) (v : BeeKEM.Sample (User m) P) : Prop :=
  ∀ op ∈ v.seen, ∀ a τ, v.ops op = .update a τ → M.row (Repeated.slot q op) = true →
    let s := v.net.dag.past op
    let t := v.net.materialize s
    (∀ b, b ≠ a → t.Member b →
      (M.initial b = true ∨ Archive.Refreshed v.net s b 0) ∧
      ∀ e ∈ s, (v.net.msg e).Rotates b → (∀ j ∈ s, (v.net.msg j).Rotates b → j ≤ e) →
        M.row (Repeated.slot q e) = true) ∧
    (∀ e ∈ s, ∀ d p, Layer v.net e d p → BelowRoot p t → M.row (Repeated.slot q e) = true)

def Mask.Closed (M : Mask m q) (v : BeeKEM.Sample (User m) P) : Prop :=
  ∀ op ∈ v.seen, ∀ a τ, v.ops op = .update a τ → M.row (Repeated.slot q op) = true →
    let s := v.net.dag.past op
    (∀ b, b ≠ a → (v.net.materialize s).Member b →
      M.initial b = true ∨ Archive.Refreshed v.net s b 0) ∧
    (∀ e ∈ s, v.net.isUpdate e = true → M.row (Repeated.slot q e) = true)

theorem Mask.Closed.views (closed : M.Closed v) : M.Views v := by
  intro op mem a τ sent selected s t
  obtain ⟨peers, marked⟩ := closed op mem a τ sent selected
  constructor
  · intro b ne member
    refine ⟨peers b ne member, ?_⟩
    intro e he rot _
    apply marked e he
    cases eq : v.net.msg e <;> simp [eq, Network.isUpdate, Message.Rotates] at rot ⊢
  · intro e he d p layer _
    apply marked e he
    obtain ⟨u, σ, up, _⟩ := layer.issuer v.honest (v.closed _ mem he)
    rw [Network.isUpdate, (v.honest e (v.closed _ mem he)).2, up]
    rfl

theorem Mask.Views.sources (views : M.Views v) (ok : Origin.Allocated hh x v) :
    M.Sources x v := by
  intro op mem a τ sent selected t j lt p hp
  obtain ⟨personal, internal⟩ := views op mem a τ sent selected
  obtain ⟨src, origin, _⟩ := peer_input v.closed v.honest mem lt hp
  obtain ⟨dst, place, value⟩ := ok.lookup (origin.issued v.closed mem sent lt)
  refine ⟨dst, ok.old_peer mem origin place, ?_, value⟩
  cases src with
  | person b idx =>
    obtain ⟨ne, leaf, cur⟩ := origin
    obtain ⟨first, row⟩ := personal b ne ⟨p, leaf⟩
    obtain rfl := Option.some.inj place
    cases slot : Archive.entry v.net idx with
    | none =>
      rcases first with marked | updated
      · exact marked
      · obtain ⟨_, _, _, _, eq⟩ := updated.after cur
        rw [slot] at eq
        contradiction
    | some e =>
      obtain rfl := Archive.entry_some slot
      obtain ⟨he, add | rot⟩ := issued_succ_iff.mp cur.issued
      · cases eq : v.net.msg e <;>
          simp [eq, Archive.entry, Network.isUpdate, Message.Adds] at slot add
      · exact row e he rot fun i hi up ↦ Nat.le_of_succ_le_succ (cur.latest i hi up)
  | layer e d =>
    simp only [Origin.place] at place
    split at place
    · obtain rfl := Option.some.inj place
      exact internal e origin.1 d p origin.2.1 origin.2.2
    · contradiction
  | spare e d =>
    simp only [Origin.place] at place
    split at place
    · obtain rfl := Option.some.inj place
      rfl
    · contradiction

theorem Mask.Closed.sources (closed : M.Closed v) (ok : Origin.Allocated hh x v) :
    M.Sources x v := closed.views.sources ok

variable (M : Mask m q) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (x : Draw P m q h) (y : Nat → Bits n)
  (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Data.derivedFinal D f B k w (x,y)

theorem passed_of_views (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (views : M.Views (Y)) : Gate.Passed (check M (table x)) (Y) := by
  have ok := allocated_derived hh K e f k x y w B limit room
  exact (views.sources ok).passed ok

theorem passed_of_closed (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (closed : M.Closed (Y)) : Gate.Passed (check M (table x)) (Y) :=
  passed_of_views M hh K e f k x y w B limit room closed.views

end Proofs.BeeKEM.Security.Live.Wide.Select
