module

public import Proofs.BeeKEM.Security.GeneralCurrentPeers
public import Proofs.BeeKEM.Security.GeneralSelectLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {m n q h L : Nat} {hh : 0 < h}
  {M : Mask m q} {x : Draw P m q h} {v : BeeKEM.Sample (User m) P}

def Mask.LatestViews (M : Mask m q) (v : BeeKEM.Sample (User m) P) : Prop :=
  ∀ op ∈ v.seen, ∀ a τ, v.ops op = .update a τ → M.row (Repeated.slot q op) = true →
    let s := v.net.dag.past op
    ∀ b, b ≠ a → (v.net.materialize s).Member b →
      (M.initial b = true ∨ Archive.Refreshed v.net s b 0) ∧
      ∀ e, LastUpdate v.net s b e → M.row (Repeated.slot q e) = true

theorem Mask.Views.latest (views : M.Views v) : M.LatestViews v := by
  intro op mem a τ sent marked s b ne member
  obtain ⟨init, row⟩ := (views op mem a τ sent marked).1 b ne member
  exact ⟨init, fun e last ↦ row e last.1 last.2.1 last.2.2⟩

theorem Mask.LatestViews.sources (views : M.LatestViews v) (ok : Origin.Allocated hh x v) :
    M.Sources x v := by
  intro op mem a τ sent selected t j lt p hp
  have live := views op mem a τ sent selected
  obtain ⟨src, origin, latest⟩ := current_peer v.closed v.honest mem hp
  obtain ⟨dst, place, value⟩ := ok.lookup (origin.issued v.closed mem sent lt)
  refine ⟨dst, ok.old_peer mem origin place, ?_, value⟩
  cases src with
  | person b idx =>
    obtain ⟨ne, leaf, cur⟩ := origin
    obtain ⟨first, row⟩ := live b ne ⟨p, leaf⟩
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
      · exact row e ⟨he, rot, fun i hi up ↦ Nat.le_of_succ_le_succ (cur.latest i hi up)⟩
  | layer e d =>
    simp only [Origin.place] at place
    split at place
    · obtain rfl := Option.some.inj place
      obtain ⟨b, ne, member, last⟩ := latest
      exact (live b ne member).2 e last
    · contradiction
  | spare e d =>
    simp only [Origin.place] at place
    split at place
    · obtain rfl := Option.some.inj place
      rfl
    · contradiction

variable (M : Mask m q) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (x : Draw P m q h) (y : Nat → Bits n)
  (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Data.derivedFinal D f B k w (x,y)

theorem passed_of_latest (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (views : M.LatestViews (Y)) : Gate.Passed (check M (table x)) (Y) := by
  have ok := allocated_derived hh K e f k x y w B limit room
  exact (views.sources ok).passed ok

end Proofs.BeeKEM.Security.Live.Wide.Select
