module

public import Proofs.BeeKEM.Retention

@[expose] public section

namespace Proofs.BeeKEM

variable {P : Suite} {U : Type}

def Message.rotator : Message U P → Option U
  | .update y _ _ => some y
  | _ => none

namespace Network

variable [DecidableEq U] {N : Network U P} {K : Keys P} {ops : Nat → Action U P}
  {s : View} {i j k n : Nat} {x u : U} {τ : Tape P}

def rotationsAfter (N : Network U P) (s : View) (x : U) (j : Nat) : View :=
  s.filter fun l ↦ j < l ∧ (N.msg l).rotator = some x

theorem issued_after (N : Network U P) (s : View) (x : U) (j : Nat)
    (sameInit : ∀ l ∈ s, j < l → ¬ (N.msg l).Adds x) :
    (N.issued s x).filter (j + 1 < ·) = (N.rotationsAfter s x j).image Nat.succ := by
  ext n
  cases n with
  | zero => simp [issued]
  | succ l =>
    simp [issued, rotationsAfter]
    by_cases h : l ∈ s ∧ j < l
    · have hn := sameInit _ h.1 h.2
      cases he : N.msg l <;>
        simp_all [personal, Message.fresh, Message.rotator, Message.Adds]
      grind
    · grind

theorem historical_access (hc : N.dag.Closed s) (hh : N.Honest K ops s) (ho : N.Ok K ops s)
    (hi : i ∈ s) (hu : ops i = .update u τ)
    (hx : (N.materialize (N.dag.past i)).Member x) (hb : N.Bound (N.dag.atEvent i) x n) :
    let t := N.historical s i
    t.Valid K ∧ t.secret K = some (K.sk (τ.key (N.materialize (N.dag.past i)).depth)) ∧
      ∃ p, t.key x = some p ∧ N.Origin (N.dag.atEvent i) x p n := by
  have sub := N.dag.event_subset hc hi
  have he : N.historical s i = N.materialize (N.dag.atEvent i) := by
    rw [historical, Finset.inter_eq_right.mpr sub]
  have hw := wellFormed (N := N) (K := K) (ops := ops) (N.dag.event_closed i)
    (fun j hj ↦ hh j (sub hj)) (fun j hj ↦ ho j (sub hj))
  obtain ⟨hroot, hacc⟩ := historical_update hc hh ho hi hu
  obtain ⟨p, hp, _⟩ := hacc x hx
  refine ⟨he.symm ▸ hw.valid, by simp [Tree.secret, hroot], p, hp, ?_⟩
  exact key_origin (K := K) (ops := ops) (N.dag.event_closed i)
    (fun j hj ↦ hh j (sub hj)) hb (he ▸ hp)

theorem cuc (hc : N.dag.Closed s) (hh : N.Honest K ops s) (ho : N.Ok K ops s)
    (hi : i ∈ s) (hu : ops i = .update u τ)
    (hx : (N.materialize (N.dag.past i)).Member x) :
    N.recover s i x (N.wallet K s x .all) =
      some (K.sk (τ.key (N.materialize (N.dag.past i)).depth)) := by
  obtain ⟨hv, hs, p, hp, h⟩ := historical_access hc hh ho hi hu hx (n := 0) (.inl rfl)
  exact (recover_of_mem hv hp (archived_all h (N.dag.event_subset hc hi))).trans hs

theorem full_window_cuc (hc : N.dag.Closed s) (hh : N.Honest K ops s) (ho : N.Ok K ops s)
    (hi : i ∈ s) (hu : ops i = .update u τ) (hx : (N.materialize (N.dag.past i)).Member x)
    (fits : (N.issued s x).card ≤ k) :
    N.recover s i x (N.wallet K s x (.last k)) =
      some (K.sk (τ.key (N.materialize (N.dag.past i)).depth)) := by
  have he : (Retention.last k).keep (N.issued s x) = Retention.all.keep (N.issued s x) :=
    List.take_of_length_le (by simpa using fits)
  simpa only [wallet, archive, he] using cuc hc hh ho hi hu hx

theorem window_cuc (hc : N.dag.Closed s) (hh : N.Honest K ops s) (ho : N.Ok K ops s)
    (hi : i ∈ s) (hu : ops i = .update u τ) (hx : (N.materialize (N.dag.past i)).Member x)
    (hb : N.Bound (N.dag.atEvent i) x n) (recent : ((N.issued s x).filter (n < ·)).card < k) :
    N.recover s i x (N.wallet K s x (.last k)) =
      some (K.sk (τ.key (N.materialize (N.dag.past i)).depth)) := by
  obtain ⟨hv, hs, p, hp, h⟩ := historical_access hc hh ho hi hu hx hb
  exact (recover_of_mem hv hp (archived_last h (N.dag.event_subset hc hi) recent)).trans hs

theorem kappa_cuc (hc : N.dag.Closed s) (hh : N.Honest K ops s) (ho : N.Ok K ops s)
    (hi : i ∈ s) (hu : ops i = .update u τ) (hx : (N.materialize (N.dag.past i)).Member x)
    (hj : j ∈ N.dag.past i) (rot : (N.msg j).Rotates x)
    (sameInit : ∀ l ∈ s, j < l → ¬ (N.msg l).Adds x)
    (recent : (N.rotationsAfter s x j).card < k) :
    N.recover s i x (N.wallet K s x (.last k)) =
      some (K.sk (τ.key (N.materialize (N.dag.past i)).depth)) := by
  refine window_cuc hc hh ho hi hu hx (n := j + 1)
    (.inr ⟨j, Finset.mem_insert_of_mem hj, rfl, rot⟩) ?_
  rw [issued_after N s x j sameInit, Finset.card_image_of_injective _ Nat.succ_injective]
  exact recent

theorem resume (hc : N.dag.Closed s) (hh : N.Honest K ops s) (ho : N.Ok K ops s)
    (hf : N.dag.Fork s) (ha : (N.materialize s).Member u)
    (ok : ((N.materialize s).plan K u τ).Ok) :
    let t := N.materialize s
    t.secret K = none ∧ (t.update K u τ).root = some (τ.key t.depth) ∧
      ∀ y p, t.key y = some p →
        (t.update K u τ).decryptSecret y (K.sk (if y = u then τ.key 0 else p)) =
          some (K.sk (τ.key t.depth)) :=
  ⟨no_secret K hf, Tree.update_correct (wellFormed hc hh ho).valid ha ok⟩

end Network
end Proofs.BeeKEM
