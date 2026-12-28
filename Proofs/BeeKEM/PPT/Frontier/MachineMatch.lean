module

public import Proofs.BeeKEM.PPT.Frontier.MachinePlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Machine

open Cslib Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select
open Select.Meter (Actor)
open Phase.Private

section

variable {R τ : Type} {M d : Nat} {a : Program} {V : Actor (User M) R τ}
    {start reply : R → Word} {e : τ → Word} {bound : Nat → Nat}

private theorem enlarge {n n' i : Nat} {s : τ}
    (ok : Limited V start reply n i s) (le : n ≤ n') : Limited V start reply n' i s := by
  induction ok with
  | boot y hy => exact .boot y (hy.trans le)
  | after _ ask y hy ih => exact .after ih ask y (hy.trans le)

private theorem move_eq (live : Acts a.driver V requestCode start reply e d bound)
    {i n : Nat} {s : τ} (ok : Limited V start reply n i s) (hi : i ≤ d) :
    ((policy a M start reply).move (some (n,e s))).value = (V.move s).value := by
  change parse M (a.driver.move (e s)) = _
  rw [live.move i s ok.reached hi,parse_command]

private theorem compile_eq (live : Acts a.driver V requestCode start reply e d bound)
    (le : ∀ n, bound n ≤ capacity a n) (r : Nat) {i n : Nat} {s : τ}
    (ok : Limited V start reply n i s) (room : i + r ≤ d) :
    (policy a M start reply).compile r (some (n,e s)) = V.compile r s := by
  induction r generalizing i n s with
  | zero => rw [Actor.compile,Actor.compile,move_eq live ok (by omega)]
  | succ r ih =>
    rw [Actor.compile,Actor.compile,move_eq live ok (by omega)]
    cases ask : (V.move s).value with
    | inl b => rfl
    | inr req =>
      refine congrArg (Strategy.ask req) (funext fun y ↦ ?_)
      let k := max n (reply y).length
      have past : Limited V start reply k (i+1) (V.resume s y).value :=
        .after (enlarge ok (le_max_left _ _)) ask y (le_max_right _ _)
      have size := (live.size k (i+1) _ past (by omega)).trans (le k)
      have resume : ((policy a M start reply).resume (some (n,e s)) y).value =
          some (k,e (V.resume s y).value) := by
        change store a k (a.driver.resume (e s,reply y)) = _
        rw [live.resume i s ok.reached (by omega) req ask y,store,ite_eq_left size]
      rw [resume]
      exact ih past (by omega)

theorem represents (live : Acts a.driver V requestCode start reply e d bound)
    (le : ∀ n, bound n ≤ capacity a n) :
    (policy a M start reply).player d = V.player d := by
  funext y
  let n := (start y).length
  have ok : Limited V start reply n 0 (V.boot y).value := .boot y le_rfl
  have size := (live.size n 0 _ ok (Nat.zero_le d)).trans (le n)
  have boot : ((policy a M start reply).boot y).value = some (n,e (V.boot y).value) := by
    change store a n (a.driver.boot (start y)) = _
    rw [live.boot,store,ite_eq_left size]
  rw [Actor.player,Actor.player,boot]
  exact compile_eq live le d ok (by omega)

end

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

theorem represents_raw {ch : Channel P bits m} {D : Phase.Private.Original P bits m σ r}
    (std : ∀ z, ch.request z = requestCode) (cl : RawClient ch q D) :
    ∃ a : Program, ∀ i z, rawPlayer q (raw a ch r) i z = rawPlayer q D i z := by
  obtain ⟨driver,bound,time,poly,acts⟩ := cl
  obtain ⟨c,d,le⟩ := polynomiallyBounded_iff_le.mp poly
  let a : Program := ⟨driver,time,c,d⟩
  refine ⟨a,fun i z ↦ ?_⟩
  let t : Fin (Phase.Private.count r z) :=
    ⟨i % Phase.Private.count r z,Nat.mod_lt i (Phase.Private.positive r z)⟩
  obtain ⟨e,live⟩ := acts z t
  rw [std z] at live
  exact represents (a := a) live le

theorem represents_flex {ch : Channel P bits m} {W : Wire P}
    {T : Phase.Private.Tagged P bits m q σ r}
    (std : ∀ z, ch.request z = requestCode) (cl : FlexClient ch W T) :
    ∃ a : Program, ∀ i z, flexPlayer (tagged a ch W q r) i z = flexPlayer T i z := by
  obtain ⟨driver,bound,time,poly,acts⟩ := cl
  obtain ⟨c,d,le⟩ := polynomiallyBounded_iff_le.mp poly
  let a : Program := ⟨driver,time,c,d⟩
  refine ⟨a,fun i z ↦ ?_⟩
  funext ids
  let t : Fin (Phase.Private.count r z) :=
    ⟨i % Phase.Private.count r z,Nat.mod_lt i (Phase.Private.positive r z)⟩
  obtain ⟨e,live⟩ := acts z t ids
  rw [std z] at live
  exact represents (a := a) live le

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Machine
