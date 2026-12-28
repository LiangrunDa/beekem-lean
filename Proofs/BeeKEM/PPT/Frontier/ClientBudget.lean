module

public import Proofs.BeeKEM.PPT.Frontier.ClientShort

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q r L w : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {H : Book m q L w} {p : Inputs S W m q r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r} {c : Bool}

def Channel.Standard (ch : Channel P bits m) : Prop := ∀ z, ch.request z = requestCode

namespace Server

variable (u : Server)

def session (c d : Nat) : Session replayEncoding encBits := ⟨u.system, u.time, c, d⟩

def protocol (c d : Nat) (audit : Inspector) : Protocol := ⟨audit, u.session c d⟩

structure Budget (bound limit : Nat → Nat) (c d : Nat) : Prop where
  start : ∀ x, (u.system.start x).2.length ≤ limit (replaySize x)
  call : ∀ x (host req : Word), host.length ≤ u.space (replaySize x) →
    req.length ≤ 8 * replaySize x + 30 →
      (u.system.call ((x,host),req)).2.length ≤ limit (replaySize x)
  frame : ∀ x, let n := replaySize x
    2 * u.space n + 1 + (2 * n + bound (limit n) + 8) ≤ capacity replayEncoding c d x

theorem budget {bound : Nat → Nat} (poly : PolynomiallyBounded bound) :
    ∃ limit c d, u.Budget bound limit c d := by
  obtain ⟨a,b,boot⟩ := u.time.start.polyBounded_length.exists_le
  obtain ⟨e,f,call⟩ := u.time.call.polyBounded_length.exists_le
  let limit := fun n ↦ a * (n+1)^b + e * (4*n + 3 + 2*u.space n + (8*n+30) + 1)^f
  have hspace := u.poly
  have hlimit : PolynomiallyBounded limit := by unfold limit; fun_prop
  have total : PolynomiallyBounded
      (fun n ↦ 2 * u.space n + 1 + (2 * n + bound (limit n) + 8)) :=
    (((PolynomiallyBounded.const 2).mul hspace).add (.const 1)).add
      ((((PolynomiallyBounded.const 2).mul .id).add (poly.comp hlimit)).add (.const 8))
  obtain ⟨c,d,room⟩ := polynomiallyBounded_iff_le.mp total
  refine ⟨limit,c,d,?_,?_,fun x ↦ room (replaySize x)⟩
  · intro x
    have le := boot x
    simp only [length_encProd, encBits_apply] at le
    exact (Nat.le_trans (Nat.le_add_left _ _) le).trans (Nat.le_add_right _ _)
  · intro x host req len short
    have le := call ((x,host),req)
    simp only [length_encProd, encBits_apply] at le
    refine (Nat.le_trans (Nat.le_add_left _ _) le).trans (le_trans ?_ (Nat.le_add_left _ _))
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    unfold replaySize at *
    omega

end Server

namespace Ticket

variable (t : Ticket m q r L) (W : Wire P) (ch : Channel P bits m) (flex : Bool)
    (v : t.Scene P bits)

def login :=
  windowInput t.k ∘ ch.initial t.z (toss t.a) (if flex then publicCode W t.z v.tags else [])

variable {t W ch flex v} {hd : HostCode P m} {f : MapKey (P t.z) (bits t.z)}
    {R : Mask (m t.z) (q t.z)} {src : Word} {u : Server} {bound limit : Nat → Nat}
    {coef deg : Nat}

theorem Serves.start_short
    (ok : t.Serves S f v R W (hd.format ch q flex) src u)
    (budget : u.Budget bound limit coef deg) (y)
    (live : ((t.trialGame S f v R).init t.k ()).2 = some y) :
    (t.login W ch flex v y).length ≤ limit (replaySize (t.replay R src)) := by
  have le := budget.start (t.replay R src)
  rw [ok.start, live] at le
  change (pair (encUnary (q t.z + 1)) (t.login W ch flex v y)).length ≤ _ at le
  exact (windowInput_length (q t.z + 1) _).trans le

theorem Serves.reply_short
    (ok : t.Serves S f v R W (hd.format ch q flex) src u)
    (budget : u.Budget bound limit coef deg) (std : ch.Standard)
    {s i log win} (reach : t.reached S f v R s i log win) (le : log.length < q t.z + 1)
    (req : Request (User (m t.z))) (y) (live : (t.serve S f v R s req).reply = some y) :
    (ch.response t.z y).length ≤ limit (replaySize (t.replay R src)) := by
  let r' := shortRequest (q t.z) req
  have short : ((hd.format ch q flex).request t.z r').length ≤ 8 * replaySize (t.replay R src) + 30 := by
    change (ch.request t.z r').length ≤ _
    rw [std]
    exact (shortRequest_length (q t.z) req).trans (by
      have := t.replaySize_lower R src
      omega)
  have time := budget.call _ _ _ (ok.size s i log win reach le.le) short
  rw [ok.call s i log win reach le r'] at time
  dsimp only [r'] at time
  rw [shortRequest_serve reach le.le, live] at time
  change (pair [true] (ch.response t.z y)).length ≤ _ at time
  simp only [pair, frame, length_encProd, encBits_apply] at time
  exact (Nat.le_add_left _ _).trans time

end Ticket

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
