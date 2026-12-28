module

public import Proofs.BeeKEM.PPT.Frontier.ClientBudget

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

variable {D : Suite} {M n : Nat} {τ : Type}

section

variable (V : Actor.Code D M n τ) (d : Nat) (c : Bool)
    (start reply : Phase.Answer (User M) D n → Word) (b : Nat)

def History (i : Nat) (x : Option (Nat × τ)) : Prop :=
  ∀ j s, x = some (j,s) → Limited V start reply b i s

theorem history_boot (y : Phase.Answer (User M) D n) (short : (start y).length ≤ b) :
    History V start reply b 0 ((Guarded.player (Guarded.mode c V d)).boot (some y)).value := by
  intro j s h
  change some (d,(V.boot y).value) = some (j,s) at h
  cases h
  exact .boot y short

theorem history_after {x : Option (Nat × τ)} {i : Nat}
    (prior : History V start reply b i x) (r : Request (User M))
    (asked : ((Guarded.player (Guarded.mode c V d)).move x).value = .inr r)
    (y : Option (Phase.Answer (User M) D n)) (short : ∀ u, y = some u → (reply u).length ≤ b) :
    History V start reply b (i+1) ((Guarded.player (Guarded.mode c V d)).resume x y).value := by
  intro j s h
  rcases x with _ | ⟨k,t⟩
  · contradiction
  cases y with
  | none => contradiction
  | some u =>
    change some (k-1,(V.resume t u).value) = some (j,s) at h
    cases h
    refine .after (prior k t rfl) (req := r) ?_ u (short u rfl)
    cases c
    · exact asked
    · exact Compile.Track.request V (s := (k,t)) asked

theorem history_size {x : Option (Nat × τ)} {i : Nat} (e : τ → Word) (B : Nat)
    (reach : (Guarded.player (Guarded.mode c V d)).Reached i x)
    (seen : History V start reply b i x)
    (le : ∀ s, Limited V start reply b i s → (e s).length ≤ B) :
    (modeState e x).length ≤ 2*d + B + 8 := by
  rcases x with _ | ⟨j,s⟩
  · change 1 ≤ 2*d + B + 8
    omega
  · have len := le s (seen j s rfl)
    have count := (guarded_reached reach j s rfl).1
    rw [mode_some_length]
    omega

end

namespace Ticket

variable (t : Ticket m q r L) (S : Setup P bits) (f : MapKey (P t.z) (bits t.z))
    (v : t.Scene P bits) (R : Mask (m t.z) (q t.z)) (c : Bool) (π : t.PolicyCode P bits σ)

def round (i : Nat) :=
  (Interaction.step (t.trialGame S f v R) (t.runActor c π v) t.k (fun _ ↦ false) ())^[i]
    (Interaction.boot (t.trialGame S f v R) (t.runActor c π v) t.k ())

theorem trial_live : ∃ y, ((t.trialGame S f v R).init t.k ()).2 = some y := ⟨_, rfl⟩

theorem round_next (i : Nat) : t.round S f v R c π (i+1) =
    Interaction.step (t.trialGame S f v R) (t.runActor c π v) t.k (fun _ ↦ false) ()
      (t.round S f v R c π i) :=
  Function.iterate_succ_apply' _ _ _

theorem round_host (i : Nat) : let s := t.round S f v R c π i
    t.reached S f v R s.st s.counter s.log s.autoWin :=
  host_reached _ _ _ _

theorem round_bounds (i : Nat) : let s := t.round S f v R c π i
    s.log.length ≤ i ∧ (t.runActor c π v).Reached s.log.length s.actor :=
  (Interaction.bounds (t.trialGame S f v R) (t.runActor c π v) t.k (fun _ ↦ false) () i).2.2

variable {t S f v R c π} {ch : Channel P bits m} {flex : Bool}
    {hd : HostCode P m} {u : Server} {src : Word}
    {a : Driver} {bound limit : Nat → Nat} {coef deg : Nat} {e : σ t.z → Word}

private theorem Serves.history
    (ok : t.Serves S f v R W (hd.format ch q flex) src u)
    (budget : u.Budget bound limit coef deg) (std : ch.Standard)
    (c : Bool) (π : t.PolicyCode P bits σ) (i : Nat) (hi : i ≤ q t.z + 1) :
    let s := t.round S f v R c π i
    History (π v.tags).value (t.login W ch flex v) (ch.response t.z)
      (limit (replaySize (t.replay R src))) s.log.length s.actor := by
  induction i with
  | zero =>
    obtain ⟨y,live⟩ := t.trial_live S f v R
    change History _ _ _ _ 0
      ((t.runActor c π v).boot ((t.trialGame S f v R).init t.k ()).2).value
    rw [live]
    exact history_boot _ _ _ _ _ _ y (ok.start_short budget y live)
  | succ i ih =>
    have logle := (t.round_bounds S f v R c π i).1
    have reach := t.round_host S f v R c π i
    have prior := ih (Nat.le_of_succ_le hi)
    rw [round_next]
    generalize t.round S f v R c π i = s at *
    cases asked : ((t.runActor c π v).move s.actor).value with
    | inl b =>
      rw [Interaction.step_of_stop _ _ _ _ _ asked]
      exact prior
    | inr req =>
      simp only [Interaction.step, asked, List.length_append, List.length_singleton]
      exact history_after _ _ _ _ _ _ prior req asked _
        (ok.reply_short budget std reach (lt_of_le_of_lt logle hi) req)

theorem Serves.faithful
    (ok : t.Serves S f v R W (hd.format ch q flex) src u) (c : Bool)
    (acts : Acts a (π v.tags).value (ch.request t.z) (t.login W ch flex v) (ch.response t.z)
      e (q t.z + 1) bound) :
    (t.gameTrial S c f π v R W (hd.format ch q flex) (modeState e)).Faithful
      (wrapDriver c a) u.system (t.replay R src) := by
  refine ⟨ok.start, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨y,live⟩ := t.trial_live S f v R
    change (wrapDriver c a).boot ((hd.format ch q flex).ready t.z t.k (toss t.a)
      (publicCode W t.z v.tags) ((t.trialGame S f v R).init t.k ()).2) =
      modeState e ((t.runActor c π v).boot ((t.trialGame S f v R).init t.k ()).2).value
    rw [live]
    exact wrapDriver_boot c _ _ _ y _ (acts.boot y)
  · intro i hi
    rw [ok.count] at hi
    rw [← command_action]
    have trace := t.round_bounds S f v R c π i
    apply wrapDriver_move c (π v.tags).value (q t.z+1) e (ch.request t.z)
    intro j s eq
    exact acts.move _ s (guarded_reached trace.2 j s eq).2 (trace.1.trans hi)
  · rintro _ ⟨i,hi,rfl⟩ req _
    rw [ok.count] at hi
    exact ok.call _ _ _ _ (t.round_host S f v R c π i)
      (lt_of_le_of_lt (t.round_bounds S f v R c π i).1 hi) req
  · rintro _ ⟨i,hi,rfl⟩ req asked
    rw [ok.count] at hi
    have trace := t.round_bounds S f v R c π i
    apply wrapDriver_resume c (π v.tags).value (q t.z+1) e (ch.response t.z) _ _ req asked
    intro j s y eq _ move
    exact acts.resume _ s (guarded_reached trace.2 j s eq).2 (lt_of_le_of_lt trace.1 hi) req move y
  · intro guess
    rw [ok.count]
    exact ok.emit _ _ _ _ (t.round_host S f v R c π (q t.z+1))
      (t.round_bounds S f v R c π (q t.z+1)).1 guess

theorem Serves.fits
    (ok : t.Serves S f v R W (hd.format ch q flex) src u)
    (budget : u.Budget bound limit coef deg) (std : ch.Standard) (c : Bool)
    (acts : Acts a (π v.tags).value (ch.request t.z) (t.login W ch flex v) (ch.response t.z)
      e (q t.z + 1) bound) :
    (t.gameTrial S c f π v R W (hd.format ch q flex) (modeState e)).Fits
      replayEncoding (t.replay R src) coef deg (q t.z + 1) := by
  intro i hi
  have trace := t.round_bounds S f v R c π i
  have len := trace.1.trans hi
  have prior := ok.history budget std c π i hi
  have size := ok.size _ _ _ _ (t.round_host S f v R c π i) len
  have mem := history_size (π v.tags).value (q t.z+1) c _ _ _ e _ trace.2 prior
    (fun s reach ↦ acts.size _ _ s reach len)
  have count := t.replaySize_lower R src
  let s := t.round S f v R c π i
  change (frame (hd.host t.z s.st s.counter s.log s.autoWin, modeState e s.actor)).length ≤ _
  simp only [frame, length_encProd, encBits_apply]
  refine le_trans ?_ (budget.frame (t.replay R src))
  change (hd.host t.z s.st s.counter s.log s.autoWin).length ≤ _ at size
  change (modeState e s.actor).length ≤ _ at mem
  omega

theorem Serves.steps
    (ok : t.Serves S f v R W (hd.format ch q flex) src u)
    (budget : u.Budget bound limit coef deg) (std : ch.Standard) (c : Bool)
    (acts : Acts a (π v.tags).value (ch.request t.z) (t.login W ch flex v) (ch.response t.z)
      e (q t.z + 1) bound) :
    t.ValidSteps S c f π v R W (hd.format ch q flex) (u.session coef deg)
      (wrapDriver c a) src (modeState e) :=
  ⟨ok.count, ok.faithful c acts, ok.fits budget std c acts⟩

end Ticket

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
