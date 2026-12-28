module

public import Proofs.BeeKEM.Security.VisibleRouteSecret
public import Proofs.BeeKEM.Security.VisibleRouteFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret

open Agreement IdealSecret SingleChallenge

variable {m n : Nat} {Ω : Type} {P : Suite}
    (fill : P.SK) (a : Nat) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

local notation "G" => Source.game (D.derived f)

theorem simulate (d j : Nat) (st : Backend (User m) Ω P)
    (s : Strategy (User m) (Response (User m) P n)) (src : D.Sourced st.1.1) :
    let hello := (Sum.inl (.ready (D.initial st.1.1.seed)) : Response (User m) P n)
    let left := Prefix.cap a d (Redact.extend fill k hello st.1.1.project s)
    (G).execute k ω w j st left = (G).execute k ω w j st (adapt fill a d s) := by
  induction s generalizing j st d with
  | stop => rfl
  | ask r next ih =>
    let ans := (G).call k ω st r (resulting r (w j))
    have step : D.Progress st.1.1 ans.state.1.1 := by
      dsimp only [ans,resulting]
      rw [(D.derived_step f k ω st r (w j)).1]
      exact D.call_progress k ω st r _
    have eq := one (a := a) (d := d) (k := k) fill D f ω st r (w j) src
    have saved := Veil.call D f k ω st r (w j) src
    have tail := ih (reply fill a d r ans.reply) (d+1) (j+r.cost) ans.state (step.sourced src)
    dsimp only at tail
    rw [step.seed] at tail
    dsimp only [ans,resulting] at eq saved tail
    dsimp only [Redact.extend,Prefix.cap,adapt,Game.execute,resulting]
    rw [record,saved,eq,tail]

theorem actual (A : Veil.Player (User m) P n) :
    (G).run (Prefix.limit a (Redact.overlay fill k A)) k w ω =
      (G).run (player fill a A) k w ω :=
  simulate fill a D f k ω w 0 0 ((G).init k ω).1
    (A ((G).init k ω).2) (D.empty_sourced _)

theorem score (A : Veil.Player (User m) P n) (b : Bool) :
    Game.Accept k b ((G).run (Prefix.run a (Redact.overlay fill k A)) k w ω) ↔
      Game.Accept k b ((G).run (player fill a A) k w ω) := by
  rw [Prefix.score,actual]

theorem endpoint (B : Ω → Player P n m) (bit : Bool) :
    Endpoint.run D f (fun x ↦ VisibleRoute.run (Redact.overlay fill k (B x))) k bit ω =
      project (Endpoint.run D f (fun x ↦ player fill 0 (B x)) k bit ω) := by
  rw [VisibleRoute.endpoint]
  have same (s : Strategy (User m) (Response (User m) P n)) (d : Nat) :
      cap s = Prefix.cap 0 d s := by
    induction s generalizing d with
    | stop => rfl
    | ask r next ih =>
      have trim (y : Response (User m) P n) : Prefix.trim 0 d r y = strip r y := by
        cases r <;> simp [Prefix.trim,strip]
      simp only [cap,Prefix.cap,trim,← ih]
  have samePlayer (A : Veil.Player (User m) P n) : limit A = Prefix.limit 0 A :=
    funext fun _ ↦ same _ 0
  simp only [Endpoint.run,samePlayer,actual]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret
