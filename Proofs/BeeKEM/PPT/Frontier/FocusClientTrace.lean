module

public import Proofs.BeeKEM.PPT.Frontier.FocusClientModel

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Phase.Private Phase.Private.Window
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)
open TreeStack (size_pair size_unary)
open ClientView (ctr)
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open ClientView (recordBound entry)

structure Room (bits m q r : Nat → Nat) (room : Nat → Nat) : Prop where
  poly : PolynomiallyBounded room
  start : ∀ n (w : Word), w.length ≤ n → (setup bits m q r w).length ≤ room n

theorem room_exists (sz : Sizes S m q r) : ∃ room, Room bits m q r room := by
  obtain ⟨a,b,h⟩ := (setup_time sz).polyBounded_length.exists_le
  refine ⟨fun n ↦ a*(n+1)^b, by fun_prop, ?_⟩
  intro n w le
  have cap := h w
  simp only [encBits_apply] at cap
  exact cap.trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.succ_le_succ le) _))

def extra (N M Q : Nat) :=
  2*N + 1 + (2*(Q+1) + 1 +
    (2*(2*(rowBound M Q + 3) + 1 + listBudget (Q+1) (recordBound M Q)) + 1))

def space (room bound : Nat → Nat) (n : Nat) := extra (room n) (room n) (room n) + bound n

variable {room bound : Nat → Nat} {k : Nat} {t : Tape bits q r z} {tags : Word}

theorem space_poly (pr : PolynomiallyBounded room) (pb : PolynomiallyBounded bound) :
    PolynomiallyBounded (space room bound) := by
  unfold space extra rowBound recordBound viewBudget listBudget pairBudget
  fun_prop

theorem extra_mono {N : Nat} (hm : M ≤ N) (hq : Q ≤ N) : extra N M Q ≤ extra N N N := by
  unfold extra rowBound recordBound viewBudget listBudget pairBudget
  gcongr

theorem counts (cap : (config m k t).length ≤ n) : m z ≤ n ∧ q z ≤ n := by
  simp only [config, control, ClientLast.config, size_pair, unaryWord_length] at cap
  omega

theorem Room.config_le (fit : Room bits m q r room) {y : Word}
    (short : (windowInput k (clientInput z (toss t) tags y)).length ≤ n) :
    (config m k t).length ≤ room n := by
  have cap := fit.start n _ short
  rw [setup_value, size_pair] at cap
  exact (Nat.le_add_left _ _).trans cap

theorem raw_le {y : Word}
    (short : (windowInput k (clientInput z (toss t) tags y)).length ≤ n) :
    (clientInput z (toss (first t)) tags y).length ≤ n := by
  have sub := first_short t
  simp only [windowInput, clientInput, size_pair] at *
  omega

theorem pack_le {g : Phase.Seen (User (m z)) (P z)}
    {qs : List (Query (User (m z)))} {j : Nat} {body : Word}
    (cap : (config m k t).length ≤ room n) (log : Journal W z (q z) i n g qs j)
    (le : i ≤ q z+1) (mem : body.length ≤ bound n) :
    (pack (config m k t) j (cache (q z) (Phase.Meter.store g)) (logCode qs.reverse) body).length ≤
      space room bound n := by
  have lm := counts cap
  have more := extra_mono lm.1 lm.2
  have count := log.calls.trans le
  have len := log.cache_size le
  have history := log.log_size le
  simp only [pack, size_pair, unaryWord_length, space]
  apply le_trans _ (Nat.add_le_add_right more (bound n))
  unfold extra
  omega

variable {τ : Type}

inductive Traced (S : Setup P bits) (W : Wire P) (m : Nat → Nat) (k : Nat)
    (t : Tape bits q r z) (tags : Word) (room : Nat → Nat) (n : Nat)
    (C : Actor (User (m z)) (Phase.Answer (User (m z)) (P z) (bits z)) τ) :
    Nat → Phase.Meter.State (User (m z)) (P z) τ → Prop
  | pack {i : Nat} {s : τ} {g : Phase.Seen (User (m z)) (P z)}
      {qs : List (Query (User (m z)))} {j : Nat}
      (cfg : (config m k t).length ≤ room n)
      (log : Journal W z (q z) i n g qs j)
      (player : Limited C (entry (m := m) S W z (toss (first t)) tags)
        (responseCode S W z) n i s) :
      Traced S W m k t tags room n C i (Phase.Meter.pack s g qs j)

variable {C : Actor (User (m z)) (Phase.Answer (User (m z)) (P z) (bits z)) τ}
    {v : Phase.Meter.State (User (m z)) (P z) τ} {a : Driver} {e : τ → Word}

theorem Room.traced (fit : Room bits m q r room)
    (live : Limited (actor (P := P) k t C)
      (windowInput k ∘ entry (m := m) S W z (toss t) tags) (responseCode S W z) n i v)
    (le : i ≤ q z+1) : Traced S W m k t tags room n C i v := by
  induction live with
  | boot y h =>
    exact .pack (fit.config_le h) .start (.boot y (raw_le h))
  | @after i st r prev go y hy ih =>
    have lt : i < q z+1 := le
    cases ih lt.le with
    | @pack s g qs j cfg log player =>
      obtain ⟨req,hr⟩ := asked go
      change (C.move s).value = .inr req at hr
      rw [replied k t g qs j req hr y]
      refine .pack cfg (log.next lt req y hy) (.after player hr _ ?_)
      rw [respond_length]
      exact hy

theorem Room.reached (fit : Room bits m q r room)
    (live : (actor (P := P) k t C).Reached i v) (le : i ≤ q z+1) :
    ∃ n, Traced S W m k t tags room n C i v := by
  obtain ⟨n,h⟩ := ClientView.finite_prefix
    (windowInput k ∘ entry (m := m) S W z (toss t) tags) (responseCode S W z) live
  exact ⟨n,fit.traced h le⟩

theorem Room.acts (fit : Room bits m q r room) (k : Nat)
    (ok : Acts a C requestCode (entry (m := m) S W z (toss (first t)) tags)
      (responseCode S W z) e (q z+1) bound) :
    Acts (drive bits m q r a) (actor (P := P) k t C) requestCode
      (windowInput k ∘ entry (m := m) S W z (toss t) tags) (responseCode S W z)
      (store (P := P) m k t e) (q z+1) (space room bound) where
  boot := drive_boot ok k
  move i s live le := by
    obtain ⟨_,h⟩ := fit.reached (S := S) (W := W) (tags := tags) live le
    cases h with
    | pack _ log player => exact drive_move ok k log player.reached le
  resume i s live lt r go y := by
    obtain ⟨_,h⟩ := fit.reached (S := S) (W := W) (tags := tags) live lt.le
    cases h with
    | pack _ log player =>
      obtain ⟨req,hr⟩ := asked go
      exact drive_resume ok k log player.reached lt req hr y
  size n i s live le := by
    cases fit.traced live le with
    | pack cfg log player =>
      rw [store_pack]
      exact pack_le cfg log le (ok.size n i _ player le)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient
