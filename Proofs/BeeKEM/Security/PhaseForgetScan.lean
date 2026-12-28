module

public import Proofs.BeeKEM.Security.PhaseForget
public import Proofs.BeeKEM.Security.GeneralWalletRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open Wide Wide.Select

section

variable {U V : Type} {qs ys : List (Query U)}

theorem projection (log : List.Forall₂ Weakens qs ys) (f : Query U → Option V)
    (hide : ∀ u c op, f (.challenge u c op) = f (.reveal u c)) :
    qs.filterMap f = ys.filterMap f := by
  induction log with
  | nil => rfl
  | cons head _ ih =>
    cases head <;> simp only [List.filterMap_cons, ih, hide]

theorem updates (log : List.Forall₂ Weakens qs ys) : Scan.updates qs = Scan.updates ys :=
  projection log _ (by intros; rfl)

theorem joins (log : List.Forall₂ Weakens qs ys) : Scan.joins qs = Scan.joins ys :=
  projection log _ (by intros; rfl)

theorem leaks (log : List.Forall₂ Weakens qs ys) : Scan.leaks qs = Scan.leaks ys :=
  projection log _ (by intros; rfl)

theorem creators (log : List.Forall₂ Weakens qs ys) : Scan.creators qs = Scan.creators ys :=
  projection log _ (by intros; rfl)

theorem events (log : List.Forall₂ Weakens qs ys) : Roster.events qs = Roster.events ys :=
  projection log _ (by intros; rfl)

theorem replay [DecidableEq U] (log : List.Forall₂ Weakens qs ys) (g : DAG)
    (c : Nat) (s : View) : Roster.replay g qs c s = Roster.replay g ys c s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    conv => lhs; rw [Roster.replay]
    conv => rhs; rw [Roster.replay]
    split
    · rename_i hs
      rw [ih _ (g.prior_lt hs)]
      have push : Roster.push qs = Roster.push ys := by
        funext z i x
        simp only [Roster.push, Roster.eventAt, events log]
      simp only [Roster.batch, Roster.pass, push, Roster.deleted, Roster.eventAt, events log]
      rfl
    · funext x
      simp only [Roster.start, Roster.creator, Roster.eventAt, events log]
      rfl

theorem source [DecidableEq U] (log : List.Forall₂ Weakens qs ys) (g : DAG)
    (c : Nat) (x : U) : Roster.source g qs c x = Roster.source g ys c x := by
  have entry : Roster.entry qs = Roster.entry ys := by
    funext j
    cases j <;> simp only [Roster.entry, Roster.eventAt, events log]
  rw [Roster.source, Roster.source, Roster.stamp, Roster.stamp, replay log, entry]

end

variable {m q : Nat} {qs ys : List (Query (User m))}

theorem rostered (log : List.Forall₂ Weakens qs ys) (M : Mask m q) (g : DAG) :
    Scan.rostered M g qs = Scan.rostered M g ys := by
  simp only [Scan.rostered, Scan.rosterLeaf, Scan.rosterRow, Scan.needsLeaf, Scan.entered,
    Scan.added, Scan.refreshed, Scan.latest, source log, updates log, joins log, creators log]
  rfl

theorem outsideWallet (log : List.Forall₂ Weakens qs ys) (M : Mask m q) (k : Nat) :
    Scan.outsideWallet M qs k = Scan.outsideWallet M ys k := by
  simp only [Scan.outsideWallet, Scan.lastAdd, Scan.later, Scan.issuedAfter,
    Scan.personalEvents, Scan.added, leaks log, updates log, joins log]
  rfl

theorem walletRule (log : List.Forall₂ Weakens qs ys) (M : Mask m q) (g : DAG)
    (k : Nat) (i : Wide.Slot q) :
    Scan.walletRule k i M g qs = Scan.walletRule k i M g ys := by
  rw [Scan.walletRule, Scan.walletRule, rostered log, outsideWallet log]

end Proofs.BeeKEM.Security.Live.Phase
