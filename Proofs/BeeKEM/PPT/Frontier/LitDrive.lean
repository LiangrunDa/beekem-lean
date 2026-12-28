module

public import Proofs.BeeKEM.PPT.Frontier.LitAmount

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

namespace HistoryClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement Levels.Family ClientView
open Inspect (qTag qWho qTarget qSeen)
open TreeStack (size_pair size_unary)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i z : Nat} {A : Type} {enc : A ↪ Word}

open VisibleRoute.Prefix (index)
open TrimClient (memory info nextInfo space)

open TrimClient (reply update send info_time nextInfo_time send_time reply_time update_time)

def program (S : Setup P bits) (m q : Nat → Nat) (f : Code) (a : Driver) : Driver where
  boot x :=
    let w := info (qWho x) (qTag x) 0 (ctr x)
    let init := pack (settings S m q x) absent (pair absent []) (qSeen (right x)) absent (a.boot x)
    pair w init
  move x :=
    let w := left x
    let state := right x
    let action := a.move (right (right state))
    let cfg := left (left state)
    let outer := left (right (left state))
    if action.1 then
      (true, action.2.1, [])
    else (false, false, send (amount f w (qTag cfg) outer action.2.2 0) action.2.2)
  resume x :=
    let w := left x.1
    let st := right x.1
    let cfg := left (left st)
    let outer := left (right (left st))
    let replay := right (right (left st))
    let hello := left (left (right st))
    let inner := right (left (right st))
    let state := right (right st)
    let req := (a.move state).2.2
    let M := qTag cfg
    let Q := qWho cfg
    let v := amount f w M outer req x.2.length
    let y := reply (qSeen cfg) (qTarget cfg) hello outer inner v req x.2
    let out := updateCache treeBuilder M Q outer (send v req) x.2
    let log := shadowStep treeBuilder M Q replay req
    pair (nextInfo w) (pack cfg out log hello (update M Q inner v req x.2) (a.resume (state,y)))

theorem program_time (p : Inputs S W m q r) {f : Code} (fast : Fast f) {a : Driver}
    (time : a.Time) : (program S m q f a).Time where
  boot := by
    have x := ComputableInPolyTime.id' (encIn := encBits)
    have w := info_time (Inspect.qWho_time x) (Inspect.qTag_time x) (.const 0) (ctr_time x)
    exact pair_time w (pack_time (settings_time p) (.const absent) (.const (pair absent []))
      (Inspect.qSeen_time (right_time x)) (.const absent) time.boot)
  move := by
    have x := ComputableInPolyTime.id' (encIn := encBits)
    have st := right_time x
    have action := time.move.comp (right_time (right_time st))
    have cfg := left_time (left_time st)
    have outer := left_time (right_time (left_time st))
    have stop := (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) true).prod
      (action.snd'.fst'.prod (.const (encOut := encBits) []))
    have req := action.snd'.snd'
    have v := amount_time fast (left_time x) (Inspect.qTag_time cfg) outer req (.const 0)
    exact action.fst'.ite stop ((ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.const false).prod (send_time v req)))
  resume := by
    have x := ComputableInPolyTime.fst encBits encBits
    have y := ComputableInPolyTime.snd encBits encBits
    have w := left_time x
    have st := right_time x
    have cfg := left_time (left_time st)
    have outer := left_time (right_time (left_time st))
    have log := right_time (right_time (left_time st))
    have hello := left_time (left_time (right_time st))
    have inner := right_time (left_time (right_time st))
    have state := right_time (right_time st)
    have req := (time.move.comp state).snd'.snd'
    have M := Inspect.qTag_time cfg
    have Q := Inspect.qWho_time cfg
    have v := amount_time fast w M outer req (length_bits.comp y)
    have ans := reply_time (Inspect.qSeen_time cfg) (Inspect.qTarget_time cfg)
      hello outer inner v req y
    have out := updateCache_time treeBuilder M Q outer (send_time v req) y
    have next := shadowStep_time treeBuilder M Q log req
    exact pair_time (nextInfo_time w) (pack_time cfg out next hello (update_time M Q inner v req y)
      (time.resume.comp (state.prod ans)))

end HistoryClient

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
