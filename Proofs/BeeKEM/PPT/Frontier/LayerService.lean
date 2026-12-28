module

public import Proofs.BeeKEM.PPT.Frontier.LayerGuard
public import Proofs.BeeKEM.PPT.Frontier.LayerViewMark
public import Proofs.BeeKEM.PPT.Frontier.ScreenFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)

namespace Layers

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

abbrev Seat (m q r : Nat → Nat) := Ticket m q r (fun z ↦ q z + 1)

def packProfile (a : ProfileCode) : MaskCode := (pair a.1.1 a.1.2,a.2)

def unpackProfile (a : MaskCode) : ProfileCode := (unpair a.1,a.2)

theorem unpack_pack (a : ProfileCode) : unpackProfile (packProfile a) = a := by
  simp only [unpackProfile,packProfile,pair,unpair_frame]

theorem packProfile_time : ComputableInPolyTime packProfile profileEncoding maskEncoding := by
  have a := ComputableInPolyTime.fst maskEncoding encBits
  exact (frame_time.comp a).prod (ComputableInPolyTime.snd maskEncoding encBits)

theorem unpackProfile_time : ComputableInPolyTime unpackProfile maskEncoding profileEncoding :=
  (unpair_time.comp (ComputableInPolyTime.fst encBits encBits)).prod
    (ComputableInPolyTime.snd encBits encBits)

variable (t : Seat m q r) (S : Setup P bits) (f : MapKey (P t.z) (bits t.z))
    (v : t.Scene P bits) (R : Levels.Profile (m t.z) (q t.z)) (W : Wire P)
    (fmt : Format P bits m) (src : Word)

def replay : ReplayInput := (t.input src,packProfile (profileCode R))

def trialGame := game R (Varying.positive q t.z) f (S.fill t.z) (S.pad t.z) t.i t.j t.b v

def reached := HostReached (trialGame t S f v R) t.k

def serve := hostCall (trialGame t S f v R) t.k

def report (π : t.PolicyCode P bits σ) :=
  (trialGame t S f v R).run ((t.runActor false π v).player (q t.z+1)) t.k (fun _ ↦ false) ()

structure Serves (u : Server) : Prop where
  count : u.system.count (replay t R src) = q t.z + 1
  start : u.system.start (replay t R src) =
    (fmt.host t.z ((trialGame t S f v R).init t.k ()).1 0 [] false,
      fmt.ready t.z t.k (toss t.a) (publicCode W t.z v.tags)
        ((trialGame t S f v R).init t.k ()).2)
  call : ∀ s i log win, reached t S f v R s i log win → log.length < q t.z + 1 → ∀ req,
    let a := serve t S f v R s req
    u.system.call ((replay t R src, fmt.host t.z s i log win), fmt.request t.z req) =
      (fmt.host t.z a.state (i + req.cost) (log ++ [req.record a]) (win || a.autoWin),
        fmt.response t.z a.reply)
  emit : ∀ s i log win, reached t S f v R s i log win → log.length ≤ q t.z + 1 → ∀ guess,
    u.system.emit ((replay t R src, fmt.host t.z s i log win), guess) =
      fmt.report t.z ⟨Public.graph s, log, guess, win⟩
  size : ∀ s i log win, reached t S f v R s i log win → log.length ≤ q t.z + 1 →
    (fmt.host t.z s i log win).length ≤ u.space (replaySize (replay t R src))

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
