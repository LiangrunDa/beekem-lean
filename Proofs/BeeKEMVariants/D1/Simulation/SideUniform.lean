module

public import Proofs.BeeKEMVariants.D1.Simulation.SideDrive

@[expose] public section

namespace BeeKEMVariants.Dynamic.Side

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open PPT PPT.Frontier PPT.Frontier.Fields
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q r s : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {A : ℕ → Type}

open TreeStack (size_pair size_unary)

def allowance (b : ℕ → ℕ) (n : ℕ) := 4*n + 8 + b n
def room (b g : ℕ → ℕ) (n : ℕ) := 2 * b n + 1 + g (allowance b n)

variable {b g : ℕ → ℕ} {f : Feed}

theorem room_poly (hb : PolynomiallyBounded b) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (room b g) := by
  have h : PolynomiallyBounded (allowance b) := by
    unfold allowance
    fun_prop
  have t := hg.comp h
  exact (((PolynomiallyBounded.const 2).mul hb).add (.const 1)).add t

section Trace
variable {T : Type} {z : ℕ} {D : Driver}
    (u : Bits (r z)) (v : Bits (s z))
    {V : Actor (Fin (m z+1)) (Raw P bits m z × Word) T} {e : T → Word}

local notation "input" => D1Port.bootWord z (List.ofFn u ++ List.ofFn v)
local notation "sim" => D1Port.asActor (client S W f z (List.ofFn v) V)

theorem lift_limited (safe : f.Room s q b) {n i : ℕ} {x : Memo T}
    (lim : Limited sim (fun _ ↦ input) (D1Port.replyCode S W z) n i x) (le : i ≤ q z+1) :
    z ≤ n ∧ s z ≤ n ∧ Seen f z (List.ofFn v) n i x.1 ∧
    Limited V (first S W z (List.ofFn u)) (showReply S W z) (allowance b n) i x.2 := by
  induction lim with
  | boot y short =>
    simp only [D1Port.boot_length,List.length_append,List.length_ofFn] at short
    have out := (safe z v n (by omega) (by omega) 0 le _ .first).2
    refine ⟨by omega,by omega,.first,?_⟩
    refine Limited.boot ((Stage.Reply.ready : Raw P bits m z),(f.start (z,List.ofFn v)).2) ?_
    simp only [first,clientInput,showReply,D1Port.replyCode,size_pair,size_unary,
      List.length_ofFn,List.length_nil,allowance]
    have ready : D1Port.ready.length = 1 := rfl
    omega
  | @after i a req prior ask y short ih =>
    obtain ⟨hz,hs,prev,old⟩ := ih (by omega)
    let value := f.tick (a.1.1, (command requestCode (V.move a.2).value).2.2,
      D1Port.replyCode S W z y)
    have now : Seen f z (List.ofFn v) n (i+1) value := prev.next _ _ short
    have extra := (safe z v n hz hs _ le _ now).2
    refine ⟨hz,hs,now,?_⟩
    refine Limited.after old ask (y,value.2) ?_
    simp only [showReply,size_pair,allowance]
    omega

theorem acts (safe : f.Room s q b)
    (ok : Acts D V requestCode (first S W z (List.ofFn u)) (showReply S W z) e (q z+1) g) :
    Acts (drive f r D) sim requestCode (fun _ ↦ input) (D1Port.replyCode S W z)
      (memory e) (q z+1) (room b g) := by
  refine ⟨fun _ ↦ boot_eq u v f ok,fun _ _ live le ↦ move_eq u v ok live le,
    fun _ _ live le _ ask y ↦ resume_eq u v ok live le ask y,?_⟩
  intro n i x h le
  obtain ⟨hz,hs,seen,live⟩ := lift_limited u v safe h le
  have a := (safe z v n hz hs _ le _ seen).1
  have c := ok.size _ _ _ live le
  rw [memory,size_pair,room]
  omega

end Trace

theorem uniform (hr : ComputableInPolyTime r encUnary encUnary)
    (hf : f.Fast s q) {V : Family P bits m r A} (ok : Uniform S W m q r V) :
    D1Port.Uniform S W m q (total r s) (composite S W f s V) := by
  obtain ⟨time,b,poly,safe⟩ := hf
  obtain ⟨D,g,fast,pg,rep⟩ := ok
  refine ⟨drive f r D,room b g,drive_time time hr fast,room_poly poly pg,?_⟩
  intro z t
  obtain ⟨⟨u,v⟩,rfl⟩ := (Product.cut (r z) (s z)).symm.surjective t
  obtain ⟨e,correct⟩ := rep z u
  simp only [composite,total,Equiv.apply_symm_apply,KeyLaw.pack_cut]
  exact ⟨memory e,acts u v safe correct⟩

end BeeKEMVariants.Dynamic.Side
