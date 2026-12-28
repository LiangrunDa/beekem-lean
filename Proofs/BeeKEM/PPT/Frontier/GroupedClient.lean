module

public import Proofs.BeeKEM.PPT.Frontier.GroupedBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Grouped

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private (count)
open TreeStack (size_pair size_unary)
open Inspect (qTag qTag_time qWho qWho_time)
open Polar.Client (space space_poly)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Phase.Private.Tagged P bits m q σ r}
    {c : Index} {I : Polar.Flags r}

namespace Client

def who (req : Word) : Nat := if qTag req = 5 then qWho req else 0

theorem tag_value {M : Nat} (c : Index) (d : Nat) (req : Request (User M)) :
    c d (who (requestCode req)) = tag c d req := by
  cases req <;> simp [who,requestCode,tag,qTag,qWho,left_pair,right_pair]

def drive (m q : Nat → Nat) (c : Index) (f : Polar.Client.Test) (g : Polar.Client.Table)
    (a : Driver) : Driver :=
  let branch := fun b ↦ Polar.Client.drive m q (fun _ ↦ b) g a
  let test (st : Word) :=
    let header := left st
    let d := qTag (right st)
    let req := (a.move (right (right st))).2.2
    f ((qTag header,right header),c d (who req))
  { branch true with
    resume := fun x ↦ if test x.1 then (branch true).resume x else (branch false).resume x }

variable {f : Polar.Client.Test} {g : Polar.Client.Table} {a : Driver}

theorem drive_time (sz : Sizes S m q r) (hc : Efficient c)
    (hf : ComputableInPolyTime f (encProd (encProd encUnary encBits) encUnary) encBool)
    (hg : ComputableInPolyTime g (encProd encUnary encBits) encBits) (time : a.Time) :
    (drive m q c f g a).Time := by
  have branch (b : Bool) := Polar.Client.drive_time sz (f := fun _ ↦ b) (.const b) hg time
  have st := ComputableInPolyTime.fst encBits encBits
  have head := left_time st
  have input := (qTag_time head).prod (right_time head)
  have d := qTag_time (right_time st)
  have req := (time.move.comp (right_time (right_time st))).snd'.snd'
  have x := ((qTag_time req).decide_eq' (.const 5)).ite_decide (qWho_time req) (.const 0)
  have flag := hf.comp (input.prod (hc.comp (d.prod x)))
  exact ⟨(branch true).boot,(branch true).move,flag.ite (branch true).resume (branch false).resume⟩

variable {z n i : Nat} {t : Fin (count r z)} {ids : Wide.Slot (q z) → (P z).PK}
    {s : Nat × σ z} {req : Request (User (m z))}

theorem resumed (c : Index) (I : Polar.Flags r) (S : Setup P bits)
    (go : (((T z t).value ids).value.move s.2).value = .inr req)
    (y : Phase.Answer (User (m z)) (P z) (bits z)) :
    (((ghost S c I T z t).value ids).value.resume s y).value =
      (s.1+1,(((T z t).value ids).value.resume s.2
        (if tag c s.1 req ∈ I z t then y else Copies.reply (Census.blank S m q r z t) req y)).value) := by
  simp only [ghost,go]
  rfl

theorem limited (live : Limited ((ghost S c I T z t).value ids).value
      ((channel S W m).initial z (toss t) (publicCode W z ids)) (responseCode S W z) n i s) :
    (pair (encUnary z) (toss t)).length ≤ n ∧ s.1 = i ∧
      Limited ((T z t).value ids).value
        ((channel S W m).initial z (toss t) (publicCode W z ids)) (responseCode S W z) n i s.2 := by
  induction live with
  | boot y short =>
    refine ⟨?_,rfl,.boot y short⟩
    simp only [Channel.initial,clientInput,size_pair] at short ⊢
    omega
  | @after i st req _ go y short ih =>
    change (((T z t).value ids).value.move st.2).value = .inr req at go
    rw [resumed c I S go]
    refine ⟨ih.1,congrArg Nat.succ ih.2.1,.after ih.2.2 go _ ?_⟩
    split
    · exact short
    rw [Copies.Client.reply_length]
    exact short

theorem reached (W : Wire P) (live : ((ghost S c I T z t).value ids).value.Reached i s) :
    ((T z t).value ids).value.Reached i s.2 := by
  obtain ⟨_,history⟩ := ClientView.finite_prefix
    ((channel S W m).initial z (toss t) (publicCode W z ids)) (responseCode S W z) live
  exact (limited history).2.2.reached

theorem acts {e : σ z → Word} {bound : Nat → Nat} {b d : Nat}
    (cap : ∀ z, q z ≤ b*(z+1)^d)
    (flag : ∀ i, f ((z,toss t),i) = true ↔ i ∈ I z t)
    (table : g (z,toss t) = Copies.encode S z (Census.blank S m q r z t))
    (ok : Acts a ((T z t).value ids).value requestCode
      ((channel S W m).initial z (toss t) (publicCode W z ids)) (responseCode S W z) e (q z+1) bound) :
    Acts (drive m q c f g a) ((ghost S c I T z t).value ids).value requestCode
      ((channel S W m).initial z (toss t) (publicCode W z ids)) (responseCode S W z)
      (fun s ↦ pair (pair (encUnary z) (toss t)) (pair (encUnary s.1) (e s.2)))
      (q z+1) (space b d bound) where
  boot y := by
    simp only [drive,Polar.Client.drive,ok.boot]
    simp only [Channel.initial,clientInput,left_pair,right_pair]
    rfl
  move i s live le := by
    simp only [drive,Polar.Client.drive,right_pair]
    exact ok.move i s.2 (reached W live) le
  resume i s live lt req go y := by
    have reach := reached W live
    change (((T z t).value ids).value.move s.2).value = .inr req at go
    rw [resumed c I S go]
    have asked := ok.move i s.2 reach lt.le
    have next := ok.resume i s.2 reach lt req go
    simp only [drive,Polar.Client.drive,left_pair,right_pair,qTag,size_unary,asked,go,command,
      tag_value,flag,table,Copies.Client.forward_value,ite_true,Bool.false_eq_true,ite_false]
    split <;> rw [next]
  size n i s live le := by
    obtain ⟨header,step,old⟩ := limited live
    have zle : z ≤ n := by
      rw [size_pair,size_unary] at header
      omega
    have count : q z ≤ b*(n+1)^d := (cap z).trans (Nat.mul_le_mul_left b
      (Nat.pow_le_pow_left (Nat.succ_le_succ zle) d))
    have state := ok.size n i s.2 old le
    rw [size_pair,size_pair (encUnary s.1),size_unary,space]
    omega

end Client

theorem ghost_client (p : Inputs S W m q r) (client : FlexClient (channel S W m) W T)
    {c : Index} {I : Polar.Flags r} (hc : Efficient c) (ok : Polar.Fast r I) :
    FlexClient (channel S W m) W (ghost S c I T) := by
  obtain ⟨f,hf,flag⟩ := ok
  obtain ⟨g,hg,table⟩ := Census.fast_blank p
  obtain ⟨a,b,time,poly,run⟩ := client
  obtain ⟨n,d,cap⟩ := p.size.queries.polyBounded_length.exists_le
  simp only [size_unary] at cap
  refine ⟨Client.drive m q c f g a,space n d b,Client.drive_time p.size hc hf hg time,
    space_poly n d poly,?_⟩
  intro z t ids
  obtain ⟨e,acts⟩ := run z t ids
  exact ⟨_,Client.acts (c := c) (ids := ids) (T := T) (W := W) cap (flag z t) (table z t) acts⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Grouped
