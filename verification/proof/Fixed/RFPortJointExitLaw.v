From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutFixed Require Import LSUResponseStateCone RFPortJointTokenLaw.
Module RFJointExitLaw.
Import RFJointTokenLaw.
(* The marked TLB result, the one-entry post-translation buffer and
   a CPU-owned cache transaction are mutually exclusive phases. *)
Definition waiting:=[::false;true].
Definition tracked (cache:Prop) (buf mark:bool) (state:bits):=
 (cache -> buf=false /\ mark=false /\ state=waiting) /\
 (buf=true -> mark=false /\ state=waiting) /\
 (mark=true -> buf=false /\ state=waiting).
Definition next_state finish enable valid reqready ready reqvalid page partial a b:=
 C.fit (Fuint 2) (from_nat 2 (K.next finish enable valid reqready ready reqvalid page partial a b)).
Theorem move_phase (cache next:Prop) buf mark out z finish enable valid reqready ready reqvalid page partial a b :
 tracked cache buf mark [::a;b] ->
 (reqvalid=true -> [::a;b]=[::false;false]) ->
 (enable=false -> reqready=z) ->
 (out=true -> mark=false -> [::a;b]=[::true;false] /\ finish=true /\ page=false) ->
 (ready && valid=true -> cache) ->
 (next -> (z=true /\ (if enable then buf else reqvalid)=true) \/
          (cache /\ ready && valid=false)) ->
 tracked next (if ~~enable || z then out else buf) (keep mark (~~enable || z) out)
    (next_state finish enable valid reqready ready reqvalid page partial a b).
Proof.
 move=> [Owner [B M]] Empty Link Fresh Resp Carry.
 set result:=next_state _ _ _ _ _ _ _ _ _ _.
 have Stable:[::a;b]=waiting -> ready && valid=false -> result=waiting.
 { rewrite /waiting. move=> S Quiet. injection S as A D.
   by rewrite /result /next_state /K.next A D Quiet. }
 have NextB:buf=true -> mark=false /\ out=false /\ result=waiting.
 { move=> On. have [Low Wait]:=B On.
   have Quiet:ready && valid=false.
   { case H:(ready && valid);last reflexivity.
     have [Bad _]:=Owner (Resp H). by rewrite On in Bad. }
   split;first exact Low. split;last exact (Stable Wait Quiet).
   case H:out;last reflexivity. have [Prev _]:=Fresh H Low. by rewrite Prev in Wait. }
 have NextM:mark=true -> buf=false /\ result=waiting.
 { move=> On. have [Low Wait]:=M On. split;first exact Low.
   apply (Stable Wait). case H:(ready && valid);last reflexivity.
   have [_ [Bad _]]:=Owner (Resp H). by rewrite On in Bad. }
 have NextO:out=true -> buf=false /\ result=waiting.
 { move=> On. case H:mark;first exact (NextM H).
   have [Old [Fin P]]:=Fresh On H. have Copy:=Old. injection Copy as A D.
   split;last by rewrite /result /next_state /K.next A D Fin P.
   case L:buf;last reflexivity. have [_ Wait]:=B L. by rewrite Old in Wait. }
 split.
 - move=> N. have [ [Fire Accepted] | [Prior Quiet] ]:=Carry N.
   + rewrite Fire orbT /keep. case En:enable in Accepted.
     * have [Low [Zero Wait]]:=NextB Accepted. by rewrite Low Zero Wait.
     * have Old:=Empty Accepted. have Copy:=Old. injection Copy as A D.
       have R:=Link En. rewrite Fire in R.
       have Low:mark=false.
       { case H:mark;last reflexivity. have [_ Wait]:=M H. by rewrite Old in Wait. }
       have Zero:out=false.
       { case H:out;last reflexivity. have [Bad _]:=Fresh H Low. by rewrite Old in Bad. }
       by rewrite Low Zero /result /next_state /K.next A D R Accepted En.
   + have [Zero [Low Wait]]:=Owner Prior.
     have Off:out=false.
     { case H:out;last reflexivity. have [Bad _]:=Fresh H Low. by rewrite Bad in Wait. }
     rewrite Zero Low Off /keep (Stable Wait Quiet). by case:(~~enable || z).
 - split.
   + case R:(~~enable || z);rewrite /keep.
     * move=> T. have [_ Wait]:=NextO T. by rewrite T Wait.
     * move=> T. have [Low [Zero Wait]]:=NextB T. by rewrite Low Zero Wait.
   + rewrite /keep. case R:(~~enable || z).
     * case O:out;first discriminate. case H:mark;last discriminate.
       move=> _. exact (conj Logic.eq_refl (proj2 (NextM H))).
     * case H:mark;first by move=> _;exact (NextM H).
       case O:out;last discriminate. by move=> _;exact (NextO O).
Qed.
Print Assumptions move_phase.
End RFJointExitLaw.
