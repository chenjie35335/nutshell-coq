From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require DUTIMNormalFU3Tables DecoderMaskLift32 DUTIMCSRMaskExclusion DecoderMaskDisjoint DecoderMaskProjection ParameterizedRFTransitionCone.
Module DUTIMNormalFU3Matches.
Module Q:=DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.
Module B:=Q.B.
Module R:=Q.R.
Module G:=Q.G.
Module RB:=Q.RB.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module C:=LoCircuit.LoCircuit.
Lemma same_matches r e word:
 List.In r G.im_rows ->List.In e(B.entries false) ->size word= 64 ->
 Q.same_mask r e=true ->R.literal32 r=andB(low 32 word)(R.mask32 r) ->B.matches e word=true.
Proof.
 move=>Member Entry Word /andP[/eqP Mask /eqP Literal] Pattern.
 have Row:=proj1(List.Forall_forall _ _)G.members r Member.
 have[Width _]:=proj1(List.Forall_forall _ _)R.padded r Row.
 have Pad:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Q.padding Entry.
 move/andP:Pad=>[/eqP PadMask /eqP PadLiteral].
 change((Q.literal64 e==C.fit(Fuint 64)(andB word(Q.mask64 e)))=true).
 rewrite PadMask PadLiteral(DecoderMaskLift32.DecoderMaskLift32.masked64 word _ Word(size_low _ _)).
 rewrite -Mask -Literal -Pattern.
 have Length:size(R.literal32 r++zeros 32)= 64.
 { have[_[Size _]]:=proj1(List.Forall_forall _ _)R.padded r Row.
   by rewrite size_cat Size size_zeros. }
 by rewrite(P.fit_at_width 64 _ Length)eqxx.
Qed.
End DUTIMNormalFU3Matches.
Print Assumptions DUTIMNormalFU3Matches.same_matches.
