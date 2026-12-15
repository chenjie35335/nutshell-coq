From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require DUTIMNormalFU3Tables DecoderMaskLift32 DUTIMCSRMaskExclusion DecoderMaskDisjoint DecoderMaskProjection ParameterizedRFTransitionCone.
Module DUTIMNormalFU3Matches.







Lemma same_matches r e word:
 List.In r NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows ->List.In e(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false) ->size word= 64 ->
 NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.same_mask r e=true ->NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r=andB(low 32 word)(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r) ->NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e word=true.
Proof.
 move=>Member Entry Word /andP[/eqP Mask /eqP Literal] Pattern.
 have Row:=proj1(List.Forall_forall _ _)NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.members r Member.
 have[Width _]:=proj1(List.Forall_forall _ _)NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded r Row.
 have Pad:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.padding Entry.
 move/andP:Pad=>[/eqP PadMask /eqP PadLiteral].
 change((NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e==firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(andB word(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)))=true).
 rewrite PadMask PadLiteral(DecoderMaskLift32.DecoderMaskLift32.masked64 word _ Word(size_low _ _)).
 rewrite -Mask -Literal -Pattern.
 have Length:size(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r++zeros 32)= 64.
 { have[_[Size _]]:=proj1(List.Forall_forall _ _)NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded r Row.
   by rewrite size_cat Size size_zeros. }
 by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Length)eqxx.
Qed.
End DUTIMNormalFU3Matches.
Print Assumptions DUTIMNormalFU3Matches.same_matches.
