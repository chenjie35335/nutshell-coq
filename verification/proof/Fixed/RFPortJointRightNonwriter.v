From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortJointSignature.
Module RFJointRightNonwriter.
Import RFJointSignature.
Definition others:=[::
Row 0%num 53286%num 53286%num 75470%num Direct [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];
Row 0%num 57044%num 57044%num 75269%num Direct [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true];
Row 0%num 19546%num 19546%num 75647%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; true; true; false; false; false; false; false; false; false; false; true];
Row 0%num 45101%num 45101%num 75640%num Direct [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; true];
Row 0%num 45108%num 45108%num 75639%num Direct [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; true];
Row 0%num 45115%num 45115%num 75638%num Direct [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true; true];
Row 0%num 45344%num 45344%num 75637%num Direct [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true];
Row 0%num 52573%num 52573%num 75724%num Direct [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true];
Row 0%num 53958%num 53958%num 74011%num Direct [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true];
Row 0%num 53967%num 53967%num 74010%num Direct [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] [:: true];
Row 0%num 56106%num 56106%num 75714%num Direct [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true];
Row 0%num 56163%num 56163%num 75713%num Direct [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true];
Row 0%num 56241%num 73976%num 73978%num (Other 73975%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true];
Row 0%num 56287%num 56287%num 75712%num Direct [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true];
Row 0%num 58815%num 58815%num 75228%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; false; false; false; false; false; false; true; true];
Row 0%num 59878%num 59878%num 75630%num Direct [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true];
Row 0%num 59887%num 59887%num 75629%num Direct [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true];
Row 0%num 59901%num 59901%num 75628%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; true; true];
Row 0%num 62106%num 62106%num 75227%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; false; false; false; false; false; false; false; true];
Row 0%num 62369%num 62369%num 75226%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; false; false; false; false; false; false; true];
Row 0%num 62631%num 62631%num 75225%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true];
Row 0%num 64884%num 64884%num 75131%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true; true; true];
Row 0%num 64910%num 64910%num 75130%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; false; true; true];
Row 0%num 64936%num 64936%num 75129%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true; false; true];
Row 0%num 64962%num 64962%num 75128%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; false; false; true];
Row 0%num 64988%num 64988%num 75127%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true];
Row 0%num 65014%num 65014%num 75126%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true]].
Definition positions:=[::26708;26709;26928;26929;26480;26481;26501;26502;26504;26505;26507;26508;26510;26511;26323;26324;28416;28417;28421;28422;26373;26374;26379;26380;28493;28494;28497;26385;26386;26977;26978;26531;26532;26534;26535;26537;26538;26980;26981;26983;26984;26986;26987;27117;27118;27120;27121;27123;27124;27126;27127;27129;27130;27132;27133].
Definition flags:=[::73975%num].
Definition valid k:=[&& size (pattern_bits k)<=32,size (literal k)<=32 &
 match extra k with Direct=>gate k==cmp k|Boolean _=>true|Other flag=>flag \in flags end].
Lemma checks:all valid others.
Proof. vm_compute;reflexivity. Qed.
Lemma locations:select positions=flatten (map gates others).
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp positions others.
Lemma member k:List.In k others -> forall st,List.In st (gates k) -> List.In st lo_module_0_stmts.
Proof.
 move=> K st St. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 - move=> i X. exact (N.all_list_member _ _ _ _ bounds X).
 - change (List.In st (select positions)). rewrite locations.
   move: K. generalize others. elim=>[|a xs IH] //=. move=> [E|M].
   + apply (List.in_or_app (gates a) (flatten (map gates xs)) st). left. rewrite E. exact St.
   + apply (List.in_or_app (gates a) (flatten (map gates xs)) st). right. exact (IH M).
Qed.
Print Assumptions member.
End RFJointRightNonwriter.
