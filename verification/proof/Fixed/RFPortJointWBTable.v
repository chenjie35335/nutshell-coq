From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
From NutFixed Require Import CSRPortOpcode CSRPortPriority.

From NutFixed Require Import RFPortJointWBEvaluate CSRPortDecoderTable.
Module RFJointWBTable.
Import CheckerRows.CheckerRows CSRPortPriority.CSRPortPriority.
Definition table:=[::
Row 86118%num 85926%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false] 85771%num [:: true; true; true];
Row 86117%num 85928%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 85925%num [:: true; true; true];
Row 86116%num 85930%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 85927%num [:: true; true; true];
Row 86115%num 85932%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 85929%num [:: false];
Row 86114%num 85934%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 85931%num [:: false];
Row 86113%num 85936%num [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] [:: true] 85933%num [:: false];
Row 86112%num 85938%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true] 85935%num [:: false; true];
Row 86111%num 85940%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true] 85937%num [:: false; true];
Row 86110%num 85942%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 85939%num [:: false; true];
Row 86109%num 85944%num [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; true; false; false; false; false; true; true] 85941%num [:: true; false; false; true];
Row 86108%num 85946%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 85943%num [:: false; true];
Row 86107%num 85948%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 85945%num [:: false; true; true];
Row 86106%num 85950%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; false; false; false; false; true] 85947%num [:: false; true; true];
Row 86105%num 85952%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; true; false; false; false; true] 85949%num [:: false; true; true];
Row 86104%num 85954%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; true; false; false; false; true] 85951%num [:: false; true; true];
Row 86103%num 85956%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; false; false; false; false; true; true; false; false; false; true] 85953%num [:: false; true; true];
Row 86102%num 85958%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; true; false; false; false; true; true; false; false; false; true] 85955%num [:: false; true; true];
Row 86101%num 85960%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; true; false; false; false; true; true; false; false; false; true] 85957%num [:: false; true; true];
Row 86100%num 85962%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; true; true; false; false; true] 85959%num [:: false; true; true];
Row 86099%num 85964%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; false; false; false; false; true; true; true; false; false; true] 85961%num [:: false; true; true];
Row 86098%num 85966%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true] 85963%num [:: false];
Row 86097%num 85968%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 85965%num [:: false];
Row 86096%num 85970%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 85967%num [:: false];
Row 86095%num 85972%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true] 85969%num [:: false; true];
Row 86094%num 85974%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] 85971%num [:: false; true];
Row 86093%num 85976%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true] 85973%num [:: false; true];
Row 86092%num 85978%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 85975%num [:: false];
Row 86091%num 85980%num [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 85977%num [:: false; true];
Row 86090%num 85982%num [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 85979%num [:: false];
Row 86089%num 85984%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 85981%num [:: false; false; false; true];
Row 86088%num 85986%num [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 85983%num [:: false; true];
Row 86087%num 85988%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 85985%num [:: false]].
Definition bottom:=Footer 85987%num 85989%num [::false] [::false].
Definition positions:=[::10964;10965;11161;10966;10967;11160;10968;10969;11159;10970;10971;11158;10972;10973;11157;10974;10975;11156;10976;10977;11155;10978;10979;11154;10980;10981;11153;10982;10983;11152;10984;10985;11151;10986;10987;11150;10988;10989;11149;10990;10991;11148;10992;10993;11147;10994;10995;11146;10996;10997;11145;10998;10999;11144;11000;11001;11143;11002;11003;11142;11004;11005;11141;11006;11007;11140;11008;11009;11139;11010;11011;11138;11012;11013;11137;11014;11015;11136;11016;11017;11135;11018;11019;11134;11020;11021;11133;11022;11023;11132;11024;11025;11131;11026;11027;11130;11129].
Definition statements:=circuit 83858%num bottom table.
Lemma locations:CheckerWiring.select positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute;reflexivity. Qed.
Lemma output:root bottom table=85771%num. Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp table bottom positions.
Lemma member st:List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. exact (N.all_list_member _ _ _ _ bounds M).
Qed.
Theorem selected {choices phase states state te} (snap:S.snapshot choices phase states state te) query target result:
 size query=64 ->
 target = low 64 (andB (Store.acc 83858%num (C.current_values state)) query) ->
 RFJointWBEvaluate.evaluate query target bottom table = Some result ->
 Store.acc 85771%num (C.current_values state)=result.
Proof.
 move=> Size Hit Value. rewrite -output.
 refine (RFJointWBEvaluate.priority query Size choices phase _ te _ bottom
  (wire snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.wires true)) table _ _ _ Hit Value).
 move=> d e M. exact (S.nodes snap _ _ (member _ M)).
Qed.
Print Assumptions selected.
End RFJointWBTable.
