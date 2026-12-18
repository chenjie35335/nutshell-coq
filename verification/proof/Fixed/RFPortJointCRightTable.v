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
Module RFJointCRightTable.
Import CheckerRows.CheckerRows CSRPortPriority.CSRPortPriority.
Definition table:=[::
Row 86118%num 85926%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false] 85800%num [:: false];
Row 86117%num 85928%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 85990%num [:: false];
Row 86116%num 85930%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 85991%num [:: false];
Row 86115%num 85932%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 85992%num [:: true; true; true];
Row 86114%num 85934%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 85993%num [:: true; true; true];
Row 86113%num 85936%num [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] [:: true] 85994%num [:: false];
Row 86112%num 85938%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true] 85995%num [:: false];
Row 86111%num 85940%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true] 85996%num [:: false];
Row 86110%num 85942%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 85997%num [:: false];
Row 86109%num 85944%num [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; true; false; false; false; false; true; true] 85998%num [:: false];
Row 86108%num 85946%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 85999%num [:: false];
Row 86107%num 85948%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 86000%num [:: false];
Row 86106%num 85950%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; false; false; false; false; true] 86001%num [:: false];
Row 86105%num 85952%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; true; false; false; false; true] 86002%num [:: false];
Row 86104%num 85954%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; true; false; false; false; true] 86003%num [:: true; true; true];
Row 86103%num 85956%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; false; false; false; false; true; true; false; false; false; true] 86004%num [:: true; true; true];
Row 86102%num 85958%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; true; false; false; false; true; true; false; false; false; true] 86005%num [:: true; true; true];
Row 86101%num 85960%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; true; false; false; false; true; true; false; false; false; true] 86006%num [:: true; true; true];
Row 86100%num 85962%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; true; true; false; false; true] 86007%num [:: true; true; true];
Row 86099%num 85964%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; false; false; false; false; true; true; true; false; false; true] 86008%num [:: true; true; true];
Row 86098%num 85966%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true] 86009%num [:: false];
Row 86097%num 85968%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 86010%num [:: false];
Row 86096%num 85970%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 86011%num [:: false];
Row 86095%num 85972%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true] 86012%num [:: false];
Row 86094%num 85974%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] 86013%num [:: false];
Row 86093%num 85976%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true] 86014%num [:: false];
Row 86092%num 85978%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 86015%num [:: false];
Row 86091%num 85980%num [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 86016%num [:: false];
Row 86090%num 85982%num [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 86017%num [:: false];
Row 86089%num 85984%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 86018%num [:: false];
Row 86088%num 85986%num [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 86019%num [:: true; false; true];
Row 86087%num 85988%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 86020%num [:: true; false; true]].
Definition bottom:=Footer 86021%num 85989%num [:: true; false; true] [:: false].
Definition positions:=[::10964;10965;11128;10966;10967;11127;10968;10969;11126;10970;10971;11125;10972;10973;11124;10974;10975;11123;10976;10977;11122;10978;10979;11121;10980;10981;11120;10982;10983;11119;10984;10985;11118;10986;10987;11117;10988;10989;11116;10990;10991;11115;10992;10993;11114;10994;10995;11113;10996;10997;11112;10998;10999;11111;11000;11001;11110;11002;11003;11109;11004;11005;11108;11006;11007;11107;11008;11009;11106;11010;11011;11105;11012;11013;11104;11014;11015;11103;11016;11017;11102;11018;11019;11101;11020;11021;11100;11022;11023;11099;11024;11025;11098;11026;11027;11097;11096].
Definition statements:=circuit 83858%num bottom table.
Lemma locations:CheckerWiring.select positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute;reflexivity. Qed.
Lemma output:root bottom table=85800%num. Proof. reflexivity. Qed.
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
 Store.acc 85800%num (C.current_values state)=result.
Proof.
 move=> Size Hit Value. rewrite -output.
 refine (RFJointWBEvaluate.priority query Size choices phase _ te _ bottom
  (wire snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.wires true)) table _ _ _ Hit Value).
 move=> d e M. exact (S.nodes snap _ _ (member _ M)).
Qed.
Print Assumptions selected.
End RFJointCRightTable.
