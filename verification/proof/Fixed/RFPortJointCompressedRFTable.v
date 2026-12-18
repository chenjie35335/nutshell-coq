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
Module RFJointCompressedRFTable.
Import CheckerRows.CheckerRows CSRPortPriority.CSRPortPriority.
Definition table:=[::
Row 86118%num 85926%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false] 85831%num [:: true; false; false; true];
Row 86117%num 85928%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 86022%num [:: false; true; true];
Row 86116%num 85930%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 86023%num [:: false; true; true];
Row 86115%num 85932%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 86024%num [:: false; true; true];
Row 86114%num 85934%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 86025%num [:: false; true; true];
Row 86113%num 85936%num [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] [:: true] 86026%num [:: false];
Row 86112%num 85938%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true] 86027%num [:: false; true];
Row 86111%num 85940%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true] 86028%num [:: false; true];
Row 86110%num 85942%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 86029%num [:: false];
Row 86109%num 85944%num [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; true; false; false; false; false; true; true] 86030%num [:: true; false; false; true];
Row 86108%num 85946%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 86031%num [:: false];
Row 86107%num 85948%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 86032%num [:: false; true; true];
Row 86106%num 85950%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; false; false; false; false; true] 86033%num [:: false; true; true];
Row 86105%num 85952%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; true; false; false; false; true] 86034%num [:: false; true; true];
Row 86104%num 85954%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; true; false; false; false; true] 86035%num [:: false; true; true];
Row 86103%num 85956%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; false; false; false; false; true; true; false; false; false; true] 86036%num [:: false; true; true];
Row 86102%num 85958%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; true; false; false; false; true; true; false; false; false; true] 86037%num [:: false; true; true];
Row 86101%num 85960%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; true; false; false; false; true; true; false; false; false; true] 86038%num [:: false; true; true];
Row 86100%num 85962%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; true; true; false; false; true] 86039%num [:: false; true; true];
Row 86099%num 85964%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; false; false; false; false; true; true; true; false; false; true] 86040%num [:: false; true; true];
Row 86098%num 85966%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true] 86041%num [:: false];
Row 86097%num 85968%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 86042%num [:: false; true; true];
Row 86096%num 85970%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 86043%num [:: false; true; true];
Row 86095%num 85972%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true] 86044%num [:: false; true];
Row 86094%num 85974%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] 86045%num [:: true; false; false; true];
Row 86093%num 85976%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true] 86046%num [:: true; false; false; true];
Row 86092%num 85978%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 86047%num [:: false; false; true];
Row 86091%num 85980%num [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 86048%num [:: true; false; true];
Row 86090%num 85982%num [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 86049%num [:: false];
Row 86089%num 85984%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 86050%num [:: false; false; true];
Row 86088%num 85986%num [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 86051%num [:: false; true];
Row 86087%num 85988%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 86052%num [:: true; false; false; true]].
Definition bottom:=Footer 86053%num 85989%num [::true;false;false;true] [::false].
Definition positions:=[::10964;10965;11095;10966;10967;11094;10968;10969;11093;10970;10971;11092;10972;10973;11091;10974;10975;11090;10976;10977;11089;10978;10979;11088;10980;10981;11087;10982;10983;11086;10984;10985;11085;10986;10987;11084;10988;10989;11083;10990;10991;11082;10992;10993;11081;10994;10995;11080;10996;10997;11079;10998;10999;11078;11000;11001;11077;11002;11003;11076;11004;11005;11075;11006;11007;11074;11008;11009;11073;11010;11011;11072;11012;11013;11071;11014;11015;11070;11016;11017;11069;11018;11019;11068;11020;11021;11067;11022;11023;11066;11024;11025;11065;11026;11027;11064;11063].
Definition statements:=circuit 83858%num bottom table.
Lemma locations:CheckerWiring.select positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute;reflexivity. Qed.
Lemma output:root bottom table=85831%num. Proof. reflexivity. Qed.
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
 Store.acc 85831%num (C.current_values state)=result.
Proof.
 move=> Size Hit Value. rewrite -output.
 refine (RFJointWBEvaluate.priority query Size choices phase _ te _ bottom
  (wire snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.wires true)) table _ _ _ Hit Value).
 move=> d e M. exact (S.nodes snap _ _ (member _ M)).
Qed.
Print Assumptions selected.
End RFJointCompressedRFTable.
