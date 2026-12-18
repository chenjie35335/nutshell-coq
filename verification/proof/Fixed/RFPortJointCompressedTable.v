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
Module RFJointCompressedTable.
Import CheckerRows.CheckerRows CSRPortPriority.CSRPortPriority.
Definition table:=[::
Row 86118%num 85926%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false] 85546%num [:: false; true; true; true];
Row 86117%num 85928%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 86054%num [:: false; true; true];
Row 86116%num 85930%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 86055%num [:: true; true; true];
Row 86115%num 85932%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 86056%num [:: false; false; true];
Row 86114%num 85934%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 86057%num [:: true; false; true];
Row 86113%num 85936%num [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] [:: true] 86058%num [:: false; false; false; false; true];
Row 86112%num 85938%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true] 86059%num [:: false; false; true; true];
Row 86111%num 85940%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true] 86060%num [:: false; false; true; true];
Row 86110%num 85942%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 86061%num [:: false; true; false; true];
Row 86109%num 85944%num [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; true; false; false; false; false; true; true] 86062%num [:: true; false; true; true];
Row 86108%num 85946%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 86063%num [:: true; true; false; true];
Row 86107%num 85948%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 86064%num [:: false; true; false; true];
Row 86106%num 85950%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; false; false; false; false; true] 86065%num [:: false; true; false; true];
Row 86105%num 85952%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; true; false; false; false; true] 86066%num [:: false; true; false; true];
Row 86104%num 85954%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; true; false; false; false; true] 86067%num [:: false; false; false; false; true];
Row 86103%num 85956%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; false; false; false; false; true; true; false; false; false; true] 86068%num [:: false; false; false; false; true];
Row 86102%num 85958%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; true; false; false; false; true; true; false; false; false; true] 86069%num [:: false; false; false; false; true];
Row 86101%num 85960%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; true; false; false; false; true; true; false; false; false; true] 86070%num [:: false; false; false; false; true];
Row 86100%num 85962%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; true; true; false; false; true] 86071%num [:: false; false; false; false; true];
Row 86099%num 85964%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; false; false; false; false; true; true; true; false; false; true] 86072%num [:: false; false; false; false; true];
Row 86098%num 85966%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true] 86073%num [:: false; false; false; true];
Row 86097%num 85968%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 86074%num [:: true; false; false; true];
Row 86096%num 85970%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 86075%num [:: true; false; false; true];
Row 86095%num 85972%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true] 86076%num [:: false; true; false; true];
Row 86094%num 85974%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] 86077%num [:: false];
Row 86093%num 85976%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true] 86078%num [:: true];
Row 86092%num 85978%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 86079%num [:: false; false; false; false; true];
Row 86091%num 85980%num [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 86080%num [:: false; false; false; false; true];
Row 86090%num 85982%num [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 86081%num [:: true; true; true; true];
Row 86089%num 85984%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 86082%num [:: false; false; false; false; true];
Row 86088%num 85986%num [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 86083%num [:: false; false; false; false; true];
Row 86087%num 85988%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 86084%num [:: false; true]].
Definition bottom:=Footer 86085%num 85989%num [::true;true] [::false;false;false;false;true].
Definition positions:=[::10964;10965;11062;10966;10967;11061;10968;10969;11060;10970;10971;11059;10972;10973;11058;10974;10975;11057;10976;10977;11056;10978;10979;11055;10980;10981;11054;10982;10983;11053;10984;10985;11052;10986;10987;11051;10988;10989;11050;10990;10991;11049;10992;10993;11048;10994;10995;11047;10996;10997;11046;10998;10999;11045;11000;11001;11044;11002;11003;11043;11004;11005;11042;11006;11007;11041;11008;11009;11040;11010;11011;11039;11012;11013;11038;11014;11015;11037;11016;11017;11036;11018;11019;11035;11020;11021;11034;11022;11023;11033;11024;11025;11032;11026;11027;11031;11030].
Definition statements:=circuit 83858%num bottom table.
Lemma locations:CheckerWiring.select positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute;reflexivity. Qed.
Lemma output:root bottom table=85546%num. Proof. reflexivity. Qed.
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
 Store.acc 85546%num (C.current_values state)=result.
Proof.
 move=> Size Hit Value. rewrite -output.
 refine (RFJointWBEvaluate.priority query Size choices phase _ te _ bottom
  (wire snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.wires true)) table _ _ _ Hit Value).
 move=> d e M. exact (S.nodes snap _ _ (member _ M)).
Qed.
Print Assumptions selected.
End RFJointCompressedTable.
