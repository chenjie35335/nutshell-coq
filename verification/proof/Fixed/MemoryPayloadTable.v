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
Module MemoryPayloadLowerTable.
Import CheckerRows.CheckerRows CSRPortPriority.CSRPortPriority.
Definition table:=[::
Row 84733%num 84541%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false] 84161%num [:: false; true; true; true];
Row 84732%num 84543%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 84669%num [:: false; true; true];
Row 84731%num 84545%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 84670%num [:: true; true; true];
Row 84730%num 84547%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 84671%num [:: false; false; true];
Row 84729%num 84549%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 84672%num [:: true; false; true];
Row 84728%num 84551%num [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] [:: true] 84673%num [:: false; false; false; false; true];
Row 84727%num 84553%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true] 84674%num [:: false; false; true; true];
Row 84726%num 84555%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true] 84675%num [:: false; false; true; true];
Row 84725%num 84557%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 84676%num [:: false; true; false; true];
Row 84724%num 84559%num [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; true; false; false; false; false; true; true] 84677%num [:: true; false; true; true];
Row 84723%num 84561%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 84678%num [:: true; true; false; true];
Row 84722%num 84563%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 84679%num [:: false; true; false; true];
Row 84721%num 84565%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; false; false; false; false; true] 84680%num [:: false; true; false; true];
Row 84720%num 84567%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; true; false; false; false; true] 84681%num [:: false; true; false; true];
Row 84719%num 84569%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; true; false; false; false; true] 84682%num [:: false; false; false; false; true];
Row 84718%num 84571%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; false; false; false; false; true; true; false; false; false; true] 84683%num [:: false; false; false; false; true];
Row 84717%num 84573%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; true; false; false; false; true; true; false; false; false; true] 84684%num [:: false; false; false; false; true];
Row 84716%num 84575%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; true; false; false; false; true; true; false; false; false; true] 84685%num [:: false; false; false; false; true];
Row 84715%num 84577%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; true; true; false; false; true] 84686%num [:: false; false; false; false; true];
Row 84714%num 84579%num [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] [:: true; false; false; false; false; true; false; false; false; false; true; true; true; false; false; true] 84687%num [:: false; false; false; false; true];
Row 84713%num 84581%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true] 84688%num [:: false; false; false; true];
Row 84712%num 84583%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 84689%num [:: true; false; false; true];
Row 84711%num 84585%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 84690%num [:: true; false; false; true];
Row 84710%num 84587%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true] 84691%num [:: false; true; false; true];
Row 84709%num 84589%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] 84692%num [:: false];
Row 84708%num 84591%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true] 84693%num [:: true];
Row 84707%num 84593%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 84694%num [:: false; false; false; false; true];
Row 84706%num 84595%num [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] 84695%num [:: false; false; false; false; true];
Row 84705%num 84597%num [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 84696%num [:: true; true; true; true];
Row 84704%num 84599%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 84697%num [:: false; false; false; false; true];
Row 84703%num 84601%num [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] 84698%num [:: false; false; false; false; true];
Row 84702%num 84603%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] 84699%num [:: false; true]].
Definition bottom:=Footer 84700%num 84604%num [::true;true] [::false;false;false;false;true].
Definition positions:=[::12511;12512;12609;12513;12514;12608;12515;12516;12607;12517;12518;12606;12519;12520;12605;12521;12522;12604;12523;12524;12603;12525;12526;12602;12527;12528;12601;12529;12530;12600;12531;12532;12599;12533;12534;12598;12535;12536;12597;12537;12538;12596;12539;12540;12595;12541;12542;12594;12543;12544;12593;12545;12546;12592;12547;12548;12591;12549;12550;12590;12551;12552;12589;12553;12554;12588;12555;12556;12587;12557;12558;12586;12559;12560;12585;12561;12562;12584;12563;12564;12583;12565;12566;12582;12567;12568;12581;12569;12570;12580;12571;12572;12579;12573;12574;12578;12577].
Definition statements:=circuit 83813%num bottom table.
Lemma locations:CheckerWiring.select positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute;reflexivity. Qed.
Lemma output:root bottom table=84161%num. Proof. reflexivity. Qed.
Lemma width5:width bottom table=5. Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp table bottom positions.
Lemma member st:List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. exact (N.all_list_member _ _ _ _ bounds M).
Qed.
Theorem selected {choices phase states state te} (snap:S.snapshot choices phase states state te) query target result:
 size query=64 ->
 target = low 64 (andB (Store.acc 83813%num (C.current_values state)) query) ->
 RFJointWBEvaluate.evaluate query target bottom table = Some result ->
 Store.acc 84161%num (C.current_values state)=result.
Proof.
 move=> Size Hit Value. rewrite -output.
 refine (RFJointWBEvaluate.priority query Size choices phase _ te _ bottom
  (wire snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.wires false)) table _ _ _ Hit Value).
 move=> d e M. exact (S.nodes snap _ _ (member _ M)).
Qed.
Print Assumptions selected.
End MemoryPayloadLowerTable.

From NutFixed Require Import RFPortJointCompressedTable.
Module MemoryPayloadTable.
Import CheckerRows.CheckerRows CSRPortPriority.CSRPortPriority.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table TE.vtyp.
Lemma width5 : width RFJointCompressedTable.bottom RFJointCompressedTable.table=5.
Proof. reflexivity. Qed.
Definition src (p:bool):=if p then 83858%num else 83813%num.
Definition dest0 (p:bool):=if p then 85546%num else 84161%num.
Definition terminal (p:bool):=if p then RFJointCompressedTable.bottom else MemoryPayloadLowerTable.bottom.
Definition program (p:bool):=if p then RFJointCompressedTable.table else MemoryPayloadLowerTable.table.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma width_of p:TE.vtyp (dest0 p) te=Fuint 5.
Proof.
 destruct p.
 - change (TE.vtyp 85546%num te=Fuint 5).
   rewrite -RFJointCompressedTable.output -width5.
   apply (typed choices phase s te 83858%num).
   move=> d e M. exact (S.nodes snap _ _ (RFJointCompressedTable.member _ M)).
 change (TE.vtyp 84161%num te=Fuint 5).
 rewrite -MemoryPayloadLowerTable.output -MemoryPayloadLowerTable.width5.
 apply (typed choices phase s te 83813%num).
 move=> d e M. exact (S.nodes snap _ _ (MemoryPayloadLowerTable.member _ M)).
Qed.
Theorem selected p query target result:
 size query=64 ->
 target=low 64 (andB (Store.acc (src p) s) query) ->
 RFJointWBEvaluate.evaluate query target (terminal p) (program p)=Some result ->
 Store.acc (dest0 p) s=result.
Proof.
 destruct p;[exact (RFJointCompressedTable.selected snap _ _ _)|
 exact (MemoryPayloadLowerTable.selected snap _ _ _)].
Qed.
End Run.
Print Assumptions width_of.
Print Assumptions selected.
End MemoryPayloadTable.
