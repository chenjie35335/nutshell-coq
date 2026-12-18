From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import RFPortJointEntry RFPortJointClockEX RFPortJointTokenQuietTypes.
From NutFixed Require Import RFPortJointWalkTypes RFPortJointTokenExitFacts.
Module RFJointWalkSelect.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma m4297:check_node dictionary lo_module_0_stmt_97890.
Proof. vm_compute;reflexivity. Qed.
Lemma m5038:check_node dictionary lo_module_0_stmt_97876.
Proof. vm_compute;reflexivity. Qed.
Lemma m5056:check_node dictionary lo_module_0_stmt_97866.
Proof. vm_compute;reflexivity. Qed.
Lemma m5070:check_node dictionary lo_module_0_stmt_97834.
Proof. vm_compute;reflexivity. Qed.
Lemma m5099:check_node dictionary lo_module_0_stmt_97818.
Proof. vm_compute;reflexivity. Qed.
Lemma m5107:check_node dictionary lo_module_0_stmt_97812.
Proof. vm_compute;reflexivity. Qed.
Lemma m5115:check_node dictionary lo_module_0_stmt_97765.
Proof. vm_compute;reflexivity. Qed.
Lemma m5114:check_node dictionary lo_module_0_stmt_97801.
Proof. vm_compute;reflexivity. Qed.
Lemma m5126:check_node dictionary lo_module_0_stmt_97793.
Proof. vm_compute;reflexivity. Qed.
Lemma m5251:check_node dictionary lo_module_0_stmt_97637.
Proof. vm_compute;reflexivity. Qed.
Lemma m5252:check_node dictionary lo_module_0_stmt_97636.
Proof. vm_compute;reflexivity. Qed.
Lemma m5253:check_node dictionary lo_module_0_stmt_97635.
Proof. vm_compute;reflexivity. Qed.
Lemma m5254:check_node dictionary lo_module_0_stmt_97634.
Proof. vm_compute;reflexivity. Qed.
Lemma m5256:check_node dictionary lo_module_0_stmt_97633.
Proof. vm_compute;reflexivity. Qed.
Lemma m5282:check_node dictionary lo_module_0_stmt_97607.
Proof. vm_compute;reflexivity. Qed.
Lemma m5283:check_node dictionary lo_module_0_stmt_97606.
Proof. vm_compute;reflexivity. Qed.
Lemma m5284:check_node dictionary lo_module_0_stmt_97605.
Proof. vm_compute;reflexivity. Qed.
Lemma m5285:check_node dictionary lo_module_0_stmt_97604.
Proof. vm_compute;reflexivity. Qed.
Lemma m5287:check_node dictionary lo_module_0_stmt_97603.
Proof. vm_compute;reflexivity. Qed.
Lemma m5017:check_node dictionary lo_module_0_stmt_97479.
Proof. vm_compute;reflexivity. Qed.
Lemma m5042:check_node dictionary lo_module_0_stmt_97509.
Proof. vm_compute;reflexivity. Qed.
Lemma m5059:check_node dictionary lo_module_0_stmt_97510.
Proof. vm_compute;reflexivity. Qed.
Lemma m4953:check_node dictionary lo_module_0_stmt_97988.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma t4297:TE.vtyp 4297%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 14 right. by left. Qed.
Lemma t4298:TE.vtyp 4298%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 15 right. by left. Qed.
Lemma t5038:TE.vtyp 5038%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 16 right. by left. Qed.
Lemma t5039:TE.vtyp 5039%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 17 right. by left. Qed.
Lemma t5056:TE.vtyp 5056%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 18 right. by left. Qed.
Lemma t5057:TE.vtyp 5057%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 19 right. by left. Qed.
Lemma t5069:TE.vtyp 5069%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 20 right. by left. Qed.
Lemma t5070:TE.vtyp 5070%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 21 right. by left. Qed.
Lemma t5099:TE.vtyp 5099%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 22 right. by left. Qed.
Lemma t5107:TE.vtyp 5107%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 23 right. by left. Qed.
Lemma t5114:TE.vtyp 5114%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 24 right. by left. Qed.
Lemma t5115:TE.vtyp 5115%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 25 right. by left. Qed.
Lemma t5126:TE.vtyp 5126%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 26 right. by left. Qed.
Lemma t5133:TE.vtyp 5133%num te=Fuint 3.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 27 right. by left. Qed.
Lemma t5249:TE.vtyp 5249%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. by left. Qed.
Lemma t5252:TE.vtyp 5252%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 1 right. by left. Qed.
Lemma t5253:TE.vtyp 5253%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 2 right. by left. Qed.
Lemma t5254:TE.vtyp 5254%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 3 right. by left. Qed.
Lemma t5255:TE.vtyp 5255%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 4 right. by left. Qed.
Lemma t5256:TE.vtyp 5256%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 5 right. by left. Qed.
Lemma t5257:TE.vtyp 5257%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 6 right. by left. Qed.
Lemma t5280:TE.vtyp 5280%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 7 right. by left. Qed.
Lemma t5283:TE.vtyp 5283%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 8 right. by left. Qed.
Lemma t5284:TE.vtyp 5284%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 9 right. by left. Qed.
Lemma t5285:TE.vtyp 5285%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 10 right. by left. Qed.
Lemma t5286:TE.vtyp 5286%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 11 right. by left. Qed.
Lemma t5287:TE.vtyp 5287%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 12 right. by left. Qed.
Lemma t5288:TE.vtyp 5288%num te=Fuint 1.
Proof. apply (RFJointWalkTypes.typed snap). unfold RFJointWalkTypes.targets. do 13 right. by left. Qed.
Lemma detects4953:size (Store.acc 4298%num s)=3 ->
 Store.acc 4953%num s=[::true] -> Store.acc 4298%num s=from_nat 3 4.
Proof.
 have [_ E4953]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4953)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?T.value_ref !T.value_literal in E4953. cbn [LoFirrtl.type_of_fexpr] in E4953.
 rewrite t4298 in E4953.
 rewrite E4953. move: (Store.acc 4298%num s)=>b H.
 have M:=listed _ _ H.
 have Test:all (fun v=> (v==from_nat 3 4) || (v!=from_nat 3 4)) (words 3) by vm_compute;reflexivity.
 destruct b as [|a [|b [|c [|d tail]]]];try discriminate.
 by destruct a,b,c;vm_compute;intros;try discriminate.
Qed.
Lemma detects5059:size (Store.acc 4298%num s)=3 ->
 is_zero (Store.acc 5059%num s)=false -> Store.acc 4298%num s=from_nat 3 2.
Proof.
 have [_ E5059]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5059)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?T.value_ref !T.value_literal in E5059. cbn [LoFirrtl.type_of_fexpr] in E5059.
 rewrite t4298 in E5059.
 rewrite E5059. move: (Store.acc 4298%num s)=>b H.
 have M:=listed _ _ H.
 have Test:all (fun v=> (v==from_nat 3 2) || (v!=from_nat 3 2)) (words 3) by vm_compute;reflexivity.
 destruct b as [|a [|b [|c [|d tail]]]];try discriminate.
 by destruct a,b,c;vm_compute;intros;try discriminate.
Qed.
Definition success s:=is_zero (Store.acc 5093%num s)=false /\
 is_zero (Store.acc 5005%num s)=true /\ is_zero (Store.acc 5109%num s)=true /\
 is_zero (Store.acc 5116%num s)=false /\ is_zero (Store.acc 5132%num s)=true.
Theorem entering: Store.acc 4298%num s=from_nat 3 2 ->
 C.fit (Fuint 3) (Store.acc 4297%num s)=from_nat 3 4 -> success s.
Proof.
 move=> Cold.
 have [_ E5017]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5017)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?T.value_ref !T.value_literal in E5017. cbn [LoFirrtl.type_of_fexpr] in E5017.
 rewrite t4298 in E5017.
 have [_ E5042]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5042)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?T.value_ref !T.value_literal in E5042. cbn [LoFirrtl.type_of_fexpr] in E5042.
 rewrite t4298 in E5042.
 have [_ E5059]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5059)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?T.value_ref !T.value_literal in E5059. cbn [LoFirrtl.type_of_fexpr] in E5059.
 rewrite t4298 in E5059.
 have [_ E4297]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4297)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E4297. cbn [LoFirrtl.type_of_fexpr] in E4297.
 rewrite t5039 t5038 in E4297.
 have [_ E5038]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5038)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5038. cbn [LoFirrtl.type_of_fexpr] in E5038.
 rewrite t5057 t5056 in E5038.
 have [_ E5056]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5056)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5056. cbn [LoFirrtl.type_of_fexpr] in E5056.
 rewrite t5070 t5069 in E5056.
 have [_ E5070]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5070)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5070. cbn [LoFirrtl.type_of_fexpr] in E5070.
 rewrite t5099 t4298 in E5070.
 have [_ E5099]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5099)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5099. cbn [LoFirrtl.type_of_fexpr] in E5099.
 rewrite t5107 in E5099.
 have [_ E5107]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5107)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5107. cbn [LoFirrtl.type_of_fexpr] in E5107.
 rewrite t5115 t5114 in E5107.
 have [_ E5115]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5115)) Logic.eq_refl.
 rewrite T.value_mux ?T.value_ref !T.value_literal in E5115. cbn [LoFirrtl.type_of_fexpr] in E5115.
 have [_ E5114]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5114)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5114. cbn [LoFirrtl.type_of_fexpr] in E5114.
 rewrite t5126 t4298 in E5114.
 have [_ E5126]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5126)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5126. cbn [LoFirrtl.type_of_fexpr] in E5126.
 rewrite t5133 in E5126.
 rewrite E4297 E5038 E5056 E5070 E5099 E5107 E5115 E5114 E5126 E5017 E5042 E5059 Cold.
 unfold success.
 case H5093:(is_zero (Store.acc 5093%num s));try discriminate.
 case H5005:(is_zero (Store.acc 5005%num s));try discriminate.
 case H5109:(is_zero (Store.acc 5109%num s));try discriminate.
 2: by case:(is_zero (Store.acc 5167%num s));discriminate.
 case H5116:(is_zero (Store.acc 5116%num s));try discriminate.
 case H5132:(is_zero (Store.acc 5132%num s));try discriminate.
 by move=> _;repeat split.
Qed.
End Run.
Print Assumptions entering.
End RFJointWalkSelect.
