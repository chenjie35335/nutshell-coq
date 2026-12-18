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
From NutFixed Require Import RFPortJointWalkBranch RFPortJointWalkSelect.
From NutFixed Require Import RFPortJointWalkFlagTypes RFPortJointWalkActive.
From NutFixed Require Import RFPortJointWalkFlagCone RFPortJointWalkGate RFPortJointExitBuffer.
Module RFJointWalkFour.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma m4297:check_node dictionary lo_module_0_stmt_97890.
Proof. vm_compute;reflexivity. Qed.
Lemma m5038:check_node dictionary lo_module_0_stmt_97876.
Proof. vm_compute;reflexivity. Qed.
Lemma m5056:check_node dictionary lo_module_0_stmt_97866.
Proof. vm_compute;reflexivity. Qed.
Lemma m5069:check_node dictionary lo_module_0_stmt_97858.
Proof. vm_compute;reflexivity. Qed.
Lemma m5079:check_node dictionary lo_module_0_stmt_97855.
Proof. vm_compute;reflexivity. Qed.
Lemma m5085:check_node dictionary lo_module_0_stmt_97850.
Proof. vm_compute;reflexivity. Qed.
Lemma m5017:check_node dictionary lo_module_0_stmt_97479.
Proof. vm_compute;reflexivity. Qed.
Lemma m5042:check_node dictionary lo_module_0_stmt_97509.
Proof. vm_compute;reflexivity. Qed.
Lemma m5059:check_node dictionary lo_module_0_stmt_97510.
Proof. vm_compute;reflexivity. Qed.
Lemma m5076:check_node dictionary lo_module_0_stmt_97842.
Proof. vm_compute;reflexivity. Qed.
Lemma m5082:check_node dictionary lo_module_0_stmt_97846.
Proof. vm_compute;reflexivity. Qed.
Lemma m5087:check_node dictionary lo_module_0_stmt_97849.
Proof. vm_compute;reflexivity. Qed.
Lemma m5088:check_node dictionary lo_module_0_stmt_97848.
Proof. vm_compute;reflexivity. Qed.
Lemma p3604:chain S.table S.base regs 1 3604%num 76%num [::99334].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem held:
 Store.acc 4298%num s=from_nat 3 4 ->
 Store.acc 4288%num s=[::false] -> Store.acc 5222%num s=[::false] ->
 C.fit (Fuint 3) (Store.acc 4297%num s)=from_nat 3 4.
Proof.
 move=> Wait Empty Quiet.
 have Flush:Store.acc 3604%num s=[::false] by rewrite (path_value snap _ _ _ _ p3604) (RFJointExitBuffer.low snap).
 have [_ E4297]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4297)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E4297. cbn [LoFirrtl.type_of_fexpr] in E4297.
 rewrite (RFJointWalkActive.t5039 snap) (RFJointWalkActive.t5038 snap) in E4297.
 have [_ E5038]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5038)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5038. cbn [LoFirrtl.type_of_fexpr] in E5038.
 rewrite (RFJointWalkActive.t5057 snap) (RFJointWalkActive.t5056 snap) in E5038.
 have [_ E5056]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5056)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5056. cbn [LoFirrtl.type_of_fexpr] in E5056.
 rewrite (RFJointWalkActive.t5070 snap) (RFJointWalkActive.t5069 snap) in E5056.
 have [_ E5069]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5069)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5069. cbn [LoFirrtl.type_of_fexpr] in E5069.
 rewrite (RFJointWalkActive.t5080 snap) (RFJointWalkActive.t5079 snap) in E5069.
 have [_ E5079]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5079)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5079. cbn [LoFirrtl.type_of_fexpr] in E5079.
 rewrite (RFJointWalkActive.t5085 snap) (RFJointWalkActive.t5084 snap) in E5079.
 have [_ E5085]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5085)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5085. cbn [LoFirrtl.type_of_fexpr] in E5085.
 rewrite (RFJointWalkActive.t4298 snap) in E5085.
 have [_ E5017]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5017)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E5017. cbn [LoFirrtl.type_of_fexpr] in E5017.
 rewrite (RFJointWalkActive.t4298 snap) in E5017.
 have [_ E5042]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5042)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E5042. cbn [LoFirrtl.type_of_fexpr] in E5042.
 rewrite (RFJointWalkActive.t4298 snap) in E5042.
 have [_ E5059]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5059)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E5059. cbn [LoFirrtl.type_of_fexpr] in E5059.
 rewrite (RFJointWalkActive.t4298 snap) in E5059.
 have [_ E5076]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5076)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E5076. cbn [LoFirrtl.type_of_fexpr] in E5076.
 rewrite (RFJointWalkActive.t4298 snap) in E5076.
 have [_ E5082]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5082)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E5082. cbn [LoFirrtl.type_of_fexpr] in E5082.
 rewrite (RFJointWalkActive.t4298 snap) in E5082.
 have [_ E5087]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5087)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E5087. cbn [LoFirrtl.type_of_fexpr] in E5087.
 rewrite (RFJointWalkFlagCone.t5088 snap) (RFJointWalkFlagCone.t4288 snap) in E5087.
 have [_ E5088]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5088)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E5088. cbn [LoFirrtl.type_of_fexpr] in E5088.
 rewrite (RFJointWalkFlagCone.t5089 snap) (RFJointWalkFlagCone.t3604 snap) in E5088.
 rewrite E4297 E5038 E5056 E5069 E5079 E5085 E5017 E5042 E5059 E5076 E5082 E5087 E5088 (RFJointWalkGate.duplicate snap) Flush Wait Empty Quiet.
 reflexivity.
Qed.
End Run.
Print Assumptions held.
End RFJointWalkFour.
