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
Module RFJointWalkRejected.
Import RFJointWalkSelect.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem rejected: Store.acc 4298%num s=from_nat 3 2 ->
 RFJointWalkBranch.returned s=true ->
 C.fit (Fuint 3) (Store.acc 4297%num s)=from_nat 3 5.
Proof.
 move=> Cold.
 have [_ E5017]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5017)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?T.value_ref !T.value_literal in E5017. cbn [LoFirrtl.type_of_fexpr] in E5017.
 rewrite (t4298 snap) in E5017.
 have [_ E5042]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5042)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?T.value_ref !T.value_literal in E5042. cbn [LoFirrtl.type_of_fexpr] in E5042.
 rewrite (t4298 snap) in E5042.
 have [_ E5059]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5059)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?T.value_ref !T.value_literal in E5059. cbn [LoFirrtl.type_of_fexpr] in E5059.
 rewrite (t4298 snap) in E5059.
 have [_ E4297]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4297)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E4297. cbn [LoFirrtl.type_of_fexpr] in E4297.
 rewrite (t5039 snap) (t5038 snap) in E4297.
 have [_ E5038]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5038)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5038. cbn [LoFirrtl.type_of_fexpr] in E5038.
 rewrite (t5057 snap) (t5056 snap) in E5038.
 have [_ E5056]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5056)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5056. cbn [LoFirrtl.type_of_fexpr] in E5056.
 rewrite (t5070 snap) (t5069 snap) in E5056.
 have [_ E5070]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5070)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5070. cbn [LoFirrtl.type_of_fexpr] in E5070.
 rewrite (t5099 snap) (t4298 snap) in E5070.
 have [_ E5099]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5099)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5099. cbn [LoFirrtl.type_of_fexpr] in E5099.
 rewrite (t5107 snap) in E5099.
 have [_ E5107]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5107)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5107. cbn [LoFirrtl.type_of_fexpr] in E5107.
 rewrite (t5115 snap) (t5114 snap) in E5107.
 have [_ E5115]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5115)) Logic.eq_refl.
 rewrite T.value_mux ?T.value_ref !T.value_literal in E5115. cbn [LoFirrtl.type_of_fexpr] in E5115.
 have [_ E5114]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5114)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5114. cbn [LoFirrtl.type_of_fexpr] in E5114.
 rewrite (t5126 snap) (t4298 snap) in E5114.
 have [_ E5126]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5126)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5126. cbn [LoFirrtl.type_of_fexpr] in E5126.
 rewrite (t5133 snap) in E5126.
 rewrite E4297 E5038 E5056 E5070 E5099 E5107 E5115 E5114 E5126 E5017 E5042 E5059 Cold.
 unfold RFJointWalkBranch.returned.
 case:(is_zero (Store.acc 5093%num s));first discriminate.
 case:(is_zero (Store.acc 5005%num s));last discriminate.
 case:(is_zero (Store.acc 5109%num s)).
 - case:(is_zero (Store.acc 5116%num s));first discriminate.
   by case:(is_zero (Store.acc 5132%num s));intros;try discriminate.
 - by case:(is_zero (Store.acc 5167%num s));intros;try discriminate.
Qed.
End Run.
Print Assumptions rejected.
End RFJointWalkRejected.
