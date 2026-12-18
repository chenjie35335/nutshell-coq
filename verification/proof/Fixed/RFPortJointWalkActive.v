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
From NutFixed Require Import RFPortJointWalkActiveTypes RFPortJointTokenExitFacts.
From NutFixed Require Import RFPortJointWalkBranch.
Module RFJointWalkActive.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma m4297:check_node dictionary lo_module_0_stmt_97890.
Proof. vm_compute;reflexivity. Qed.
Lemma m5039:check_node dictionary lo_module_0_stmt_97716.
Proof. vm_compute;reflexivity. Qed.
Lemma m5203:check_node dictionary lo_module_0_stmt_97711.
Proof. vm_compute;reflexivity. Qed.
Lemma m5038:check_node dictionary lo_module_0_stmt_97876.
Proof. vm_compute;reflexivity. Qed.
Lemma m5057:check_node dictionary lo_module_0_stmt_97723.
Proof. vm_compute;reflexivity. Qed.
Lemma m5196:check_node dictionary lo_module_0_stmt_97722.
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
Lemma m5133:check_node dictionary lo_module_0_stmt_97792.
Proof. vm_compute;reflexivity. Qed.
Lemma m5069:check_node dictionary lo_module_0_stmt_97858.
Proof. vm_compute;reflexivity. Qed.
Lemma m5080:check_node dictionary lo_module_0_stmt_97845.
Proof. vm_compute;reflexivity. Qed.
Lemma m5090:check_node dictionary lo_module_0_stmt_97844.
Proof. vm_compute;reflexivity. Qed.
Lemma m5079:check_node dictionary lo_module_0_stmt_97855.
Proof. vm_compute;reflexivity. Qed.
Lemma m5085:check_node dictionary lo_module_0_stmt_97850.
Proof. vm_compute;reflexivity. Qed.
Lemma m5084:check_node dictionary lo_module_0_stmt_97854.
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
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. by left. Qed.
Lemma t4298:TE.vtyp 4298%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 1 right. by left. Qed.
Lemma t5038:TE.vtyp 5038%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 2 right. by left. Qed.
Lemma t5039:TE.vtyp 5039%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 3 right. by left. Qed.
Lemma t5056:TE.vtyp 5056%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 4 right. by left. Qed.
Lemma t5057:TE.vtyp 5057%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 5 right. by left. Qed.
Lemma t5069:TE.vtyp 5069%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 6 right. by left. Qed.
Lemma t5070:TE.vtyp 5070%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 7 right. by left. Qed.
Lemma t5079:TE.vtyp 5079%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 8 right. by left. Qed.
Lemma t5080:TE.vtyp 5080%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 9 right. by left. Qed.
Lemma t5084:TE.vtyp 5084%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 10 right. by left. Qed.
Lemma t5085:TE.vtyp 5085%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 11 right. by left. Qed.
Lemma t5090:TE.vtyp 5090%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 12 right. by left. Qed.
Lemma t5099:TE.vtyp 5099%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 13 right. by left. Qed.
Lemma t5107:TE.vtyp 5107%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 14 right. by left. Qed.
Lemma t5114:TE.vtyp 5114%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 15 right. by left. Qed.
Lemma t5115:TE.vtyp 5115%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 16 right. by left. Qed.
Lemma t5126:TE.vtyp 5126%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 17 right. by left. Qed.
Lemma t5133:TE.vtyp 5133%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 18 right. by left. Qed.
Lemma t5196:TE.vtyp 5196%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 19 right. by left. Qed.
Lemma t5203:TE.vtyp 5203%num te=Fuint 3.
Proof. apply (RFJointWalkActiveTypes.typed snap). unfold RFJointWalkActiveTypes.targets. do 20 right. by left. Qed.
Definition in_walk (w:bits):=w=from_nat 3 1 \/ w=from_nat 3 2.
Theorem previous :
 size (Store.acc 4298%num s)=3 ->
 in_walk (C.fit (Fuint 3) (Store.acc 4297%num s)) ->
 (Store.acc 4298%num s=zeros 3 /\ is_zero (Store.acc 5204%num s)=false) \/
 (in_walk (Store.acc 4298%num s) /\
    (Store.acc 4298%num s=from_nat 3 2 -> RFJointWalkBranch.returned s=false)).
Proof.
 have [_ E4297]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4297)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E4297. cbn [LoFirrtl.type_of_fexpr] in E4297.
 rewrite t5039 t5038 in E4297.
 have [_ E5039]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5039)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5039. cbn [LoFirrtl.type_of_fexpr] in E5039.
 rewrite t5203 in E5039.
 have [_ E5203]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5203)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5203. cbn [LoFirrtl.type_of_fexpr] in E5203.
 rewrite t4298 in E5203.
 have [_ E5038]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5038)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5038. cbn [LoFirrtl.type_of_fexpr] in E5038.
 rewrite t5057 t5056 in E5038.
 have [_ E5057]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5057)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5057. cbn [LoFirrtl.type_of_fexpr] in E5057.
 rewrite t5196 in E5057.
 have [_ E5196]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5196)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5196. cbn [LoFirrtl.type_of_fexpr] in E5196.
 rewrite t4298 in E5196.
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
 have [_ E5133]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5133)) Logic.eq_refl.
 rewrite T.value_mux ?T.value_ref !T.value_literal in E5133. cbn [LoFirrtl.type_of_fexpr] in E5133.
 have [_ E5069]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5069)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5069. cbn [LoFirrtl.type_of_fexpr] in E5069.
 rewrite t5080 t5079 in E5069.
 have [_ E5080]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5080)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5080. cbn [LoFirrtl.type_of_fexpr] in E5080.
 rewrite t5090 in E5080.
 have [_ E5090]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5090)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5090. cbn [LoFirrtl.type_of_fexpr] in E5090.
 rewrite t4298 in E5090.
 have [_ E5079]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5079)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5079. cbn [LoFirrtl.type_of_fexpr] in E5079.
 rewrite t5085 t5084 in E5079.
 have [_ E5085]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5085)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5085. cbn [LoFirrtl.type_of_fexpr] in E5085.
 rewrite t4298 in E5085.
 have [_ E5084]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5084)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5084. cbn [LoFirrtl.type_of_fexpr] in E5084.
 rewrite t4298 in E5084.
 have [_ E5017]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5017)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?T.value_ref !T.value_literal in E5017. cbn [LoFirrtl.type_of_fexpr] in E5017.
 rewrite t4298 in E5017.
 have [_ E5042]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5042)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?T.value_ref !T.value_literal in E5042. cbn [LoFirrtl.type_of_fexpr] in E5042.
 rewrite t4298 in E5042.
 have [_ E5059]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5059)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?T.value_ref !T.value_literal in E5059. cbn [LoFirrtl.type_of_fexpr] in E5059.
 rewrite t4298 in E5059.
 rewrite E4297 E5039 E5203 E5038 E5057 E5196 E5056 E5070 E5099 E5107 E5115 E5114 E5126 E5133 E5069 E5080 E5090 E5079 E5085 E5084 E5017 E5042 E5059.
 unfold in_walk,RFJointWalkBranch.returned.
 move:(Store.acc 4298%num s)=>b Size Active.
 destruct b as [|a [|b [|c [|d tail]]]];try discriminate.
 destruct a,b,c.
 - exfalso. move:Active;
   case:(is_zero (Store.acc 5076%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5005%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5091%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5082%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5087%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5086%num s));try solve [case;discriminate];
   by case;discriminate.
 - exfalso. move:Active;
   case:(is_zero (Store.acc 5076%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5005%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5091%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5082%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5087%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5086%num s));try solve [case;discriminate];
   by case;discriminate.
 - exfalso. move:Active;
   case:(is_zero (Store.acc 5076%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5005%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5091%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5082%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5087%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5086%num s));try solve [case;discriminate];
   by case;discriminate.
 - right. split; first by left. discriminate.
 - exfalso. move:Active;
   case:(is_zero (Store.acc 5076%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5005%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5091%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5082%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5087%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5086%num s));try solve [case;discriminate];
   by case;discriminate.
 - right. split; first by right. move=> _.
   case A:(is_zero (Store.acc 5093%num s));first reflexivity.
   case B:(is_zero (Store.acc 5005%num s));last reflexivity.
   rewrite A B in Active.
   case D:(is_zero (Store.acc 5109%num s));rewrite D in Active.
   + case E:(is_zero (Store.acc 5116%num s));first reflexivity.
     case G:(is_zero (Store.acc 5132%num s));first reflexivity.
     rewrite E G in Active. by case:Active;discriminate.
   + case G:(is_zero (Store.acc 5167%num s));first reflexivity.
     rewrite G in Active. by case:Active;discriminate.
 - exfalso. move:Active;
   case:(is_zero (Store.acc 5076%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5005%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5091%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5082%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5087%num s));try solve [case;discriminate];
   case:(is_zero (Store.acc 5086%num s));try solve [case;discriminate];
   by case;discriminate.
 - left. split; first reflexivity.
   case Pick:(is_zero (Store.acc 5204%num s));last reflexivity.
   rewrite Pick in Active. case:(is_zero (Store.acc 5199%num s)) Active=>[[]|[]];discriminate.
Qed.
End Run.
Print Assumptions previous.
End RFJointWalkActive.
