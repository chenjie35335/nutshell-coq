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
From NutFixed Require Import RFPortJointBits RFPortJointNoAGates.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates CSRRead.
From NutProof Require Import TypeFlowCertificates.
Module RFJointWBSelector.
Definition cone:=[::lo_module_0_stmt_11129;lo_module_0_stmt_11130;lo_module_0_stmt_11131;lo_module_0_stmt_11132;lo_module_0_stmt_11133;lo_module_0_stmt_11134;lo_module_0_stmt_11135;lo_module_0_stmt_11136;lo_module_0_stmt_11137;lo_module_0_stmt_11138;lo_module_0_stmt_11139;lo_module_0_stmt_11140;lo_module_0_stmt_11141;lo_module_0_stmt_11142;lo_module_0_stmt_11143;lo_module_0_stmt_11144;lo_module_0_stmt_11145;lo_module_0_stmt_11146;lo_module_0_stmt_11147;lo_module_0_stmt_11148;lo_module_0_stmt_11149;lo_module_0_stmt_11150;lo_module_0_stmt_11151;lo_module_0_stmt_11152;lo_module_0_stmt_11153;lo_module_0_stmt_11154;lo_module_0_stmt_11155;lo_module_0_stmt_11156;lo_module_0_stmt_11157;lo_module_0_stmt_11158;lo_module_0_stmt_11159;lo_module_0_stmt_11160;lo_module_0_stmt_11161].
Definition caps:=[::lo_module_0_stmt_11324;lo_module_0_stmt_11325;lo_module_0_stmt_11326;lo_module_0_stmt_11327;lo_module_0_stmt_11328;lo_module_0_stmt_11329;lo_module_0_stmt_11330;lo_module_0_stmt_11331;lo_module_0_stmt_11332;lo_module_0_stmt_11333].
Lemma stages:all (check_node dictionary) cone.
Proof. vm_compute;reflexivity. Qed.
Lemma keys:all (check_node dictionary) caps.
Proof. vm_compute;reflexivity. Qed.
Lemma ty:check_type_targets [::85771%num] (Fuint 4) (propagate_node_types cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Definition seed k:=[::(85771%num,(Fuint 4,from_nat 4 k))].
Definition guards:=[::(85770%num,0);(85769%num,3);(85768%num,1);(85767%num,2);(85766%num,4);(85764%num,5);(85762%num,6);(85760%num,7);(85758%num,8);(85757%num,9)].
Definition allowed:=[::2;4;6;7;8;9].
Definition ok k (g:VarOrder.T*nat):=V.check_value_target g.1 [::k==g.2] (V.run_value_flow (seed k) caps).
Lemma tags:all (fun k=>all (ok k) guards) allowed.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary cone caps.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma selector:TE.vtyp 85771%num te=Fuint 4.
Proof.
 apply (checked_type_targets_sound [::] cone [::85771%num] (Fuint 4) te).
 - constructor.
 - apply (formal_node_equations_give_type_equations choices phase [::] te s cone).
   exact (equations snap _ stages).
 - exact ty.
 - by left.
Qed.
Lemma control k:List.In k allowed -> Store.acc 85771%num s=from_nat 4 k ->
 forall x i,List.In (x,i) guards -> enabled s x=(k==i).
Proof.
 move=> K Eq x i G. have Facts:V.frontier_facts te s (seed k).
 { constructor;first exact (conj selector Eq). constructor. }
 have H:=N.all_list_member _ _ _ _ (N.all_list_member _ _ _ _ tags K) G.
 have Out:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ keys) H.
 change (Store.acc x s=[::k==i]) in Out.
 rewrite /enabled Out. by case:(k==i).
Qed.
End Runtime.
Print Assumptions control.
End RFJointWBSelector.
