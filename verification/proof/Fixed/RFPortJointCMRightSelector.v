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
Module RFJointCMRightSelector.
Definition cone:=[::lo_module_0_stmt_11096;lo_module_0_stmt_11097;lo_module_0_stmt_11098;lo_module_0_stmt_11099;lo_module_0_stmt_11100;lo_module_0_stmt_11101;lo_module_0_stmt_11102;lo_module_0_stmt_11103;lo_module_0_stmt_11104;lo_module_0_stmt_11105;lo_module_0_stmt_11106;lo_module_0_stmt_11107;lo_module_0_stmt_11108;lo_module_0_stmt_11109;lo_module_0_stmt_11110;lo_module_0_stmt_11111;lo_module_0_stmt_11112;lo_module_0_stmt_11113;lo_module_0_stmt_11114;lo_module_0_stmt_11115;lo_module_0_stmt_11116;lo_module_0_stmt_11117;lo_module_0_stmt_11118;lo_module_0_stmt_11119;lo_module_0_stmt_11120;lo_module_0_stmt_11121;lo_module_0_stmt_11122;lo_module_0_stmt_11123;lo_module_0_stmt_11124;lo_module_0_stmt_11125;lo_module_0_stmt_11126;lo_module_0_stmt_11127;lo_module_0_stmt_11128].
Definition caps:=[::lo_module_0_stmt_11295;lo_module_0_stmt_11296;lo_module_0_stmt_11297;lo_module_0_stmt_11298;lo_module_0_stmt_11299;lo_module_0_stmt_11300;lo_module_0_stmt_11301;lo_module_0_stmt_11302;lo_module_0_stmt_11303;lo_module_0_stmt_11304].
Lemma stages:all (check_node dictionary) cone.
Proof. vm_compute;reflexivity. Qed.
Lemma keys:all (check_node dictionary) caps.
Proof. vm_compute;reflexivity. Qed.
Lemma ty:check_type_targets [::85800%num] (Fuint 3) (propagate_node_types cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Definition seed k:=[::(85800%num,(Fuint 3,from_nat 3 k))].
Definition guards:=[::(85799%num,0);(85798%num,3);(85797%num,1);(85796%num,2);(85795%num,4);(85794%num,5);(85793%num,6);(85792%num,7);(85791%num,8);(85790%num,9)].
Definition allowed:=[::0;2;5].
Definition ok k (g:VarOrder.T*nat):=V.check_value_target g.1 [::k==g.2] (V.run_value_flow (seed k) caps).
Lemma tags:all (fun k=>all (ok k) guards) allowed.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary cone caps.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma selector:TE.vtyp 85800%num te=Fuint 3.
Proof.
 apply (checked_type_targets_sound [::] cone [::85800%num] (Fuint 3) te).
 - constructor.
 - apply (formal_node_equations_give_type_equations choices phase [::] te s cone).
   exact (equations snap _ stages).
 - exact ty.
 - by left.
Qed.
Lemma control k:List.In k allowed -> Store.acc 85800%num s=from_nat 3 k ->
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
End RFJointCMRightSelector.
