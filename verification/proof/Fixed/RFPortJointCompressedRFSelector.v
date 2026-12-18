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
Module RFJointCompressedRFSelector.
Definition cone:=[::lo_module_0_stmt_11063;lo_module_0_stmt_11064;lo_module_0_stmt_11065;lo_module_0_stmt_11066;lo_module_0_stmt_11067;lo_module_0_stmt_11068;lo_module_0_stmt_11069;lo_module_0_stmt_11070;lo_module_0_stmt_11071;lo_module_0_stmt_11072;lo_module_0_stmt_11073;lo_module_0_stmt_11074;lo_module_0_stmt_11075;lo_module_0_stmt_11076;lo_module_0_stmt_11077;lo_module_0_stmt_11078;lo_module_0_stmt_11079;lo_module_0_stmt_11080;lo_module_0_stmt_11081;lo_module_0_stmt_11082;lo_module_0_stmt_11083;lo_module_0_stmt_11084;lo_module_0_stmt_11085;lo_module_0_stmt_11086;lo_module_0_stmt_11087;lo_module_0_stmt_11088;lo_module_0_stmt_11089;lo_module_0_stmt_11090;lo_module_0_stmt_11091;lo_module_0_stmt_11092;lo_module_0_stmt_11093;lo_module_0_stmt_11094;lo_module_0_stmt_11095].
Definition caps:=[::lo_module_0_stmt_11264;lo_module_0_stmt_11265;lo_module_0_stmt_11266;lo_module_0_stmt_11267;lo_module_0_stmt_11268;lo_module_0_stmt_11269;lo_module_0_stmt_11270;lo_module_0_stmt_11271;lo_module_0_stmt_11272;lo_module_0_stmt_11273].
Lemma stages:all (check_node dictionary) cone.
Proof. vm_compute;reflexivity. Qed.
Lemma keys:all (check_node dictionary) caps.
Proof. vm_compute;reflexivity. Qed.
Lemma ty:check_type_targets [::85831%num] (Fuint 4) (propagate_node_types cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Definition seed k:=[::(85831%num,(Fuint 4,from_nat 4 k))].
Definition guards:=[::(85830%num,0);(85829%num,3);(85828%num,1);(85827%num,2);(85826%num,4);(85825%num,5);(85823%num,6);(85821%num,7);(85820%num,8);(85819%num,9)].
Definition allowed:=[::2;4;6;7;8;9].
Definition ok k (g:VarOrder.T*nat):=V.check_value_target g.1 [::k==g.2] (V.run_value_flow (seed k) caps).
Lemma tags:all (fun k=>all (ok k) guards) allowed.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary cone caps.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma selector:TE.vtyp 85831%num te=Fuint 4.
Proof.
 apply (checked_type_targets_sound [::] cone [::85831%num] (Fuint 4) te).
 - constructor.
 - apply (formal_node_equations_give_type_equations choices phase [::] te s cone).
   exact (equations snap _ stages).
 - exact ty.
 - by left.
Qed.
Lemma control k:List.In k allowed -> Store.acc 85831%num s=from_nat 4 k ->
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
End RFJointCompressedRFSelector.
