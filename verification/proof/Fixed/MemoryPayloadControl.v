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
From NutFixed Require Import RFPortJointSelect RFPortCSRFormat.
From NutFixed Require Import MemoryPayloadPlan MemoryPayloadTable.
Module MemoryPayloadControl.
Import CheckerRows.CheckerRows ForwardNodes CSRRead RFCSRFormat RFJointNoAGates RFJointClockPins RFJointBits MemoryPayloadPlan.
Definition range_c (p:bool):=if p then
 [::lo_module_0_stmt_11561;lo_module_0_stmt_11562;lo_module_0_stmt_11563;lo_module_0_stmt_11564;lo_module_0_stmt_11565;lo_module_0_stmt_11566;lo_module_0_stmt_11567;lo_module_0_stmt_11568;lo_module_0_stmt_11569;lo_module_0_stmt_11570;lo_module_0_stmt_11571;lo_module_0_stmt_11572;lo_module_0_stmt_11573;lo_module_0_stmt_11574;lo_module_0_stmt_11575;lo_module_0_stmt_11576;lo_module_0_stmt_11577] else
 [::lo_module_0_stmt_13108;lo_module_0_stmt_13109;lo_module_0_stmt_13110;lo_module_0_stmt_13111;lo_module_0_stmt_13112;lo_module_0_stmt_13113;lo_module_0_stmt_13114;lo_module_0_stmt_13115;lo_module_0_stmt_13116;lo_module_0_stmt_13117;lo_module_0_stmt_13118;lo_module_0_stmt_13119;lo_module_0_stmt_13120;lo_module_0_stmt_13121;lo_module_0_stmt_13122;lo_module_0_stmt_13123;lo_module_0_stmt_13124].
Definition range_i (p:bool):=if p then
 [::lo_module_0_stmt_11417;lo_module_0_stmt_11418;lo_module_0_stmt_11419;lo_module_0_stmt_11420;lo_module_0_stmt_11421;lo_module_0_stmt_11422] else
 [::lo_module_0_stmt_12964;lo_module_0_stmt_12965;lo_module_0_stmt_12966;lo_module_0_stmt_12967;lo_module_0_stmt_12968;lo_module_0_stmt_12969].
Definition nodes p (b:bool):=if b then range_c p else range_i p.
Definition register p (b:bool):=if b then MemoryPayloadTable.dest0 p else pick p 85433%num 84048%num.
Definition width (b:bool):=if b then 5 else 4.
Definition value f:=from_nat (width (small f)) (tag f).
Definition seed p f:=[::(register p (small f),(Fuint (width (small f)),value f))].
Lemma checked p b:all (check_node dictionary) (nodes p b).
Proof. destruct p,b;vm_compute;reflexivity. Qed.
Lemma tests p f:all (fun v=>V.check_value_target v [::v==choice p f]
 (V.run_value_flow (seed p f) (nodes p (small f)))) (ctrl p (small f)).
Proof. destruct p,f;vm_compute;reflexivity. Qed.
Definition pair (p:bool):=if p then lo_module_0_stmt_10962 else lo_module_0_stmt_12509.
Definition mode (p:bool):=if p then lo_module_0_stmt_10963 else lo_module_0_stmt_12510.
Lemma pair_node p:check_node dictionary (pair p).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma mode_node p:check_node dictionary (mode p).
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Lemma enabled_word (bits:seq bool) b: bits=[::b] -> ~~is_zero bits=b.
Proof. move=> ->. by case:b. Qed.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma size_register p b:TE.vtyp (register p b) te=Fuint (width b).
Proof.
 destruct b;first exact (MemoryPayloadTable.width_of snap p).
 exact (RFCSRFormat.types snap _ _ (t85415 p)).
Qed.
Lemma path p f:Store.acc (register p (small f)) s=value f ->
 RFJointSelect.selects s (branch p f) (Some (selected_wire p f)).
Proof.
 move=> Val. apply plan. move=> v M.
 have F:V.frontier_facts te s (seed p f).
 { constructor;first exact (conj (size_register _ _) Val). constructor. }
 have Test:=N.all_list_member _ _ _ _ (tests p f) M.
 have W:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s F (equations snap _ (checked p (small f))) Test.
 exact (enabled_word (Store.acc v s) (v==choice p f) W).
Qed.
Lemma mode_actual p a b:extract 1 0 (Store.acc (pick p 83858%num 83813%num) s)=[::a;b] ->
 enabled s (pick p 85479%num 84094%num)= ~~ (a && b).
Proof.
 move=> Bits. destruct p;cbn [pick] in Bits |- *.
 - have [T1 [Y _]]:=RFJointBits.raw snap 86119%num 83858%num 1 0 (pair_node true).
 have [_ D]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ (mode_node true))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in D.
 cbn [LoFirrtl.type_of_fexpr] in D. rewrite T1 Y Bits in D.
 by rewrite /enabled D;destruct a,b.

 - have [T1 [Y _]]:=RFJointBits.raw snap 84734%num 83813%num 1 0 (pair_node false).
 have [_ D]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ (mode_node false))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in D.
 cbn [LoFirrtl.type_of_fexpr] in D. rewrite T1 Y Bits in D.
 by rewrite /enabled D;destruct a,b.

Qed.
End Run.
Definition roots:=(@path,@mode_actual).
Print Assumptions roots.
End MemoryPayloadControl.
