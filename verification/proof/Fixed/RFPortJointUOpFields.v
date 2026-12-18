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
From NutProof Require Import ValueFlowTypedTargets TypeFlowCertificates ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortCSRFormat RFPortCSRImmediate RFPortForwardDecode.
From NutFixed Require Import RFPortJointBits RFPortJointPacket RFPortJointSelect RFPortJointFormat RFPortJointUOpKind.
Module RFJointUOpFields.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFCSRFormat RFForwardDecode.
Definition initial p := [::((pick p 85433%num 84048%num),(Fuint 4,from_nat 4 6))].
Lemma regctrl p :
 VT.check_typed_value_target (pick p 85455%num 84070%num) (Fuint 1) [::true] (V.run_value_flow (initial p) (controls p)) &&
 V.check_value_target (pick p 85728%num 84343%num) [::true] (V.run_value_flow (initial p) (controls p)).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma kind2 p : V.check_value_target (pick p 85378%num 83992%num) [::true] (V.run_value_flow (initial p) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma select2 p : V.check_value_target (pick p 85726%num 84341%num) [::false] (V.run_value_flow (initial p) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Definition conditions:=[::85670%num;85672%num;85674%num;85676%num;85678%num;85680%num].
Lemma known:all (fun v=>V.check_value_target v [::v==85672%num] (V.run_value_flow (initial true) (control true))) conditions.
Proof. vm_compute;reflexivity. Qed.
Lemma m85456:check_node dictionary lo_module_0_stmt_11633.
Proof. vm_compute;reflexivity. Qed.
Lemma m85457:check_node dictionary lo_module_0_stmt_11632.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs controls control path5.
Local Opaque V.check_value_target V.run_value_flow.
Lemma known_one v: List.In v conditions ->
 V.check_value_target v [::v==85672%num] (V.run_value_flow (initial true) (control true))=true.
Proof. move=> M. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ known M). Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma useU x b:
 Store.acc 85433%num s=from_nat 4 6 ->
 V.check_value_target x [::b] (V.run_value_flow (initial true) (control true)) ->
 Store.acc x s=[::b].
Proof.
 move=> Kind Cert.
 have Facts:V.frontier_facts te s (initial true).
 { constructor; first exact (conj (types snap _ _ (t85415 true)) Kind). constructor. }
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ (RFCSRFormat.valid true)) Cert).
Qed.
Lemma path out:Store.acc 85433%num s=from_nat 4 6 ->
 extract 6 0 (Store.acc 83858%num s)=RFJointUOpKind.opcode out ->
 RFJointPacket.path true RFJointFormat.Upper s.
Proof.
 move=> K Bits. have Low:extract 1 0 (Store.acc 83858%num s)=[::true;true].
 { have Small:=f_equal (low 2) Bits. rewrite -(@low_as_extract 7 _ Logic.eq_refl) (low_low _ (Logic.eq_refl true:2<=7)) in Small.
   rewrite -(@low_as_extract 2 _ Logic.eq_refl). rewrite Small. unfold RFJointUOpKind.opcode. by case:(RFJointUOpKind.pc out). }
 have [T1 V1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (RFCSRImmediate.n86101 true))).
 have [_ V2]:=read snap _ _ (RFCSRImmediate.n85461 true) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in V2.
 cbn [ref E.type_of_fexpr num] in V2.
 change (extract 1 0 (Store.acc 83858%num s)=[::true;true]) in Low.
 have X:extract 1 0 (Store.acc (pick true 83858%num 83813%num) s)=[::true;true]:=Low.
 rewrite T1 V1 X in V2.
 have D:forall v,List.In v conditions -> Store.acc v s=[::v==85672%num].
 { move=> v Member. exact (useU v (v==85672%num) K (known_one v Member)). }
 split;first exact (f_equal (fun b=> ~~is_zero b) V2).
 apply RFJointSelect.first;last (apply RFJointSelect.off;exact (f_equal (fun b=> ~~is_zero b) (D 85670%num ltac:(by left)))).
 apply RFJointSelect.second;last (apply RFJointSelect.on;exact (f_equal (fun b=> ~~is_zero b) (D 85672%num ltac:(do 1 right;by left)))).
 apply RFJointSelect.first;last (apply RFJointSelect.off;exact (f_equal (fun b=> ~~is_zero b) (D 85674%num ltac:(do 2 right;by left)))).
 apply RFJointSelect.first;last (apply RFJointSelect.off;exact (f_equal (fun b=> ~~is_zero b) (D 85676%num ltac:(do 3 right;by left)))).
 apply RFJointSelect.first;last (apply RFJointSelect.off;exact (f_equal (fun b=> ~~is_zero b) (D 85678%num ltac:(do 4 right;by left)))).
 apply RFJointSelect.off. exact (f_equal (fun b=> ~~is_zero b) (D 85680%num ltac:(do 5 right;by left))).
Qed.
End Runtime.
Print Assumptions path.
End RFJointUOpFields.
