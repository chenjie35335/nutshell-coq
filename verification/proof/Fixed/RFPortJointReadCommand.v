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
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits RFPortJointLaunch.
From NutFixed Require Import RFPortJointClockPins RFPortJointEntry RFPortJointClockEX RFPortJointBits RFPortJointLaunch.
Module RFJointReadCommand.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits.
Lemma p105:chain S.table S.base regs 1 105%num 80196%num [::93894;23192;18530].
Proof. vm_compute;reflexivity. Qed.
Lemma t105:check_wire S.table S.base 105%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p99:chain S.table S.base regs 4 99%num 80193%num [::93897;23195;18533].
Proof. vm_compute;reflexivity. Qed.
Lemma t99:check_wire S.table S.base 99%num 4.
Proof. vm_compute;reflexivity. Qed.
Lemma t80193:check_wire S.table S.base 80193%num 4.
Proof. vm_compute;reflexivity. Qed.
Lemma t80169:check_wire S.table S.base 80169%num 7.
Proof. vm_compute;reflexivity. Qed.
Lemma m80467:check_node dictionary lo_module_0_stmt_18026.
Proof. vm_compute;reflexivity. Qed.
Lemma m80734:check_node dictionary lo_module_0_stmt_17923.
Proof. vm_compute;reflexivity. Qed.
Lemma m80510:check_node dictionary lo_module_0_stmt_17924.
Proof. vm_compute;reflexivity. Qed.
Definition positions:=[::18219].
Definition ss:=[::lo_module_0_stmt_18219].
Lemma outside:~~ KeyTrie.seen 80193%num regs.
Proof. vm_compute;reflexivity. Qed.
Definition selected:=[::lo_module_0_stmt_101590;lo_module_0_stmt_101591;
 lo_module_0_stmt_101605;lo_module_0_stmt_101606;lo_module_0_stmt_101607;lo_module_0_stmt_101608;
 lo_module_0_stmt_101609;lo_module_0_stmt_101610].
Lemma checked:all (check_node dictionary) selected.
Proof. vm_compute;reflexivity. Qed.
Definition seed:=[::(99%num,(Fuint 4,zeros 4));(105%num,(Fuint 1,[::true]))].
Lemma result:
 let table:=V.run_value_flow seed selected in
 V.check_value_target 1835%num [::true] table && V.check_value_target 1852%num [::false] table.
Proof. vm_compute;reflexivity. Qed.
Lemma locations : CheckerWiring.select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem commands :
 Store.acc 80196%num s=[::true] -> extract 3 3 (Store.acc 80169%num s)=[::false] ->
 Store.acc 1835%num s=[::true] /\ Store.acc 1852%num s=[::false].
Proof.
 move=> V0 Op.
 have [Tag [Field _]]:=raw snap 80734%num 80169%num 3 3 m80734.
 have [_ A]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80510)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in A. cbn [LoFirrtl.type_of_fexpr] in A.
 rewrite (wire snap _ _ RFJointLaunch.t80174) Tag Field Op in A.
 have Low:Store.acc 80510%num s=[::false].
 { rewrite A. change (C.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) (Store.acc 80174%num s) [::false])=[::false]).
   rewrite RFJointEntry.comm. exact (RFJointClockEX.off _). }
 have [B Y]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80467)) Logic.eq_refl.
 rewrite T.value_mux T.value_ref !T.value_literal Low in Y.
 have T80467:TE.vtyp 80467%num te=Fuint 1 by exact B.
 have Z80467:Store.acc 80467%num s=[::false] by exact Y.
 have [z [E Save]]:=S.connections snap _ _ (connection_pending _ _ (member lo_module_0_stmt_18219 ltac:(by left)) outside).
 change (Some (LoFirrtl.eunop_op (Upad 4) (TE.vtyp 80467%num te) (Store.acc 80467%num s))=Some z) in E.
 rewrite T80467 Z80467 in E.
 have Cmd:Store.acc 80193%num s=zeros 4 by rewrite Save (wire snap _ _ t80193) -(Some_inj E).
 have Facts:V.frontier_facts te s seed.
 { constructor;first by split;[exact (wire snap _ _ t99)|rewrite (path_value snap _ _ _ _ p99) Cmd].
   constructor;first by split;[exact (wire snap _ _ t105)|rewrite (path_value snap _ _ _ _ p105) V0].
   constructor. }
 have /andP[R W]:=result. have Eq:=equations snap _ checked.
 split.
 - exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq R).
 - exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq W).
Qed.
End Run.
Print Assumptions commands.
End RFJointReadCommand.
