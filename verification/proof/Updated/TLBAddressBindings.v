From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel LoRootInstances LoExpressionFacts.
From NutUpdated Require Import UpdatedStatic CheckerSnapshot.

From NutProof Require Import ParameterizedRFTransitionCone X0ConnectionEquations.
From NutUpdated Require Import CheckerRows CSRZero.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CheckerRows.CheckerRows.
Module AddressBindings.
Definition positions := [::98500;99285;101694;102442;94176;92996;93318;92660;91631;91632;91633;91634;91635;91636;92366;91658;91669;85797;88486;90168;91547;91548;91549;91550;91551;91552;92359;91574;91585;85794;88483;90165;91463;91464;91465;91466;91467;91468;92352;91490;91501;85791;88480;90162].
Definition statements := [::lo_module_0_stmt_98500;lo_module_0_stmt_99285;lo_module_0_stmt_101694;lo_module_0_stmt_102442;lo_module_0_stmt_94176;lo_module_0_stmt_92996;lo_module_0_stmt_93318;lo_module_0_stmt_92660;lo_module_0_stmt_91631;lo_module_0_stmt_91632;lo_module_0_stmt_91633;lo_module_0_stmt_91634;lo_module_0_stmt_91635;lo_module_0_stmt_91636;lo_module_0_stmt_92366;lo_module_0_stmt_91658;lo_module_0_stmt_91669;lo_module_0_stmt_85797;lo_module_0_stmt_88486;lo_module_0_stmt_90168;lo_module_0_stmt_91547;lo_module_0_stmt_91548;lo_module_0_stmt_91549;lo_module_0_stmt_91550;lo_module_0_stmt_91551;lo_module_0_stmt_91552;lo_module_0_stmt_92359;lo_module_0_stmt_91574;lo_module_0_stmt_91585;lo_module_0_stmt_85794;lo_module_0_stmt_88483;lo_module_0_stmt_90165;lo_module_0_stmt_91463;lo_module_0_stmt_91464;lo_module_0_stmt_91465;lo_module_0_stmt_91466;lo_module_0_stmt_91467;lo_module_0_stmt_91468;lo_module_0_stmt_92352;lo_module_0_stmt_91490;lo_module_0_stmt_91501;lo_module_0_stmt_85791;lo_module_0_stmt_88480;lo_module_0_stmt_90162].
Definition fields : seq (VarOrder.T * nat) := [::(4298%num,3);(3605%num,64);(3649%num,32);(3644%num,1);(3607%num,1);(10713%num,1);(10766%num,64);(10784%num,1);(10837%num,64);(10855%num,1);(10908%num,64);(3637%num,64);(1753%num,64);(1046%num,64);(8257%num,64);(9036%num,64);(9655%num,64);(10121%num,64);(10662%num,64);(12939%num,64);(10661%num,64);(10130%num,64);(10668%num,64);(12943%num,64);(10667%num,64);(10139%num,64);(10673%num,64);(12947%num,64);(10672%num,64)].
Lemma widths : all (fun p => check_wire S.table S.base p.1 p.2) fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma locations : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i => i < size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Definition supported (st:C.stmt) := match st with
 | Snode _ _ => true | Sfcnct v _ => ~~ (v \in C.reg_ids lo_module_0_stmts)
 | _ => false end.
Lemma support : all supported statements.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env.
Lemma pending st : List.In st statements -> List.In st nut_pending.
Proof.
 move=> M. unfold nut_pending,C.pending. apply List.filter_In. split.
 - rewrite -locations in M. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions);
   last exact M. move=> i InList. exact (N.all_list_member _ _ _ _ bounds InList).
 - have Ok := N.all_list_member _ _ _ _ support M.
   destruct st; try discriminate Ok; [reflexivity|exact Ok].
Qed.

Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 move=> H. have P := pending _ H. unfold nut_pending,C.pending in P.
 apply List.filter_In in P. exact (proj1 P).
Qed.
Local Opaque C.pending S.base S.table TE.vtyp.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Lemma typ v w : List.In (v,w) fields -> TE.vtyp v te = Fuint w.
Proof.
 move=> In. apply (wire snap). exact (N.all_list_member _ _ _ _ widths In).
Qed.
Lemma connected v x w : List.In (v,w) fields ->
 List.In (@Sfcnct VarOrder.T v (@Eref VarOrder.T x)) statements ->
 Store.acc v (C.current_values state) = C.fit (Fuint w) (Store.acc x (C.current_values state)).
Proof.
 move=> T H. have [word [V Fit]] := S.connections snap _ _ (pending _ H).
 change (Some (Store.acc x (C.current_values state)) = Some word) in V.
 by rewrite -(Some_inj V) (typ _ _ T) in Fit.
Qed.
Lemma copied v x w : TE.vtyp x te = Fuint w ->
 List.In (@Snode VarOrder.T v (@Eref VarOrder.T x)) statements ->
 Store.acc v (C.current_values state) = C.fit (Fuint w) (Store.acc x (C.current_values state)).
Proof.
 move=> T H. have [_ Fit] := CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ H)) Logic.eq_refl.
 cbn [L.type_of_fexpr] in Fit. by rewrite T value_ref in Fit.
Qed.
End Snapshot.
End AddressBindings.
