From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances LoExpressionFacts.
From NutFixed Require Import UpdatedStatic CheckerSnapshot.

From NutProof Require Import ParameterizedRFTransitionCone X0ConnectionEquations.
From NutFixed Require Import CheckerRows CSRZero.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CheckerRows.CheckerRows.
Module AddressBindings.
Definition positions := [::98518;99303;101712;102460;94194;93014;93336;92678;91649;91650;91651;91652;91653;91654;92384;91676;91687;85815;88504;90186;91565;91566;91567;91568;91569;91570;92377;91592;91603;85812;88501;90183;91481;91482;91483;91484;91485;91486;92370;91508;91519;85809;88498;90180].
Definition statements := [::lo_module_0_stmt_98518;lo_module_0_stmt_99303;lo_module_0_stmt_101712;lo_module_0_stmt_102460;lo_module_0_stmt_94194;lo_module_0_stmt_93014;lo_module_0_stmt_93336;lo_module_0_stmt_92678;lo_module_0_stmt_91649;lo_module_0_stmt_91650;lo_module_0_stmt_91651;lo_module_0_stmt_91652;lo_module_0_stmt_91653;lo_module_0_stmt_91654;lo_module_0_stmt_92384;lo_module_0_stmt_91676;lo_module_0_stmt_91687;lo_module_0_stmt_85815;lo_module_0_stmt_88504;lo_module_0_stmt_90186;lo_module_0_stmt_91565;lo_module_0_stmt_91566;lo_module_0_stmt_91567;lo_module_0_stmt_91568;lo_module_0_stmt_91569;lo_module_0_stmt_91570;lo_module_0_stmt_92377;lo_module_0_stmt_91592;lo_module_0_stmt_91603;lo_module_0_stmt_85812;lo_module_0_stmt_88501;lo_module_0_stmt_90183;lo_module_0_stmt_91481;lo_module_0_stmt_91482;lo_module_0_stmt_91483;lo_module_0_stmt_91484;lo_module_0_stmt_91485;lo_module_0_stmt_91486;lo_module_0_stmt_92370;lo_module_0_stmt_91508;lo_module_0_stmt_91519;lo_module_0_stmt_85809;lo_module_0_stmt_88498;lo_module_0_stmt_90180].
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
