From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection MscratchWriteOwnerZero LoExpressionFacts X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic CSRRegister CSRZero.

Module InterruptReport.
Module B := CSRRegister.CSRRegister.
Module Z := CSRZero.CSRZero.
Module W := MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module E := LoFormalExecutionFacts.LoFormalExecutionFacts.
Module F := LoFormalExpr.LoFormalExpr.
Module L := LoRFRegisterFacts.LoRFRegisterFacts.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module X := X0ConnectionEquations.X0ConnectionEquations.

(* CSR.scala captures the interrupt number only on a qualified interrupt.
   This is the gate before the two report registers, not the checker result. *)
Definition quiet s := is_zero (Store.acc (77854%num) s) = true.
Definition first s := Store.acc (76619%num) s = zeros 4.
Definition second s := Store.acc (76620%num) s = zeros 4.
Definition first_body := @Eref VarOrder.T (76621%num).
Definition second_body := @Eref VarOrder.T (76619%num).
Lemma capture : B.binding lo_module_0_stmts (76619%num) 4 (76043%num) 21572 22872 first_body.
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma delay : B.binding lo_module_0_stmts (76620%num) 4 (76043%num) 21573 22873 second_body.
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma frame :
 all (E.outside_targets (76619%num)) nut_pending /\
 all (E.outside_targets (76620%num)) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. by split. Qed.
Definition positions := [::21571;22555;22576;23222;93853;94238;93001;93323;92665;88483;88486;90168].
Definition statements := [::
 lo_module_0_stmt_21571; lo_module_0_stmt_22555; lo_module_0_stmt_22576;
 lo_module_0_stmt_23222; lo_module_0_stmt_93853; lo_module_0_stmt_94238;
 lo_module_0_stmt_93001; lo_module_0_stmt_93323; lo_module_0_stmt_92665;
 lo_module_0_stmt_88483; lo_module_0_stmt_88486; lo_module_0_stmt_90168].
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

Section Capture.
Variables (choices:F.invalid_choices) (phase:F.formal_phase) (te:TE.env) (s:Store.t).
Lemma qualified_zero :
 N.final_node_equation choices phase [::] te s (76621%num)
   (@Emux VarOrder.T (@Eref VarOrder.T (77854%num)) (@Eref VarOrder.T (77853%num))
     (@Econst VarOrder.T (Fuint 1) [::false])) ->
 quiet s -> is_zero (Store.acc (76621%num) s) = true.
Proof.
 move=> Eq Q. have [_ Value] := Z.node _ _ _ _ _ _ _ Eq Logic.eq_refl.
 rewrite Value. apply W.zero_fit. unfold C.value. simpl.
 unfold quiet in Q. rewrite Q. destruct (TE.vtyp (77853%num) te); try reflexivity.
 apply W.zero_zext. reflexivity.
Qed.

Lemma capture_edge known initial raw final :
 R.register_drives choices phase [::] lo_module_0_stmts (C.reg_ids lo_module_0_stmts)
   known s te initial = Some raw ->
 R.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final ->
 is_zero (Store.acc (76621%num) s) = true -> first final.
Proof.
 move=> Drives Fits Zero.
 have [At [Bound [Driver [DB [Member [Before [After Tail]]]]]]] := capture.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ DB) Driver in Drives.
 have [word [_ [Value Acc]]] := register_drives_connection_projection choices phase [::]
   _ _ _ _ _ _ _ _ _ _ Member Tail Drives.
 change (Some (Store.acc (76621%num) s) = Some word) in Value.
 rewrite (L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At in Fits.
 have Next := L.reset_and_fit_inactive_self choices phase [::] _ _ known s te raw final _ _ _ Before After Fits.
 unfold first. by rewrite Next Acc -(Some_inj Value) (is_zero_zeros Zero) Z.fit_zero.
Qed.
Lemma node_zero v x :
 N.final_node_equation choices phase [::] te s v (@Eref VarOrder.T x) ->
 is_zero (Store.acc x s) = true -> is_zero (Store.acc v s) = true.
Proof.
 move=> Eq Zero. have [_ A] := Z.node _ _ _ _ _ _ _ Eq Logic.eq_refl.
 rewrite A. apply W.zero_fit. exact Zero.
Qed.
Lemma wire_zero v x :
 X.final_connection_equation choices phase [::] te s v (@Eref VarOrder.T x) ->
 is_zero (Store.acc x s) = true -> is_zero (Store.acc v s) = true.
Proof.
 move=> [word [Eq A]] Zero. change (Some (Store.acc x s) = Some word) in Eq.
 rewrite A -(Some_inj Eq). exact (W.zero_fit _ _ Zero).
Qed.
Lemma out_zero v x :
 X.final_connection_equation choices phase [::] te s v (@Eref VarOrder.T x) ->
 TE.vtyp v te = Fuint 64 -> is_zero (Store.acc x s) = true -> Store.acc v s = zeros 64.
Proof.
 move=> [word [Eq A]] T Zero. change (Some (Store.acc x s) = Some word) in Eq.
 by rewrite A T -(Some_inj Eq) (is_zero_zeros Zero) Z.fit_zero.
Qed.
End Capture.
End InterruptReport.
