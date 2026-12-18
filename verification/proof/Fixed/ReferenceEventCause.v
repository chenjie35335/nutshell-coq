From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerSnapshot CSRZero PCRegisterCapture.
Module ReferenceEventCause.
Module S := CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportCircuit.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions := [::85629;85633;85634].
Definition statements := [::lo_module_0_stmt_85629;lo_module_0_stmt_85633;lo_module_0_stmt_85634].
Lemma listed : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounded : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending TE.vtyp S.base S.table.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof. rewrite -listed. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
 move=> i InList. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounded InList). Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation store := (C.current_values state).
Theorem cause_when_exception :
 TE.vtyp 13540%num te=Fuint 64 -> TE.vtyp 13754%num te=Fuint 64 ->
 is_zero (Store.acc 13534%num store)=false ->
 Store.acc 13844%num store=C.fit (Fuint 64)
   (if is_zero (Store.acc 19152%num store) then Store.acc 13754%num store else Store.acc 13540%num store).
Proof.
 move=> SupervisorType MachineType Raised.
 have Eq := S.nodes snap _ _ (member lo_module_0_stmt_85629 ltac:(by left)).
 have [SourceType Source] := CSRZero.CSRZero.node _ _ _ _ _ _ _ Eq Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in SourceType.
 rewrite SupervisorType MachineType in SourceType.
 change (TE.vtyp 19149%num te=Fuint 64) in SourceType.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in Source.
 cbn [LoFirrtl.type_of_fexpr] in Source.
 rewrite SupervisorType MachineType !PCRegisterCapture.PCRegisterCapture.value_ref
   maxnn Nat.max_id subnn !zext0 in Source.
 have E0 := S.nodes snap _ _ (member lo_module_0_stmt_85633 ltac:(right;by left)).
 have [ZeroType _] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E0 Logic.eq_refl.
 change (TE.vtyp 19148%num te=Fuint 64) in ZeroType.
 have Eout := S.nodes snap _ _ (member lo_module_0_stmt_85634 ltac:(do 2 right;by left)).
 have [_ Out] := CSRZero.CSRZero.node _ _ _ _ _ _ _ Eout Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in Out.
 cbn [LoFirrtl.type_of_fexpr] in Out.
 rewrite SourceType ZeroType !PCRegisterCapture.PCRegisterCapture.value_ref Raised
   maxnn Nat.max_id subnn !zext0 in Out.
 rewrite Out Source. case: (is_zero (Store.acc 19152%num store)); exact (fit_idempotent 64 _).
Qed.
End Current.
Print Assumptions cause_when_exception.
End ReferenceEventCause.
