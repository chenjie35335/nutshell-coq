From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerSnapshot CSRZero PCRegisterCapture.
Module ReferenceEventInstruction.
Module S := CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportCircuit.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions := [::26307;26308;26309;85637;85638].
Definition statements := [::lo_module_0_stmt_26307;lo_module_0_stmt_26308;lo_module_0_stmt_26309;lo_module_0_stmt_85637;lo_module_0_stmt_85638].
Lemma listed : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounded : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire_type : TE.vtyp 11611%num S.base=Fuint 32.
Proof. vm_compute. reflexivity. Qed.
Lemma wire_frame : S.lookup 11611%num S.table=None.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending TE.vtyp S.base S.table.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof. rewrite -listed. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
 move=> i InList. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounded InList). Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation store := (C.current_values state).
Theorem instruction_when_exception : is_zero (Store.acc 13534%num store)=false ->
 Store.acc 13842%num store=C.fit (Fuint 64) (zext 32 (Store.acc 19145%num store)).
Proof.
 move=> Raised.
 have InputType := S.frame snap 11611%num wire_frame. rewrite wire_type in InputType.
 have E1 := S.nodes snap _ _ (member lo_module_0_stmt_26307 ltac:(by left)).
 have [T1 _] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E1 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1.
 rewrite InputType in T1. change (TE.vtyp 75729%num te=Fuint 32) in T1.
 have E2 := S.nodes snap _ _ (member lo_module_0_stmt_26308 ltac:(right;by left)).
 have [T2 _] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E2 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T2. rewrite T1 in T2.
 change (TE.vtyp 75728%num te=Fuint 32) in T2.
 have E3 := S.nodes snap _ _ (member lo_module_0_stmt_26309 ltac:(do 2 right;by left)).
 have [SourceType _] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E3 Logic.eq_refl.
 change (TE.vtyp 19145%num te=TE.vtyp 75728%num te) in SourceType.
 rewrite T2 in SourceType.
 have E0 := S.nodes snap _ _ (member lo_module_0_stmt_85637 ltac:(do 3 right;by left)).
 have [ZeroType _] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E0 Logic.eq_refl.
 change (TE.vtyp 19144%num te=Fuint 64) in ZeroType.
 have Eout := S.nodes snap _ _ (member lo_module_0_stmt_85638 ltac:(do 4 right;by left)).
 have [_ Out] := CSRZero.CSRZero.node _ _ _ _ _ _ _ Eout Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in Out.
 cbn [LoFirrtl.type_of_fexpr] in Out.
 rewrite SourceType ZeroType !PCRegisterCapture.PCRegisterCapture.value_ref Raised in Out.
 rewrite Out. reflexivity.
Qed.
End Current.
Print Assumptions instruction_when_exception.
End ReferenceEventInstruction.
