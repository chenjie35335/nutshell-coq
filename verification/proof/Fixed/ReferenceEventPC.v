From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerSnapshot CSRZero PCRegisterCapture.
Module ReferenceEventPC.
Module S := CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportCircuit.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions := [::32493;85635;85636].
Definition statements := [::lo_module_0_stmt_32493;lo_module_0_stmt_85635;lo_module_0_stmt_85636].
Lemma listed : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounded : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire_type : TE.vtyp 11602%num S.base=Fuint 64.
Proof. vm_compute. reflexivity. Qed.
Lemma wire_frame : S.lookup 11602%num S.table=None.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending TE.vtyp S.base S.table.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof. rewrite -listed. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
 move=> i InList. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounded InList). Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation store := (C.current_values state).
Theorem pc_when_exception : is_zero (Store.acc 13534%num store)=false ->
 Store.acc 13843%num store=C.fit (Fuint 64) (Store.acc 11602%num store).
Proof.
 move=> Raised.
 have InputType := S.frame snap 11602%num wire_frame. rewrite wire_type in InputType.
 have Eq := S.nodes snap _ _ (member lo_module_0_stmt_32493 ltac:(by left)).
 have [SourceType Source] := CSRZero.CSRZero.node _ _ _ _ _ _ _ Eq Logic.eq_refl.
 change (TE.vtyp 19147%num te=TE.vtyp 11602%num te) in SourceType.
 change (Store.acc 19147%num store=C.fit (TE.vtyp 11602%num te) (Store.acc 11602%num store)) in Source.
 rewrite InputType in SourceType Source.
 have ZeroEq := S.nodes snap _ _ (member lo_module_0_stmt_85635 ltac:(right;by left)).
 have [ZeroType _] := CSRZero.CSRZero.node _ _ _ _ _ _ _ ZeroEq Logic.eq_refl.
 change (TE.vtyp 19146%num te=Fuint 64) in ZeroType.
 have OutEq := S.nodes snap _ _ (member lo_module_0_stmt_85636 ltac:(do 2 right;by left)).
 have [_ Out] := CSRZero.CSRZero.node _ _ _ _ _ _ _ OutEq Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in Out.
 cbn [LoFirrtl.type_of_fexpr] in Out.
 rewrite SourceType ZeroType !PCRegisterCapture.PCRegisterCapture.value_ref Raised in Out.
 rewrite maxnn Nat.max_id subnn zext0 in Out.
 rewrite Out Source. exact (fit_idempotent 64 _).
Qed.
End Current.
Print Assumptions pc_when_exception.
End ReferenceEventPC.
