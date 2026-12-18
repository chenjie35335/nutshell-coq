From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerSnapshot CSRZero PCRegisterCapture.
From NutFixed Require Import ReferenceEventInstruction ReferenceEventPC ReferenceEventCause CSRPortCauseTypes.
Module EventReplayIdle.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportCircuit.
Local Opaque lo_module_0_stmts C.pending TE.vtyp.
Module Instruction.
Import ReferenceEventInstruction.ReferenceEventInstruction.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation store := (C.current_values state).
Theorem idle:is_zero (Store.acc 13534%num store)=true ->Store.acc 13842%num store=zeros 64.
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
 have [ZeroType Zero] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E0 Logic.eq_refl.
 change (TE.vtyp 19144%num te=Fuint 64) in ZeroType.
 have Eout := S.nodes snap _ _ (member lo_module_0_stmt_85638 ltac:(do 4 right;by left)).
 have [_ Out] := CSRZero.CSRZero.node _ _ _ _ _ _ _ Eout Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in Out.
 cbn [LoFirrtl.type_of_fexpr] in Out.
 rewrite SourceType ZeroType !PCRegisterCapture.PCRegisterCapture.value_ref Raised in Out.
 change (Store.acc 19144%num store=zeros 64) in Zero. by rewrite Out Zero.
Qed.
End Current.
End Instruction.
Module PC.
Import ReferenceEventPC.ReferenceEventPC.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation store := (C.current_values state).
Theorem idle:is_zero (Store.acc 13534%num store)=true ->Store.acc 13843%num store=zeros 64.
Proof.
 move=> Raised.
 have InputType := S.frame snap 11602%num wire_frame. rewrite wire_type in InputType.
 have Eq := S.nodes snap _ _ (member lo_module_0_stmt_32493 ltac:(by left)).
 have [SourceType Source] := CSRZero.CSRZero.node _ _ _ _ _ _ _ Eq Logic.eq_refl.
 change (TE.vtyp 19147%num te=TE.vtyp 11602%num te) in SourceType.
 change (Store.acc 19147%num store=C.fit (TE.vtyp 11602%num te) (Store.acc 11602%num store)) in Source.
 rewrite InputType in SourceType Source.
 have ZeroEq := S.nodes snap _ _ (member lo_module_0_stmt_85635 ltac:(right;by left)).
 have [ZeroType Zero] := CSRZero.CSRZero.node _ _ _ _ _ _ _ ZeroEq Logic.eq_refl.
 change (TE.vtyp 19146%num te=Fuint 64) in ZeroType.
 have OutEq := S.nodes snap _ _ (member lo_module_0_stmt_85636 ltac:(do 2 right;by left)).
 have [_ Out] := CSRZero.CSRZero.node _ _ _ _ _ _ _ OutEq Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in Out.
 cbn [LoFirrtl.type_of_fexpr] in Out.
 rewrite SourceType ZeroType !PCRegisterCapture.PCRegisterCapture.value_ref Raised in Out.
 rewrite maxnn Nat.max_id subnn zext0 in Out.
 change (Store.acc 19146%num store=zeros 64) in Zero. by rewrite Out Zero.
Qed.
End Current.
End PC.
Module Cause.
Import ReferenceEventCause.ReferenceEventCause.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation store := (C.current_values state).
Theorem idle:is_zero (Store.acc 13534%num store)=true ->Store.acc 13844%num store=zeros 64.
Proof.
 move=> Raised.
 have [SupervisorType [MachineType _]]:=CSRPortCauseTypes.CSRPortCauseTypes.widths _ _ _ _ _ snap.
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
 have [ZeroType Zero] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E0 Logic.eq_refl.
 change (TE.vtyp 19148%num te=Fuint 64) in ZeroType.
 have Eout := S.nodes snap _ _ (member lo_module_0_stmt_85634 ltac:(do 2 right;by left)).
 have [_ Out] := CSRZero.CSRZero.node _ _ _ _ _ _ _ Eout Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in Out.
 cbn [LoFirrtl.type_of_fexpr] in Out.
 rewrite SourceType ZeroType !PCRegisterCapture.PCRegisterCapture.value_ref Raised
   maxnn Nat.max_id subnn !zext0 in Out.
 change (Store.acc 19148%num store=zeros 64) in Zero. by rewrite Out Zero.
Qed.
End Current.
End Cause.
Definition audit:=(@Instruction.idle,@PC.idle,@Cause.idle).
Print Assumptions audit.
End EventReplayIdle.
