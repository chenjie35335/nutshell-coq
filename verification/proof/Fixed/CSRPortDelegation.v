From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import EventPortVector EventPortReferenceVector CSRPortData.
From NutProof Require Import DecoderMaskSemantics.
From NutFixed Require Import CSRPortDecode CSRPortTrapLogic CSRPortModeTypes CSRPortCauseInput.
Module CSRPortDelegation.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortVector.EventPortVector EventPortReferenceVector.EventPortReferenceVector
 DecoderMaskSemantics.DecoderMaskSemantics CSRPortData.CSRPortData.
Import CSRPortDecode.CSRPortDecode CSRPortTrapLogic.CSRPortTrapLogic.
Definition loc:= [::20836;20837;20838;20848;20849;20850;20851;20852;20853;54409;54410;54411;54412;54413;54414].
Definition ops:= [::lo_module_0_stmt_20836;lo_module_0_stmt_20837;lo_module_0_stmt_20838;lo_module_0_stmt_20848;lo_module_0_stmt_20849;lo_module_0_stmt_20850;lo_module_0_stmt_20851;lo_module_0_stmt_20852;lo_module_0_stmt_20853;lo_module_0_stmt_54409;lo_module_0_stmt_54410;lo_module_0_stmt_54411;lo_module_0_stmt_54412;lo_module_0_stmt_54413;lo_module_0_stmt_54414].
Lemma fields :
 check_wire S.table S.base 76589%num 64 /\ check_wire S.table S.base 76591%num 64 /\
 check_wire S.table S.base 11520%num 64.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma positions_ok : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) loc = ops.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds_ok : let n:=size lo_module_0_stmts in all (fun i=>i<n) loc.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ops -> List.In st lo_module_0_stmts.
Proof.
 rewrite -positions_ok. apply (selected_nth_member (@Sskip VarOrder.T) _ loc).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds_ok H).
Qed.
Definition cause4 m := C.fit (Fuint 4) (extract 3 0
 (run_binop Bor 64 4 (zeros 64) (from_nat 4 (cause m)))).
Definition bit4 m a := C.fit (Fuint 1) (extract 0 0 (run_binop Bdshr 64 4 a (cause4 m))).
Definition bit6 m a := C.fit (Fuint 1) (extract 0 0 (run_binop Bdshr 64 6 a (from_nat 6 (cause m)))).
Lemma shifts m a : bit4 m a=bit6 m a.
Proof. unfold bit4,bit6,cause4,cause. split_priority m. Qed.
Definition test (value mode:bits) := ~~is_zero
 (run_binop Band 1 1 value (run_binop (Bcomp Blt) 2 2 mode [::true;true])).
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation x:=(C.current_values st).
Lemma dut m :
 Store.acc 78466%num x=vector m -> Store.acc 77856%num x=[::false] ->
 active x 77999%num=test (bit4 m (norm (Store.acc 76591%num x))) (Store.acc 76658%num x).
Proof.
 move=> Bits Quiet.
 have [Zero Cause]:=CSRPortCauseInput.CSRPortCauseInput.actual snap m Bits Quiet.
 have [Int W]:=CSRPortCauseInput.CSRPortCauseInput.widths snap.
 have [Ex _]:=EventPortVector.EventPortVector.priority snap m Bits.
 have [WireA [WireB _]]:=fields.
 have A:=CheckerRows.CheckerRows.wire snap _ _ WireA. have B:=CheckerRows.CheckerRows.wire snap _ _ WireB.
 have T0:=proj1 (S.nodes snap _ _ (member lo_module_0_stmt_20836 ltac:(do 0 right;by left))). cbn [LoFirrtl.type_of_fexpr] in T0. rewrite Int in T0. change (TE.vtyp 78463%num te=Fuint 64) in T0.
 have T1:=proj1 (S.nodes snap _ _ (member lo_module_0_stmt_20837 ltac:(do 1 right;by left))). cbn [LoFirrtl.type_of_fexpr] in T1. rewrite W Ex in T1. change (TE.vtyp 78462%num te=Fuint 4) in T1.
 have V2:=binary _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20838 ltac:(do 2 right;by left))) T0 T1.
 have [T3 V3]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20848 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V3. cbn [LoFirrtl.type_of_fexpr] in T3,V3.
 rewrite A B in T3 V3. change (TE.vtyp 78456%num te=Fuint 64) in T3.
 rewrite Quiet in V3. change (Store.acc 78456%num x=norm (zext 0 (Store.acc 76591%num x))) in V3.
 rewrite zext0 in V3.
 have [T4 V4]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20849 ltac:(do 4 right;by left))) Logic.eq_refl.
 change (Store.acc 78455%num x=C.fit (Fuint 4) (extract 3 0 (Store.acc 78010%num x))) in V4.
 change (TE.vtyp 78455%num te=Fuint 4) in T4.
 have V5:=binary _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20850 ltac:(do 5 right;by left))) T3 T4.
 have [T6 V6]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20851 ltac:(do 6 right;by left))) Logic.eq_refl.
 change (Store.acc 78453%num x=C.fit (Fuint 1) (extract 0 0 (Store.acc 78454%num x))) in V6.
 change (TE.vtyp 78453%num te=Fuint 1) in T6.
 have [T7 V7]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20852 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V7.
 cbn [LoFirrtl.type_of_fexpr] in V7. rewrite (CSRPortModeTypes.CSRPortModeTypes.t76658 snap) in V7.
 change (TE.vtyp 78452%num te=Fuint 1) in T7.
 change (Store.acc 78452%num x=run_binop (Bcomp Blt) 2 2 (Store.acc 76658%num x) [::true;true]) in V7.
 have V8:=binary _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20853 ltac:(do 8 right;by left))) T6 T7.
 by rewrite /active V8 V6 V7 V5 V3 V4 V2 Zero Cause.
Qed.
Lemma spec m : flags m x ->
 active x 19320%num=test (bit6 m (Store.acc 21023%num x)) (Store.acc 19164%num x).
Proof.
 move=> Flags.
 have [Index Val]:=EventPortReferenceVector.EventPortReferenceVector.priority snap m Flags.
 have [_ [_ W]]:=fields. have Bound:=CheckerRows.CheckerRows.wire snap _ _ W.
 have T9:=proj1 (S.nodes snap _ _ (member lo_module_0_stmt_54409 ltac:(do 9 right;by left))). cbn [LoFirrtl.type_of_fexpr] in T9. rewrite Bound in T9. change (TE.vtyp 21023%num te=Fuint 64) in T9.
 have V10:=binary _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_54410 ltac:(do 10 right;by left))) T9 Index.
 have [T11 V11]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_54411 ltac:(do 11 right;by left))) Logic.eq_refl.
 change (Store.acc 50237%num x=C.fit (Fuint 1) (extract 0 0 (Store.acc 50239%num x))) in V11.
 change (TE.vtyp 50237%num te=Fuint 1) in T11.
 have [T12 V12]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_54412 ltac:(do 12 right;by left))) Logic.eq_refl.
 change (TE.vtyp 50238%num te=Fuint 2) in T12.
 change (Store.acc 50238%num x=[::true;true]) in V12.
 have Priv:=CSRPortModeTypes.CSRPortModeTypes.t19164 snap.
 have V13:=binary _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_54413 ltac:(do 13 right;by left))) Priv T12.
 have T13:=proj1 (S.nodes snap _ _ (member lo_module_0_stmt_54413 ltac:(do 13 right;by left))). cbn [LoFirrtl.type_of_fexpr] in T13. change (TE.vtyp 50236%num te=Fuint 1) in T13.
 have V14:=binary _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_54414 ltac:(do 14 right;by left))) T11 T13.
 by rewrite /active V14 V11 V13 V12 V10 Val.
Qed.
End Snap.
Theorem aligned {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) m :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 Store.acc 78466%num x=vector m -> Store.acc 77856%num x=[::false] -> flags m y ->
 Store.acc 76658%num x=Store.acc 19164%num y ->
 norm (Store.acc 76591%num x)=Store.acc 21023%num y ->
 active x 77999%num=active y 19320%num.
Proof.
 move=> x y Vec Q Flags Prior Word.
 unfold x,y in Prior,Word |- *.
 by rewrite (dut v m Vec Q) (spec u m Flags) Prior Word shifts.
Qed.
Theorem ranked {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) m n :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 Store.acc 78466%num x=vector m -> Store.acc 77856%num x=[::false] -> flags n y ->
 cause m=cause n -> Store.acc 76658%num x=Store.acc 19164%num y ->
 norm (Store.acc 76591%num x)=Store.acc 21023%num y ->
 active x 77999%num=active y 19320%num.
Proof.
 move=> x y Vec Q Flags Cause Prior Word.
 unfold x,y in Prior,Word |- *.
 by rewrite (dut v m Vec Q) (spec u n Flags) Prior Word shifts /bit6 Cause.
Qed.
Print Assumptions ranked.
Print Assumptions aligned.
End CSRPortDelegation.
