From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedCSRReadPorts FixedCSRWidths CheckerSnapshot.
Module FixedCSRXLen.
Module S := CheckerSnapshot.CheckerSnapshot.
Module W := FixedCSRWidths.FixedCSRWidths.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Import FixedCSRReadPorts.FixedCSRReadPorts.
Definition rv64 s := extract 63 62 (low 64 (Store.acc 20533%num s))=[::false;true].
Definition misa f := match f with | ReadRW=>(43937%num) | ReadRS=>(29424%num) | ReadRC=>(27254%num) | ReadRWI=>(25083%num) | ReadRSI=>(22887%num) | ReadRCI=>(20557%num) | SourceRS=>(29349%num) | SourceRC=>(27179%num) | SourceRSI=>(22812%num) | SourceRCI=>(20480%num) end.
Definition top f := match f with | ReadRW=>(43936%num) | ReadRS=>(29423%num) | ReadRC=>(27253%num) | ReadRWI=>(25082%num) | ReadRSI=>(22886%num) | ReadRCI=>(20556%num) | SourceRS=>(46605%num) | SourceRC=>(47811%num) | SourceRSI=>(49021%num) | SourceRCI=>(50227%num) end.
Definition is32 f := match f with | ReadRW=>(43901%num) | ReadRS=>(29388%num) | ReadRC=>(27218%num) | ReadRWI=>(25047%num) | ReadRSI=>(22851%num) | ReadRCI=>(20519%num) | SourceRS=>(45411%num) | SourceRC=>(46617%num) | SourceRSI=>(47827%num) | SourceRCI=>(49033%num) end.
Definition is64 f := match f with | ReadRW=>(43903%num) | ReadRS=>(29390%num) | ReadRC=>(27220%num) | ReadRWI=>(25049%num) | ReadRSI=>(22853%num) | ReadRCI=>(20521%num) | SourceRS=>(45413%num) | SourceRC=>(46619%num) | SourceRSI=>(47829%num) | SourceRCI=>(49035%num) end.
Definition nodes f := match f with | ReadRW=>[::lo_module_0_stmt_60940;lo_module_0_stmt_60943;lo_module_0_stmt_60941;lo_module_0_stmt_60942;lo_module_0_stmt_60944;lo_module_0_stmt_60945;lo_module_0_stmt_60959] | ReadRS=>[::lo_module_0_stmt_76511;lo_module_0_stmt_76514;lo_module_0_stmt_76512;lo_module_0_stmt_76513;lo_module_0_stmt_76515;lo_module_0_stmt_76516;lo_module_0_stmt_76530] | ReadRC=>[::lo_module_0_stmt_78502;lo_module_0_stmt_78505;lo_module_0_stmt_78503;lo_module_0_stmt_78504;lo_module_0_stmt_78506;lo_module_0_stmt_78507;lo_module_0_stmt_78521] | ReadRWI=>[::lo_module_0_stmt_80494;lo_module_0_stmt_80497;lo_module_0_stmt_80495;lo_module_0_stmt_80496;lo_module_0_stmt_80498;lo_module_0_stmt_80499;lo_module_0_stmt_80513] | ReadRSI=>[::lo_module_0_stmt_82511;lo_module_0_stmt_82514;lo_module_0_stmt_82512;lo_module_0_stmt_82513;lo_module_0_stmt_82515;lo_module_0_stmt_82516;lo_module_0_stmt_82530] | ReadRCI=>[::lo_module_0_stmt_84496;lo_module_0_stmt_84499;lo_module_0_stmt_84497;lo_module_0_stmt_84498;lo_module_0_stmt_84500;lo_module_0_stmt_84501;lo_module_0_stmt_84515] | SourceRS=>[::lo_module_0_stmt_58235;lo_module_0_stmt_58236;lo_module_0_stmt_58237;lo_module_0_stmt_58238;lo_module_0_stmt_58239;lo_module_0_stmt_58240;lo_module_0_stmt_59416] | SourceRC=>[::lo_module_0_stmt_57024;lo_module_0_stmt_57025;lo_module_0_stmt_57026;lo_module_0_stmt_57027;lo_module_0_stmt_57028;lo_module_0_stmt_57029;lo_module_0_stmt_58205] | SourceRSI=>[::lo_module_0_stmt_55806;lo_module_0_stmt_55807;lo_module_0_stmt_55808;lo_module_0_stmt_55809;lo_module_0_stmt_55810;lo_module_0_stmt_55811;lo_module_0_stmt_56987] | SourceRCI=>[::lo_module_0_stmt_54431;lo_module_0_stmt_54432;lo_module_0_stmt_54433;lo_module_0_stmt_54434;lo_module_0_stmt_54435;lo_module_0_stmt_54436;lo_module_0_stmt_55776] end.
Definition positions f := match f with | ReadRW=>[::60936;60939;60940;60943;60941;60942;60944;60945;60959] | ReadRS=>[::76507;76510;76511;76514;76512;76513;76515;76516;76530] | ReadRC=>[::78498;78501;78502;78505;78503;78504;78506;78507;78521] | ReadRWI=>[::80490;80493;80494;80497;80495;80496;80498;80499;80513] | ReadRSI=>[::82507;82510;82511;82514;82512;82513;82515;82516;82530] | ReadRCI=>[::84492;84495;84496;84499;84497;84498;84500;84501;84515] | SourceRS=>[::58233;58234;58235;58236;58237;58238;58239;58240;59416] | SourceRC=>[::57022;57023;57024;57025;57026;57027;57028;57029;58205] | SourceRSI=>[::55804;55805;55806;55807;55808;55809;55810;55811;56987] | SourceRCI=>[::54429;54430;54431;54432;54433;54434;54435;54436;55776] end.
Definition seed f := [::(top f,(Fuint 2,[::false;true]))].
Definition hi x := @Eprim_unop VarOrder.T (Uextr 63 62) (Eref x).
Definition chain f := @Snode VarOrder.T (misa f) (@Eref VarOrder.T 20533%num) ::
 @Snode VarOrder.T (top f) (hi (misa f)) :: nodes f.
Definition is_node (st:C.stmt) := if st is Snode _ _ then true else false.
Lemma valid f :
 all is_node (nodes f) &&
 (V.check_value_target (is32 f) [::false] (V.run_value_flow (seed f) (nodes f)) &&
  V.check_value_target (is64 f) [::true] (V.run_value_flow (seed f) (nodes f))).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma locations f : select (positions f) = chain f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma bounds f : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp positions S.table nodes.
Lemma member f st : List.In st (chain f) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations f). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions f)).
 move=> i X. exact (N.all_list_member _ _ _ _ (bounds f) X).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem actual f : rv64 s ->
 Store.acc (is32 f) s=[::false] /\ Store.acc (is64 f) s=[::true].
Proof.
 move=> Mode. have [K /andP [Narrow Wide]]:=andP (valid f).
 have A:=S.nodes snap _ _ (member f (@Snode VarOrder.T (misa f) (@Eref VarOrder.T 20533%num)) ltac:(by left)).
 have B:=S.nodes snap _ _ (member f (@Snode VarOrder.T (top f) (hi (misa f))) ltac:(right;by left)).
 have [_ Av]:=node_legacy _ _ _ _ _ _ _ A Logic.eq_refl.
 change (Store.acc (misa f) s=C.fit (TE.vtyp 20533%num te) (Store.acc 20533%num s)) in Av.
 rewrite (W.widths snap 20533%num 64 Logic.eq_refl) fit_uint_low in Av.
 have Ty:TE.vtyp (top f) te=Fuint 2:=proj1 B.
 have Val:=slice _ _ _ _ _ _ _ _ B. unfold rv64 in Mode. rewrite Av Mode in Val.
 have Facts:V.frontier_facts te s (seed f).
 { constructor; last constructor. split; [exact Ty|exact Val]. }
 have Eqns:List.Forall (V.actual_node_equation choices phase [::] te s) (nodes f).
 { apply List.Forall_forall. move=> st H. have Tag:=N.all_list_member _ _ _ _ K H.
   have Mem:=member f st ltac:(do 2 right;exact H).
   destruct st;try discriminate. exact (S.nodes snap _ _ Mem). }
 exact (conj (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eqns Narrow)
  (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eqns Wide)).
Qed.
End Runtime.
Print Assumptions actual.
End FixedCSRXLen.
