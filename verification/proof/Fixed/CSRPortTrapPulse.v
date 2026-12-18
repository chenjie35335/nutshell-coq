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
From NutFixed Require Import CSRPortDecode CSRPortTrapLogic ActualEdgeSnapshot EventPortSources TLBExecution.
Module CSRPortTrapPulse.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortVector.EventPortVector EventPortReferenceVector.EventPortReferenceVector
 DecoderMaskSemantics.DecoderMaskSemantics CSRPortData.CSRPortData.
Import CSRPortDecode.CSRPortDecode CSRPortTrapLogic.CSRPortTrapLogic.
Definition loc:= [::20807;20744;20840;20841].
Definition ops:= [::lo_module_0_stmt_20807;lo_module_0_stmt_20744;lo_module_0_stmt_20840;lo_module_0_stmt_20841].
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
Definition sync (x:Store.t):=foldr orb false (Store.acc 78466%num x).
Definition irq (x:Store.t):=foldr orb false (Store.acc 78542%num x).
Lemma pulse {choices phase states st te} (snap:S.snapshot choices phase states st te) :
 let x:=C.current_values st in
 active x 77895%num=((sync x || irq x) && active x 75994%num).
Proof.
 move=> x.
 have [T0 V0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20807 ltac:(by left))) Logic.eq_refl.
 have [T1 V1]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20744 ltac:(right;by left))) Logic.eq_refl.
 change (TE.vtyp 76936%num te=Fuint 1) in T0.
 change (TE.vtyp 77856%num te=Fuint 1) in T1.
 change (Store.acc 76936%num x=C.fit (Fuint 1) [::sync x]) in V0.
 change (Store.acc 77856%num x=C.fit (Fuint 1) [::irq x]) in V1.
 have E:=S.nodes snap _ _ (member lo_module_0_stmt_20840 ltac:(do 2 right;by left)).
 have V2:=binary _ _ _ _ _ _ _ _ _ _ E T0 T1.
 have T2:=proj1 E. cbn [LoFirrtl.type_of_fexpr] in T2. rewrite T0 T1 in T2.
 change (TE.vtyp 78461%num te=Fuint 1) in T2.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[W _]]]]]:=EventPortCommit.EventPortCommit.bits1.
 have V3:=binary _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20841 ltac:(do 3 right;by left))) T2 (CheckerRows.CheckerRows.wire snap _ _ W).
 have [b Value]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit (Store.acc 75993%num x).
 have Valid:Store.acc 75994%num x=[::b].
 { unfold x. rewrite (path_value snap _ _ _ _ EventPortCommit.EventPortCommit.accepted). exact Value. }
 change (Store.acc 78461%num x = run_binop Bor 1 1 (Store.acc 76936%num x) (Store.acc 77856%num x)) in V2.
 change (Store.acc 77895%num x = run_binop Band 1 1 (Store.acc 78461%num x) (Store.acc 75994%num x)) in V3.
 rewrite /active V3 V2 V0 V1 Valid.
 by case:(sync x);case:(irq x);destruct b.
Qed.
Import ActualFlatEdgeView ActualRegisterLane EventPortSources.EventPortSources.
(* Keep the actual DUT vector. Only the valid pulse and its selected
   cause are used by retirement, destination selection, and cause writes. *)
Definition comparable x y := exists m, Store.acc 78466%num x=vector m /\
 raised m=raised (physical y) /\ cause m=cause (physical y).
Lemma same_vector x y: Store.acc 78466%num x=vector (physical y) -> comparable x y.
Proof. move=> Bits. exists (physical y). exact (conj Bits (conj Logic.eq_refl Logic.eq_refl)). Qed.
Definition alignment x y :=
 (active y 11610%num=true -> comparable x y) /\
 (active x 75994%num=true -> irq x=false /\ (active y 11610%num=false -> sync x=false)).
Theorem transfer {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :
 let x:= lane_store v in let y:=lane_store u in
 alignment x y -> active x 77895%num=(active y 11610%num && active y 19315%num).
Proof.
 move=> x y [Vector NoAsync].
 have P:=pulse (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v).
 change (active x 77895%num=((sync x || irq x) && active x 75994%num)) in P.
 rewrite P. case L:(active y 11610%num).
 - have [_ A]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE L).
   have On:active x 75994%num=true by rewrite /active /x A.
   have [Q _]:=NoAsync On.
   have Ref:active y 19315%num=raised (physical y):=reference_decision (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u).
   have [m [Bits [Raised _]]]:=Vector L.
   rewrite On Q orbF andbT /sync Bits Ref. exact Raised.
 - case A:(active x 75994%num);last by rewrite andbF.
   have [Q E]:=NoAsync A. by rewrite Q (E L).
Qed.
Print Assumptions pulse.
Print Assumptions transfer.
End CSRPortTrapPulse.
