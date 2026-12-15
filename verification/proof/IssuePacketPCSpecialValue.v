From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CommitPCContract ReferenceImmediateMuxSemantics DUTQueuePayloadIssueBindings DUTIssuePCContract EXFunctionIssueWitness.
Module IssuePacketPCSpecialValue.



Theorem actual {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46143%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=CommitPCContract.CommitPCContract.pc_sign_extension39(Store.acc 8141%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have [_ [w1 [E1 S1]]] := ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(127,43)46187%num _ Logic.eq_refl Logic.eq_refl.
 change (Some (extract 38 38 (Store.acc (8141%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w1) in E1.
 have Eq1 := Some_inj E1. subst w1.
 change (Store.acc (46187%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 38 38 (Store.acc (8141%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in S1.
 have [_ [w2 [E2 S2]]] := ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(127,44)46186%num _ Logic.eq_refl Logic.eq_refl.
 change (Some (extract 0 0 (Store.acc (46187%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w2) in E2.
 have Eq2 := Some_inj E2. subst w2.
 change (Store.acc (46186%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (46187%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in S2.
 rewrite S1 in S2.
 have [T3 [w3 [E3 S3]]] := ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(127,45)46185%num _ Logic.eq_refl Logic.eq_refl.
 change (TE.vtyp (46185%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 25) in T3.
 change (Some (if ~~ is_zero (Store.acc (46186%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   then nseq 25 true else nseq 25 false) = Some w3) in E3.
 have Eq3 := Some_inj E3. subst w3.
 change (Store.acc (46185%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 25)
   (if ~~ is_zero (Store.acc (46186%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   then nseq 25 true else nseq 25 false)) in S3.
 rewrite S2 in S3.
 have PCType : TE.vtyp (8141%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 39.
 { apply(DUTQueuePayloadIssueBindings.DUTQueuePayloadIssueBindings.field_type view 8141%num(Fuint 39)).
   change(List.In(8141%num,Fuint 39)[::(1292%num,Fuint 39);(8141%num,Fuint 39);(1186%num,Fuint 64);(8088%num,Fuint 64)]).
   right;left;reflexivity. }
 have [_ [w4 [E4 S4]]] := ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(127,46)46143%num _ Logic.eq_refl Logic.eq_refl.
 change (Some (LoFirrtl.ebinop_op Bcat
   (TE.vtyp (46185%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))
   (TE.vtyp (8141%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))
   (Store.acc (46185%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   (Store.acc (8141%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w4) in E4.
 rewrite T3 PCType in E4.
 change (Some (cat (Store.acc (8141%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   (Store.acc (46185%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w4) in E4.
 have Eq4 := Some_inj E4. subst w4.
 cbn [LoFirrtl.type_of_fexpr] in S4. rewrite T3 PCType in S4.
 change (Store.acc (46143%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
   (cat (Store.acc (8141%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
        (Store.acc (46185%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in S4.
 rewrite S3 in S4. exact S4.
Qed.
Theorem recorded choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue:
 stores owner=Some issue ->
 Store.acc 46143%num issue=CommitPCContract.CommitPCContract.pc_sign_extension39(Store.acc 8141%num issue).
Proof.
 move=>At.
 have[origins[_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have[older[inputs[past[prior[view[Prefix[Same Capture]]]]]]]:=Witness owner issue At.
 rewrite Same. exact(actual view).
Qed.
End IssuePacketPCSpecialValue.
