From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates ReferenceAddPathTypeMembers TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ActualSelectedNodeEquations ReferenceArchitecturalPCNextTypes.
From NutProof Require ReferenceMSequentialPCTypes ReferenceRFSharedTypeCertificates.
Module ReferenceBranchImmediateSelectionTypes.


Definition targets:seq VarOrder.T:=[::39351%num;39352%num;39353%num;39354%num;39355%num;39356%num;39357%num;39358%num;39359%num;39360%num;39361%num;39362%num;39363%num;39364%num;39365%num;39366%num;39367%num;39368%num;39369%num;39370%num;39371%num;39372%num;39373%num;39374%num;39375%num;39376%num;39377%num;39378%num;39379%num;39380%num;39381%num;39382%num;39383%num;39384%num;39385%num;39386%num;39387%num;39389%num;39391%num;39393%num;39394%num;39395%num;39396%num;39397%num;39398%num;39399%num;39400%num;39401%num;39402%num;39403%num;39404%num;39405%num;39406%num;39407%num;39408%num;39409%num;39410%num;39411%num;39412%num;39413%num;39414%num;39415%num;39416%num;39417%num;39418%num;39419%num;39420%num;39421%num;39422%num;39423%num;39424%num;39425%num;39426%num;39427%num;39428%num;39429%num;39430%num;39431%num;39432%num;39433%num;39434%num;39435%num;39436%num;39437%num;39438%num;39439%num;39440%num;39441%num;39442%num;39443%num;39444%num;39445%num;39446%num;39447%num;39448%num;39449%num;39450%num;39451%num;39452%num;39453%num;39454%num;39455%num;39456%num;39457%num;39458%num;39459%num;39460%num;39461%num;39462%num;39463%num;39464%num].
Lemma checked:check_type_targets targets(Fuint 64)(propagate_node_types NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes(frontier_type_table NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.fields))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem type64 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 id \in targets=true ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. apply(NutProof.ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types targets(Fuint 64)checked view id).
 exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
Qed.
Definition targets6:seq VarOrder.T := [::39388%num;39390%num;39392%num].
Lemma checked6:check_type_targets targets6(Fuint 6)(propagate_node_types NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes(frontier_type_table NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.fields))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem type6 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 id \in targets6=true ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 move=>Member. apply(NutProof.ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types targets6(Fuint 6)checked6 view id).
 exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
Qed.
End ReferenceBranchImmediateSelectionTypes.
