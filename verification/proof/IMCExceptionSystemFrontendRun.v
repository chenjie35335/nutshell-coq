From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionMemoryReachedPoint DUTSoftwareCSRIMCLegalStrictRun DUTSoftwareCSRBindings
 IMInterruptMaskLocal DUTDecoderSourceFault DUTDecoderSourceFaultBindings DUTInstructionAccessFault.
From NutProof Require IMCExceptionBreakMask IMCExceptionSystemOwner IMCExceptionIFaultRun.
Module IMCExceptionSystemFrontendRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionSystemCapture.IMCExceptionSystemCapture.
Local Opaque Store.acc TE.vtyp lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.

Lemma irq_clear {choices p prev inputs states}
 (view:edge_view choices p prev inputs states) :
 Store.acc 48349%num (lane_store view)=zeros 12 ->
 Store.acc 49964%num (lane_store view)=[::false].
Proof.
 move=> IRQ.
 have T:=DUTDecoderSourceFault.DUTDecoderSourceFault.field_type view 48349%num (Fuint 12)
   ltac:(cbn[DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.fields List.In];tauto).
 have [_ N]:=node_legacy choices p [::] (view_types view) (lane_store view) _ _
   (view_nodes view 49966%num (@Eref VarOrder.T 48349%num)
     ltac:(apply DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.control_equation_pending;
      cbn[DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.control_equation_statements List.In];tauto))
   Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in N. rewrite T value_ref IRQ in N.
 have [TU U]:=node_legacy choices p [::] (view_types view) (lane_store view) _ _
   (view_nodes view 50661%num (@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T 49966%num))
     (statement 0 Logic.eq_refl)) Logic.eq_refl.
 change (TE.vtyp 50661%num (view_types view)=Fuint 1) in TU.
 change (Store.acc 50661%num (lane_store view)=LoCircuit.LoCircuit.fit (Fuint 1)
    [::foldr orb false (Store.acc 49966%num (lane_store view))]) in U.
 have [_ V]:=node_legacy choices p [::] (view_types view) (lane_store view) _ _
   (view_nodes view 49964%num (@Eref VarOrder.T 50661%num) (statement 1 Logic.eq_refl)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in V. by rewrite V TU value_ref U N.
Qed.

Section Reached.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.

(* recover consumes Init and reached alone. No no-exception domain is used. *)
Theorem frontend_clear_at id prev inputs states
 (view:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle id) prev inputs states) :
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole id (lane_store view) ->
 is_zero (Store.acc 48497%num (lane_store view))=true -> frontend_clear view.
Proof.
 move=> Reached Access.
 have [current [records [Run [_ Source]]]]:=
   IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover
     choices samples initial id (lane_store view) Init Reached.
 have MIE:=DUTSoftwareCSRIMCLegalStrictRun.DUTSoftwareCSRIMCLegalStrictRun.actual_zero
   choices reset_sample initial whole Init Legal current records Run DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIE.
 split.
 - apply (irq_clear view). rewrite Source.
   exact (IMInterruptMaskLocal.IMInterruptMaskLocal.decoder_vector_zero
     (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current) MIE).
 split; first exact (IMCExceptionIFaultRun.IMCExceptionIFaultRun.reached_zero
    choices reset_sample initial whole id (lane_store view) Init Reached).
 have A:=DUTInstructionAccessFault.DUTInstructionAccessFault.access_fault_characterization view.
 rewrite A in Access |- *. case:(~~is_zero _ && is_zero _) in Access |- *;[discriminate Access|reflexivity].
Qed.
End Reached.

Section Route.
Import IMCExceptionSystemOwner.IMCExceptionSystemOwner.
Context {choices p q prev inputs states old current next}
 (capture:edge_view choices p prev inputs states)
 (ex:edge_view choices q old current next).
Local Notation s := (lane_store capture).
Local Notation d := (lane_store ex).
Theorem access_link :
 field_link s d 14 7664%num -> Store.acc 41530%num d=Store.acc 48497%num s.
Proof. exact(IMCExceptionBreakMask.IMCExceptionBreakMask.access_link capture ex). Qed.
Theorem access_at :
 field_link s d 14 7664%num -> is_zero (Store.acc 41530%num d)=true ->
 is_zero (Store.acc 48497%num s)=true.
Proof. move=> Link. by rewrite (access_link Link). Qed.
End Route.
Print Assumptions irq_clear.
Print Assumptions frontend_clear_at.
Print Assumptions access_link.
Print Assumptions access_at.
End IMCExceptionSystemFrontendRun.
