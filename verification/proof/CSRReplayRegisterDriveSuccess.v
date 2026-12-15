From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr.
From NutProof Require NutCoreModel TypeFlowCertificates NutCorePayloadObligations CSRReplayTopoFrames CSRReplayFullTypeAgreement CSRReplayMemoryControlTypes SettlementActionTransport.
Module CSRReplayRegisterDriveSuccess.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Lemma drives_total choices phase path regs known store types :
 LoFormalExpr.LoFormalExpr.well_formed_choices choices ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 (forall sink body, List.In (@Sfcnct VarOrder.T sink body) NutCoreModel.lo_module_0_stmts -> LoCircuit.LoCircuit.ready body known = true) ->
 forall ss initial, List.incl ss NutCoreModel.lo_module_0_stmts -> exists final,
 LoFormalCircuit.LoFormalCircuit.register_drives choices phase path ss regs known store types initial = Some final.
Proof.
 move=>Well Initial Ready. induction ss as [|st tail IH]; intros initial Included.
 - exists initial. reflexivity.
 - have Rest : List.incl tail NutCoreModel.lo_module_0_stmts.
   { intros x Member. apply Included. right. exact Member. }
   have Member:=Included st (or_introl Logic.eq_refl).
   destruct st as [|id typ|r|mem|inst|sink body|sink body|sink|c a b|c cond code];
    cbn [LoFormalCircuit.LoFormalCircuit.register_drives]; try exact (IH initial Rest).
   + case Reg:(sink \in regs); last exact (IH initial Rest).
     rewrite (Ready sink body Member).
     have Payload:=NutCorePayloadObligations.NutCorePayloadObligations.actual_connection_explicit sink body types Member.
     have [word Value]:=SettlementActionTransport.SettlementActionTransport.expression_total choices phase path (LoFormalExpr.LoFormalExpr.ConnectionBody sink) body types store Well Payload.
     rewrite Value. exact (IH _ Rest).
   + case Reg:(sink \in regs); last exact (IH initial Rest).
     have [typ [Found Explicit]]:=CSRReplayTopoFrames.CSRReplayTopoFrames.invalid_initial_type sink Member.
     rewrite CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.initial_type_tables_same in Found.
     have Lookup:=CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.positive_lookup _ _ _ _ Initial Found Explicit.
     rewrite Lookup (LoFormalExpr.LoFormalExpr.well_formed_choose_value choices phase path (LoFormalExpr.LoFormalExpr.SinkSite sink) typ Well Explicit).
     exact (IH _ Rest).
Qed.
Print Assumptions drives_total.
End CSRReplayRegisterDriveSuccess.
