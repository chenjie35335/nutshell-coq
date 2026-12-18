From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 CheckerWiring PCPortRegisters RFPortJointBusyOrigin TLBStartup ResetExecution.
From NutProof Require Import LoRunPrefixSamples.
From NutProof Require Import LoEvalInputs LoRootInstances.
From NutFixed Require Import RFPortJointReadReset CSRPortEntryRegister RFPortJointNoAGates RFPortJointMulSignals RFPortJointDivSignals.
Module RFJointDivReset.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples.
Lemma reset_path:chain S.table S.base regs 1 79618%num 1297%num [::19149;23531;94048].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending S.table S.base TE.vtyp R.eval_module.
Theorem normal choices inputs result start xs rest previous sample states
 (view:edge_view choices (F.Cycle (size xs)) previous sample states) :
 generated_lo_run choices inputs=Some result -> ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++sample::rest -> ProtocolRun.execute choices start xs previous ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] previous sample false=Some states ->
 RFJointDivSignals.wants_div (lane_store view)=true ->
 is_zero (Store.acc 1297%num (lane_store view))=true.
Proof.
 move=> Run Init Split Exec Eval Next.
 have Time:size xs != 0.
 { move:Split Exec Next Eval. move:view. case:xs => [|a tail] view Split Exec Next Eval; last reflexivity.
   change (Some start=Some previous) in Exec. injection Exec as Eq. subst previous.
   have [st [At [_ Zero]]]:=CSRPortEntryCold.initial choices _ _ CSRPortEntryRegister.CSRPortEntryRegister.Entry Init.
   have E:Store.acc 7680%num (lane_store view)=[::false]:=
    Logic.eq_trans (CSRPortEntryRegister.CSRPortEntryRegister.carry view CSRPortEntryRegister.CSRPortEntryRegister.Entry _ At) Zero.
   have /andP[/andP[_ /andP[L _]] _]:=Next.
   unfold lane_store in L,E.
   by rewrite (path_value (PCPortRegisters.PCPortRegisters.snap view) _ _ _ _ RFJointNoAGates.p8409) E in L. }
 have Lookup:=RFJointReadReset.sample_bit _ _ _ _ _ _ Run Split.
 have Valid := successful_eval_valid_sample choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::]
   previous sample false states lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Eval.
 unfold C.valid_sample in Valid. move/andP:Valid=>[/andP[Unique _] _].
 have Top := ActualResetInputWidth.actual_input view 2%num (or_introl (erefl _)).
 rewrite (ActualResetInputWidth.input_store_lookup sample Unique 2%num [::size xs==0] Lookup) in Top.
 unfold lane_store.
 by rewrite (path_value (PCPortRegisters.PCPortRegisters.snap view) _ _ _ _ RFJointReadReset.p1297) Top (negbTE Time).
Qed.
Print Assumptions normal.
End RFJointDivReset.
