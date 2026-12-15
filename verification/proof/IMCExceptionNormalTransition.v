From NutProof Require IMCExceptionExecutionFrame.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestor IMCPCActualNormalLiveStep IMCPCActualPayloadTransport IMCPCConcreteCausalLedger IMCPCExecutionCoupledState IMCPCExpectedCursorLedger IMCPCGeneratedCausalLedger IMCPCJointInvariantDraft IMCPCJointSchema.

Module IMCExceptionNormalTransition.
Definition cells choices initial whole current(state:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole current):=
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ state).
Definition cursor choices initial whole current(state:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole current):=
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ state)).
Definition replay_pair choices initial whole current(state:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole current):=
 let joint:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ state in(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ joint,IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ joint).
(* Internal output refinement of a constructed actual normal step. This is not
   an input-domain or supported_run requirement. *)
Record step choices initial whole before after
 (old:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole before)
 (next:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole after):Prop:={
 payload:List.Forall2 IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload
 (IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.logical choices before(cells _ _ _ _ old)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ old)))
 (cells _ _ _ _ next);
 ledger:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ next=
 IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ old);
 replay:replay_pair _ _ _ _ next=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(replay_pair _ _ _ _ old).1(replay_pair _ _ _ _ old).2;
 cursor_quiet:is_zero(Store.acc 47215%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->cursor _ _ _ _ next=cursor _ _ _ _ old
}.
End IMCExceptionNormalTransition.
