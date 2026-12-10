From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExecutionCoupledState IMPCActualPayloadTransport IMPCActualNormalLiveStep.
Module IMPCExecutionNormalTransition.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module Gen:=IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Definition cells choices initial whole current(state:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial whole current):=
 K.cells _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ state).
Definition cursor choices initial whole current(state:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial whole current):=
 J.next_cf_pc(K.cursor _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ state)).
Definition replay_pair choices initial whole current(state:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial whole current):=
 let joint:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ state in(K.expected _ _ _ _ _ joint,K.last_retired _ _ _ _ _ joint).
(* Internal output refinement of a constructed actual normal step. This is not
   an input-domain or supported_run requirement. *)
Record step choices initial whole before after
 (old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial whole before)
 (next:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial whole after):Prop:={
 payload:List.Forall2 IMPCActualPayloadTransport.IMPCActualPayloadTransport.same_payload
 (IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.logical choices before(cells _ _ _ _ old)(Gen.pending_causes(IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ old)))
 (cells _ _ _ _ next);
 ledger:IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ next=
 Gen.advance(P.cycle choices before)(Debt.point_store choices before)(IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ old);
 replay:replay_pair _ _ _ _ next=E.advance choices before after(replay_pair _ _ _ _ old).1(replay_pair _ _ _ _ old).2;
 cursor_quiet:is_zero(Store.acc 47215%num(Debt.point_store choices before))=true ->cursor _ _ _ _ next=cursor _ _ _ _ old
}.
End IMPCExecutionNormalTransition.
