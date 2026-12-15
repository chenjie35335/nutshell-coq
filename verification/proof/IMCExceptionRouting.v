From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCObservedNormalNetSuccessorBoundary IMCCapturePCEven IMCPCActualSuccessorLedger IMCPCActualCausalRoutes.
From NutProof Require IMCExceptionWait3Packet.
Module IMCExceptionRouting.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.
Import IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.
Import IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.
Import IMCPCNormalRetirementFrontier.IMCPCNormalRetirementFrontier.
Import IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.
Local Opaque lo_module_0_stmts Store.acc.

(* Save the selected exit at retirement while its checker edge is present.
   No success condition on that exit is assumed here. *)
Definition resolution choices initial whole (r:receipt) (parent:cell) :=
 (is_bru(retired_code r)=false ->
  low 39(retired_successor r)=sequential_pc(capture_store parent)) /\
 forall producer first cursor debts,
 capture_store parent=point_store choices producer ->
 exit_plan choices initial whole producer first cursor debts ->
 selected_route choices initial whole producer first (retired_successor r) cursor debts \/
 (is_jalr (retired_code r)=true /\ lsb (cell_prediction parent)=true /\
  retired_saved_target r=cell_prediction parent /\
  selected_route choices initial whole producer first (cell_prediction parent) cursor debts).
Definition certified choices initial whole current r cells cursor debts :=
 exists parent,(receipt_origin choices initial whole r parent /\ resolution choices initial whole r parent) /\
 match cells with
 |[::]=>pending choices initial whole current parent cursor debts
 |child::_=>adjacent choices initial whole parent child
 end.

(* This sufficient alternative checks the IBF fields of the predecessor
   only when its immediate surviving successor is observed. A cause must
   belong to the physical ledger of that child. No retirement target or
   child PC equality occurs in the compatibility test. *)
Definition wait3_nonbranch (r:receipt) (parent:cell) :=
 Store.acc 51294%num(capture_store parent)=from_nat 2 3 /\
 is_bru(retired_code r)=false /\
 low 39(Store.acc 46564%num(capture_store parent))=sequential_pc(capture_store parent).
Definition local_inputs choices initial whole :=
 forall current r parent child,
 receipt_origin choices initial whole r parent ->
 adjacent choices initial whole parent child ->
 observed_capture choices initial whole current (capture_id child) (capture_store child) ->
 (forall cause, List.In cause (cell_causes child) -> raw_compatibility cause) \/
 (wait3_nonbranch r parent /\ exists reset_sample,
   LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
    1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial).
Definition routing choices initial whole :=
 observed_first_successor_raw choices initial whole \/
 (FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole /\
  local_inputs choices initial whole).

Lemma route_value choices initial whole producer first expected cursor debts :
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 selected_route choices initial whole producer first expected cursor debts ->
 (forall cause,List.In cause debts -> raw_compatibility cause) ->
 low 39 expected=low 39 cursor.
Proof.
 move=>Legal [e [a [cs [Route [Expected [Cursor Present]]]]]] Compatible.
 rewrite Expected Cursor.
 exact(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route_sound choices initial whole producer first
      e a cs Legal Route (fun c InRoute=>Compatible c (Present c InRoute))).
Qed.

Theorem local_head choices initial whole current r child tail cursor debts :
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 local_inputs choices initial whole ->
 certified choices initial whole current r (child::tail) cursor debts ->
 observed_capture choices initial whole current (capture_id child) (capture_store child) ->
 low 39(retired_successor r)=cell_pc child.
Proof.
 move=>Legal Limits [parent [[Origin [NonBranch Exit]] Next]] Seen.
 have [Compatible|[[Waiting [NotBru Packet]] [sample Init]]]:=Limits current r parent child Origin Next Seen.
 2:{ rewrite (NonBranch NotBru) -Packet. symmetry.
     exact(IMCExceptionWait3Packet.IMCExceptionWait3Packet.actual_cursor
       choices sample initial whole Init Legal parent child Next Waiting). }
 destruct Next as [producer [first [captured [records [path [ParentId [ParentStore
      [[Plan] [Span [Run [Capture [ChildId [ChildStore PC]]]]]]]]]]]]].
 have [Path|[_ [Odd [_ Path]]]]:=Exit producer first path (cell_causes child) ParentStore Plan.
 - rewrite PC. exact(route_value _ _ _ _ _ _ _ _ Legal Path Compatible).
 - have Eq:=route_value _ _ _ _ _ _ _ _ Legal Path Compatible.
   have Even:lsb(cell_pc child)=false.
   { rewrite /cell_pc ChildStore. exact(IMCCapturePCEven.IMCCapturePCEven.actual_capture_low_even
        choices initial whole captured records Run Capture). }
   rewrite PC -Eq /cell_prediction (low_low _ (leqnn 39)) in Even.
   unfold cell_prediction in Odd. by rewrite Odd in Even.
Qed.

Theorem routed_head choices initial whole current r child tail cursor debts :
 routing choices initial whole ->
 certified choices initial whole current r (child::tail) cursor debts ->
 observed_capture choices initial whole current (capture_id child) (capture_store child) ->
 low 39(retired_successor r)=cell_pc child.
Proof.
 move=>[Old|[Domain Local]] Cert Seen.
 - apply(normal_head choices initial whole current r child tail cursor debts Old);last exact Seen.
   destruct Cert as [parent [[Origin _] Next]]. exists parent. exact(conj Origin Next).
 - exact(local_head _ _ _ _ _ _ _ _ _ Domain Local Cert Seen).
Qed.
Lemma quiet_certified choices initial whole before after receipt cells cursor debts:
 certified choices initial whole before receipt cells cursor debts ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole before after ->
 certified choices initial whole after receipt cells cursor debts.
Proof.
 move=>[parent[Origin Path]]Safe. exists parent. split;first exact Origin.
 destruct cells as[|child tail];last exact Path.
 exact(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.pending_transport _ _ _ _ _ _ _ _ Path Safe).
Qed.
Lemma capture_certified choices initial whole before after records receipt cells cursor debts newcursor newdebts:
 certified choices initial whole before receipt cells cursor debts ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=low 39 cursor ->
 certified choices initial whole after receipt(cells++[::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered debts])newcursor newdebts.
Proof.
 move=>[parent[Origin Path]]Run Capture PC. exists parent. split;first exact Origin.
 destruct cells as[|child tail];last exact Path.
 exact(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.capture_transfer _ _ _ _ _ _ _ _ IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered Path Run Capture PC).
Qed.
Lemma payload_certified choices initial whole current receipt left right cursor debts:
 List.Forall2 IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload left right ->
 certified choices initial whole current receipt left cursor debts ->certified choices initial whole current receipt right cursor debts.
Proof.
 move=>Align[parent[Origin Path]]. exists parent. split;first exact Origin.
 destruct Align as[|a b xs ys Same Align];first exact Path.
 exact(IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.adjacent_transport _ _ _ parent parent a b Logic.eq_refl Same Path).
Qed.
Print Assumptions local_head.
Print Assumptions routed_head.
End IMCExceptionRouting.
