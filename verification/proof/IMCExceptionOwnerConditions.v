From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionX0Suffix IMCExceptionCauseSuffix IMCExceptionTerminalCause IMCExceptionTvalRun IMCExceptionPredictionGate IMCExceptionBreakAccess IMCExceptionTerminalPayload IMCExceptionTerminalPC IMCExceptionTerminalEvents IMCExceptionWait2Packet IMCExceptionPriorPC IMCExceptionEPCRun IMCExceptionConditional IMCExceptionSupervisorRun IMCExceptionRouting.
Module IMCExceptionOwnerConditions.
Import IMCExceptionObservedRun.IMCExceptionObservedRun.
Import IMCExceptionObservationBoundary.IMCExceptionObservationBoundary.
Import IMCExceptionRouting.IMCExceptionRouting.
Import IMCExceptionSavedEndpoints.IMCExceptionSavedEndpoints.
Import IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.
Import IMCExceptionConditional.IMCExceptionConditional.
Local Opaque lo_module_0_stmts lo_module_0_ports LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let phase:=LoFormalCircuit.LoFormalCircuit.observation_phase samples.
Definition inherited (route:LoCircuit.LoCircuit.circuit_state->Prop) :=
 lo_assumptions_along choices samples /\ forall initial, initialized choices samples initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole /\
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole /\
 IMCWeakJointRFComponent.IMCWeakJointRFComponent.div_admissible choices samples initial /\
 IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.observed_format choices samples initial /\
 route initial.
Definition local_conditions:=inherited(fun initial=>local_inputs choices initial whole).
Definition packet_conditions:=inherited(fun initial=>
 forall current r parent child,
 IMCPCNormalRetirementFrontier.IMCPCNormalRetirementFrontier.receipt_origin choices initial whole r parent ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.adjacent choices initial whole parent child ->
 IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.observed_capture
   choices initial whole current (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id child)
   (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store child) ->
 forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes child) ->
   IMCExceptionWait2Packet.IMCExceptionWait2Packet.packet_check cause).
Lemma packet_sufficient : packet_conditions -> local_conditions.
Proof.
 move=>[Along Law]. split;first exact Along. move=>initial Init.
 have [Legal [Startup [Div [PC Packets]]]]:=Law initial Init.
 split;first exact Legal. split;first exact Startup. split;first exact Div. split;first exact PC.
 move=>current r parent child Origin Next Seen. left. move=>cause Present.
 exact (IMCExceptionWait2Packet.IMCExceptionWait2Packet.from_packet
   choices _ initial whole Init Legal parent child Next cause Present
   (Packets current r parent child Origin Next Seen cause Present)).
Qed.
Definition owner_inputs initial :=
 forall current r parent child,
 IMCPCNormalRetirementFrontier.IMCPCNormalRetirementFrontier.receipt_origin choices initial whole r parent ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.adjacent choices initial whole parent child ->
 IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.observed_capture
   choices initial whole current (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id child)
   (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store child) ->
 (forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes child) ->
   IMCExceptionPredictionGate.IMCExceptionPredictionGate.owner_check cause) \/
 wait3_nonbranch r parent.
Definition owner_conditions:=inherited owner_inputs.
Lemma route_for_owners initial :
 initialized choices samples initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 owner_inputs initial -> local_inputs choices initial whole.
Proof.
 move=>Init Legal Owners.
 move=>current r parent child Origin Next Seen.
 have [Flags|Waiting]:=Owners current r parent child Origin Next Seen.
 2:{ right. split;first exact Waiting. eexists. exact Init. }
 left. move=>cause Present.
 apply(IMCExceptionWait2Packet.IMCExceptionWait2Packet.from_packet choices _ initial whole Init Legal parent child Next cause Present).
 exact(IMCExceptionPredictionGate.IMCExceptionPredictionGate.from_owner
    choices initial whole parent child Next cause Present
    (Flags cause Present)).
Qed.
Lemma owner_sufficient : owner_conditions -> local_conditions.
Proof.
 move=>[Along Limits]. split;first exact Along. move=>initial Init.
 have [Legal [Startup [Div [PC Owners]]]]:=Limits initial Init.
 exact(conj Legal(conj Startup(conj Div(conj PC(route_for_owners initial Init Legal Owners))))).
Qed.

Definition earlier_owner_conditions:=
 lo_assumptions_along choices samples /\ forall initial, initialized choices samples initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole /\
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole /\
 IMCExceptionRFWeakJointRFComponent.IMCExceptionRFWeakJointRFComponent.div_until
   choices samples initial (IMCExceptionPriorPC.IMCExceptionPriorPC.earlier_cycle samples) /\
 IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.observed_format choices samples initial /\
 owner_inputs initial.
Lemma earlier_sufficient :
 earlier_owner_conditions -> IMCExceptionPriorPC.IMCExceptionPriorPC.pc_conditions choices samples.
Proof.
 move=>[Along Limits]. split;first exact Along. move=>initial Init.
 have [Legal [Startup [Div [PC Owners]]]]:=Limits initial Init.
 split;first exact Legal. split;first exact Startup. split;first exact Div. split;first exact PC.
 right. exact(conj Legal(route_for_owners initial Init Legal Owners)).
Qed.
Definition net_conditions:=inherited(fun initial=>
 IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.observed_first_successor_raw
   choices initial whole).
Lemma old_sufficient : net_conditions -> conditions choices samples.
Proof.
 move=>[Along Law]. split;first exact Along. move=>initial Init.
 have [Legal [Startup [Div [PC Net]]]]:=Law initial Init.
 exact(conj Legal (conj Startup (conj Div (conj PC (or_introl Net))))).
Qed.
Lemma local_sufficient : local_conditions -> conditions choices samples.
Proof.
 move=>[Along Law]. split;first exact Along. move=>initial Init.
 have [Legal [Startup [Div [PC Guards]]]]:=Law initial Init.
 exact(conj Legal (conj Startup (conj Div (conj PC (or_intror (conj Legal Guards)))))).
Qed.

(* Three independent CSR assertions require no instruction-stream
   compatibility condition, operand restriction, or address format. *)
Theorem independent result :
 generated_lo_run choices samples=Some result -> supported_run choices samples ->
 let st:=LoCircuit.LoCircuit.final_state result in
 lo_assert_backend_wbu_checker_assert_74_23 choices phase st /\
 lo_assert_backend_wbu_checker_assert_73_24 choices phase st /\
 lo_assert_backend_wbu_checker_assert_58_39 choices phase st.
Proof.
 move=>Run Legal st. split;first exact(generated_assert23 choices samples result Run Legal).
 split;first exact(IMCExceptionSupervisorRun.IMCExceptionSupervisorRun.generated_assert24
    choices samples result Run Legal).
 exact(generated_assert39 choices samples result Run Legal).
Qed.

(* The two event comparisons remain meaningful at a final C.EBREAK
   even though its generated reference cause differs from the DUT. *)
Theorem terminal result :
 generated_lo_run choices samples=Some result ->
 supported_run choices samples -> IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.terminal_input choices samples ->
 let st:=LoCircuit.LoCircuit.final_state result in
 lo_assert_backend_wbu_checker_assert_91_6 choices phase st /\
 lo_assert_backend_wbu_checker_assert_87_10 choices phase st.
Proof.
 move=>Run Legal Final st.
 exact(IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.generated_terminal choices samples Legal Final result Run).
Qed.

Theorem terminal_instruction result :
 generated_lo_run choices samples=Some result -> supported_run choices samples ->
 IMCExceptionTerminalPayload.IMCExceptionTerminalPayload.payload_input choices samples false ->
 lo_assert_backend_wbu_checker_assert_91_6 choices phase (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Domain Last.
 exact(IMCExceptionTerminalPayload.IMCExceptionTerminalPayload.generated_instruction choices samples Domain result Last Run).
Qed.
Theorem terminal_valid result :
 generated_lo_run choices samples=Some result -> supported_run choices samples ->
 IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.terminal_input choices samples ->
 lo_assert_backend_wbu_checker_assert_87_10 choices phase (LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Domain Last. exact(proj2(terminal result Run Domain Last)). Qed.

Theorem terminal_cause result :
 generated_lo_run choices samples=Some result -> supported_run choices samples ->
 IMCExceptionTerminalCause.IMCExceptionTerminalCause.cause_input choices samples ->
 lo_assert_backend_wbu_checker_assert_89_8 choices phase (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Domain Last.
 exact(IMCExceptionTerminalCause.IMCExceptionTerminalCause.generated_cause choices samples Domain Last result Run).
Qed.

Theorem saved_cause result :
 generated_lo_run choices samples=Some result -> supported_run choices samples ->
 IMCExceptionCauseSuffix.IMCExceptionCauseSuffix.suffix_input choices samples ->
 lo_assert_backend_wbu_checker_assert_65_32 choices phase (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Domain Suffix.
 exact(IMCExceptionCauseSuffix.IMCExceptionCauseSuffix.generated_mcause choices samples Domain result Run Suffix).
Qed.

Theorem terminal_pc result :
 generated_lo_run choices samples=Some result -> earlier_owner_conditions ->
 IMCExceptionPriorPC.IMCExceptionPriorPC.earlier_events choices samples ->
 IMCExceptionTerminalPayload.IMCExceptionTerminalPayload.payload_input choices samples true ->
 lo_assert_backend_wbu_checker_assert_90_7 choices phase (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Inputs Earlier Final.
 exact(IMCExceptionTerminalPC.IMCExceptionTerminalPC.generated_pc7 choices samples
   (earlier_sufficient Inputs) Earlier Final result Run).
Qed.

(* A zero overwrite discards all earlier MTVAL history. This entry is
   independent of the address-carrying alternative below. *)
Theorem zero_tval result :
 generated_lo_run choices samples=Some result -> supported_run choices samples ->
 IMCExceptionCauseSuffix.IMCExceptionCauseSuffix.zero_input choices samples ->
 lo_assert_backend_wbu_checker_assert_66_31 choices phase (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Domain Suffix.
 exact(IMCExceptionCauseSuffix.IMCExceptionCauseSuffix.generated_zero_mtval choices samples Domain result Run Suffix).
Qed.

(* Allow a nonzero write from an x0-based load or store without any
   register-bank, PC, DIV or address-format hypothesis. *)
Theorem x0_tval result :
 generated_lo_run choices samples=Some result -> supported_run choices samples ->
 IMCExceptionX0Suffix.IMCExceptionX0Suffix.x0_input choices samples ->
 lo_assert_backend_wbu_checker_assert_66_31 choices phase (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Domain Suffix.
 exact(IMCExceptionX0Suffix.IMCExceptionX0Suffix.generated_mtval choices samples Domain result Run Suffix).
Qed.

Theorem memory_tval result :
 generated_lo_run choices samples=Some result -> earlier_owner_conditions ->
 event_inputs choices samples ->
 IMCExceptionTvalRun.IMCExceptionTvalRun.memory_access_inputs choices samples ->
 format_inputs choices samples ->
 lo_assert_backend_wbu_checker_assert_66_31 choices phase (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Inputs Events Access Format.
 exact(IMCExceptionTvalRun.IMCExceptionTvalRun.generated_mtval choices samples
   (earlier_sufficient Inputs) Events Access Format result Run).
Qed.

Theorem earlier_pc result :
 generated_lo_run choices samples=Some result -> earlier_owner_conditions ->
 IMCExceptionPriorPC.IMCExceptionPriorPC.earlier_events choices samples ->
 lo_assert_backend_wbu_checker_assert_52_45 choices phase (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Inputs Earlier.
 exact(IMCExceptionPriorPC.IMCExceptionPriorPC.generated_assert45 choices samples
   (earlier_sufficient Inputs) result Run Earlier).
Qed.

(* All assumptions remain under the implications for their own fields.
   The local call path never takes observed_first_successor_raw as input. *)
Theorem local_groups result :
 generated_lo_run choices samples=Some result -> local_conditions ->
 event_inputs choices samples ->
 let st:=LoCircuit.LoCircuit.final_state result in
 outcomes choices samples phase st /\
 lo_assert_backend_wbu_checker_assert_64_33 choices phase st /\
 (IMCExceptionBreakAccess.IMCExceptionBreakAccess.access_clear_at_commit choices samples ->
   codes choices phase st /\
   (format_inputs choices samples -> lo_assert_backend_wbu_checker_assert_66_31 choices phase st)).
Proof.
 move=>Run Inputs Events st. have Law:=local_sufficient Inputs.
 split;first exact(generated_forty choices samples result Run Law Events).
 split;first exact(IMCExceptionEPCRun.IMCExceptionEPCRun.generated_assert33 choices samples Law result Run Events).
 move=>Clear.
 have Priority:=proj2(IMCExceptionBreakAccess.IMCExceptionBreakAccess.priority_exact choices samples Events) Clear.
 split;first exact(generated_codes_only choices samples result Run Law Events Priority).
 exact(generated_assert31 choices samples result Run Law Events Priority).
Qed.
Theorem owner_groups result :
 generated_lo_run choices samples=Some result -> owner_conditions ->
 event_inputs choices samples ->
 let st:=LoCircuit.LoCircuit.final_state result in
 outcomes choices samples phase st /\
 lo_assert_backend_wbu_checker_assert_64_33 choices phase st /\
 (IMCExceptionBreakAccess.IMCExceptionBreakAccess.access_clear_at_commit choices samples ->
   codes choices phase st /\
   (format_inputs choices samples -> lo_assert_backend_wbu_checker_assert_66_31 choices phase st)).
Proof.
 move=>Run Owners Events. exact(local_groups result Run (owner_sufficient Owners) Events).
Qed.
End Run.
End IMCExceptionOwnerConditions.
