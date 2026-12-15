From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionDUTOnly IMCExceptionTerminalSource IMCExceptionReferenceBareRun IMCExceptionReferenceOriginScope
 IMCExceptionEventHistory IMCExceptionMisaHistory IMCExceptionReferenceJump IMCExceptionReferenceParityRun.
Module IMCExceptionTerminalQuiet.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionDUTOnly.IMCExceptionDUTOnly.
Import IMCExceptionEventHistory.IMCExceptionEventHistory.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionTerminalSource.IMCExceptionTerminalSource.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Import IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.
Import IMCExceptionReferenceJump.IMCExceptionReferenceJump.
Local Opaque lo_module_0_stmts TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

(* Inspect root address bits independently on each machine. The compressed
   reference performs no alignment test, so only its DUT operand is tested.
   The reference PC parity invariant is independent of any DUT trace agreement. *)
Definition quiet_row (d r:Store.t) :=
 is_zero(Store.acc 41530%num d)=true /\
 supported_halfword r /\
 (forall i,source_pattern i (Store.acc 9773%num r) -> memory i /\ ~sum_condition i r) /\
 ordinary_alignment d r /\
 (forall op,IMCExceptionReferenceCompressedRaw.IMCExceptionReferenceCompressedRaw.legal_memory
      op (Store.acc 9773%num r) ->
   let n:=width_code (corresponding op) in low n (Store.acc 44957%num d)=zeros n).

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation step := (terminal_edge choices samples initial).

Theorem quiet_result ex before after records :
 run ex records -> step ex before -> step before after ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 quiet_row (wires ex) (wires after) -> synced (wires after) /\ is_zero(Store.acc 14810%num(wires after))=true.
Proof.
 move=>Run [L0 E0] [L1 E1] Valid [Access [Supported [Normal [DUT Compressed]]]].
 have Past:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past L1 E1.
 have Positive:0<cycle choices after by destruct L1;reflexivity.
 have Machine:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine
   choices samples initial Init Legal Startup after _ Check Positive.
 have Ref:is_zero(Store.acc 14810%num(wires after))=true.
 { case Event:(is_zero(Store.acc 14810%num(wires after)));first reflexivity.
   exfalso.
   have Class:=IMCExceptionReferenceBareRun.IMCExceptionReferenceBareRun.exact_positive
      choices samples initial Init Legal Startup after _ Check Positive.
   destruct(proj1 Class Event) as [_ [[i Row]|[Jump|Default]]].
   - have [Pattern Sum]:=raw_trigger (actual choices after) i Row.
     exact(proj2 (Normal i Pattern) Sum).
   - have C:=IMCExceptionMisaHistory.IMCExceptionMisaHistory.c_enabled choices samples initial
       Init Legal Startup after _ Check Positive.
     have Parity:=IMCExceptionReferenceParityRun.IMCExceptionReferenceParityRun.current_even
        choices samples initial Init Legal Startup after _ Check Positive.
     have Off:=jump_clear (actual choices after) C Parity.
     by rewrite Off in Jump.
   - have [_ IM]:=FrontendIMCLegalStrictJointRun.FrontendIMCLegalStrictJointRun.valid_imc_at_point
       choices reset_sample initial whole Init Legal after _ Check.
     exact(Supported(proj1(IMCExceptionReferenceOriginScope.IMCExceptionReferenceOriginScope.no_handler_iff
       (actual choices after) Machine Valid (IM Valid)) Default)). }
 have WB:wb_event before=false.
 { case Fired:(wb_event before);last reflexivity. exfalso.
   have [High|[_ [op [_ [Mem [_ [_ Bad]]]]]]]:=
     cases_input choices samples initial Init Legal Startup ex before after records Run
       (conj L0 E0) (conj L1 E1) (or_intror DUT) Fired Valid Ref.
   - have [On _]:=High. by rewrite Access in On.
   - exact(Bad(Compressed op Mem)). }
 have [middle [obs [M O]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views
    _ _ _ _ _ _ L0 L1.
 split;last exact Ref.
 rewrite /wires -O.
 have QuietWB : ~~ is_zero (Store.acc 41924%num (lane_store middle))=false by rewrite M;exact WB.
 exact(proj1(IMCExceptionEventHistory.IMCExceptionEventHistory.ordinary
    (actual choices ex) middle obs (or_intror QuietWB)
    ltac:(move=>_ _;rewrite O;exact Ref))).
Qed.
Theorem quiet ex before after records :
 run ex records -> step ex before -> step before after ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 quiet_row (wires ex) (wires after) -> synced (wires after).
Proof.
 move=>R A B V Q. exact(proj1(quiet_result ex before after records R A B V Q)).
Qed.
End Run.
End IMCExceptionTerminalQuiet.
