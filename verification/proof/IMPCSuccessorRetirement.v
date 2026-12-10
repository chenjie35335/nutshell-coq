From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMPCActualCausalRoutes IMPCActualSuccessorLedger IMBRUCurrentReceiptNoRedirect IMPCActualRetirementSuccessor.
Module IMPCSuccessorRetirement.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module L:=IMPCActualCausalRoutes.IMPCActualCausalRoutes.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module R:=IMPCActualRetirementSuccessor.IMPCActualRetirementSuccessor.
Module SL:=IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module F:=LoFormalExpr.LoFormalExpr.
Module C:=LoCircuit.LoCircuit.
Module Eval:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.

Lemma pending_cursor choices initial whole current expected old new cause:
 low 39 old=low 39 new ->L.pending choices initial whole current expected old cause ->L.pending choices initial whole current expected new cause.
Proof.
 move=>Same[parent[first[e[a[causes[Route[Span[Member[Expected Cursor]]]]]]]]].
 exists parent,first,e,a,causes. exact(conj Route(conj Span(conj Member(conj Expected(Logic.eq_trans(Logic.eq_sym Same)Cursor))))).
Qed.
Lemma quiet_chain choices initial whole before after expected cells oldcursor newcursor debts:
 W.quiet choices initial whole before after ->low 39 oldcursor=low 39 newcursor ->
 K.cells_from(L.instance choices initial whole before)expected cells oldcursor debts ->
 K.cells_from(L.instance choices initial whole after)expected cells newcursor debts.
Proof.
 move=>Quiet Cursor. elim:cells expected=>[|c rest IH]expected /=.
 - move=>[Equal|[[cause[Member[Bad Explains]]]|Blocked]].
   + left. by rewrite -Cursor.
   + right;left. exists cause. split;first exact Member. split;first exact Bad.
     apply(pending_cursor choices initial whole after expected oldcursor newcursor cause Cursor).
     exact(L.pending_transport choices initial whole before after expected oldcursor cause Explains(Debt.waiting_safe choices initial whole before after Quiet)).
   + right;right.
     have Transport:=L.blocked_transport choices initial whole before after expected oldcursor Blocked Quiet.
     destruct Transport as[reset_sample cache relay q seed pending0 anchor Init Domain Trace Realized Odd PC].
     eapply L.actual_odd;try eassumption. by rewrite -Cursor.

 - move=>[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
Lemma selected_rebase choices initial whole parent first old new cursor debts:
 low 39 new=low 39 old ->SL.selected_route choices initial whole parent first old cursor debts ->
 SL.selected_route choices initial whole parent first new cursor debts.
Proof.
 move=>Same[e[a[causes[Route[Expected[Cursor Inherited]]]]]].
 exists e,a,causes. exact(conj Route(conj(Logic.eq_trans Same Expected)(conj Cursor Inherited))).
Qed.
Theorem receipt_exit_path choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired parent first cursor debts
 (plan:SL.exit_plan choices initial(Prefix.samples inputs)parent first cursor debts):
 Eval.eval_module choices F.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(C.zero_sample NutCoreModel.lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last_entry origins items sources owners ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(J.capture_id retired,J.capture_store retired) ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices before)))=J.cell_pc retired ->
 J.capture_store retired=Debt.point_store choices parent ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 SL.selected_route choices initial(Prefix.samples inputs)parent first(E.retired_successor receipt)cursor debts \/
 (E.is_jalr(E.retired_code receipt)=true /\lsb(J.cell_prediction retired)=true /\
 E.retired_saved_target receipt=J.cell_prediction retired /\
 SL.selected_route choices initial(Prefix.samples inputs)parent first(J.cell_prediction retired)cursor debts).
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC Store NoRedirect.
 case Bru:(E.is_bru(E.retired_code receipt)).
 - have Saved:=IMBRUCurrentReceiptNoRedirect.IMBRUCurrentReceiptNoRedirect.current_receipt_prediction choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired Init Domain Run Flow Source Link EvalAfter Retire Receipt NoRedirect Bru.
   have Prediction:SL.selected_route choices initial(Prefix.samples inputs)parent first(J.cell_prediction retired)cursor debts.
   { apply(selected_rebase _ _ _ _ _ (Store.acc 51298%num(Debt.point_store choices parent))).
     - by rewrite/J.cell_prediction Store(low_low _(leqnn 39)).
     - exact(SL.prediction_path _ _ _ _ _ _ _ plan). }
   have Formula:=IMPCReceiptCheckerFields.IMPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt.
   case JALR:(E.is_jalr(E.retired_code receipt)).
   + case Odd:(lsb(J.cell_prediction retired)).
     * right. exact(conj Logic.eq_refl(conj Logic.eq_refl(conj Saved Prediction))).
     * left. apply(selected_rebase _ _ _ _ _ (J.cell_prediction retired));last exact Prediction.
       rewrite Formula/E.normalized_successor JALR Saved.
       have Width:low 39(J.cell_prediction retired)=J.cell_prediction retired by rewrite/J.cell_prediction(low_low _(leqnn 39)).
       have Even:lsb(low 39(J.cell_prediction retired))=false by rewrite Width.
       by rewrite(R.clear_even _ Even)Width.
   + left. apply(selected_rebase _ _ _ _ _ (J.cell_prediction retired));last exact Prediction.
     rewrite/E.is_bru JALR orbF in Bru. by rewrite Formula/E.normalized_successor JALR Bru Saved(low_low _(leqnn 39)).
 - have[NonBRU Next]:=IMPCReceiptCaptureSuccessor.IMPCReceiptCaptureSuccessor.receipt_capture_nonbru _ _ _ _ _ _ _ _ _ _ owner receipt retired Flow Receipt Source PC Bru.
   left. apply(selected_rebase _ _ _ _ _ (Debt.plus4(Debt.point_store choices parent))).
   + by rewrite Next Store/Debt.plus4(low_low _(leqnn 39)).
   + apply(SL.sequential_path _ _ _ _ _ _ _ plan). by rewrite -Store.
Qed.
Lemma raw_decidable cause:{J.raw_compatibility cause}+{~J.raw_compatibility cause}.
Proof. destruct cause;cbn[J.raw_compatibility];apply List.list_eq_dec;decide equality. Qed.
Lemma causes_good_or_bad causes:
 (forall cause,List.In cause causes ->J.raw_compatibility cause) \/
 exists cause,List.In cause causes /\~J.raw_compatibility cause.
Proof.
 elim:causes=>[|cause rest IH].
 - left. by move=>other.
 - case:(raw_decidable cause)=>[Good|Bad].
   + destruct IH as[All|[other[Member Bad]]].
     * left. move=>other[Same|Member];first by subst other. exact(All other Member).
     * right. exists other. split;last exact Bad. by right.
   + right. exists cause. split;last exact Bad. by left.
Qed.
Lemma selected_child choices initial whole current expected child rest cursor debts parent first captured records routecursor:
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 SL.selected_route choices initial whole parent first expected routecursor(J.cell_causes child) ->
 Debt.safe_span choices initial whole first captured ->S.execution choices initial whole captured records ->
 IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(Debt.point_store choices captured) ->
 J.capture_id child= P.cycle choices captured ->J.capture_store child=Debt.point_store choices captured ->J.cell_pc child=low 39 routecursor ->
 K.cells_from(L.instance choices initial whole current)(J.cell_prediction child)rest cursor debts ->
 K.cells_from(L.instance choices initial whole current)expected(child::rest)cursor debts.
Proof.
 move=>Domain[e[a[causes[Route[Expected[Cursor Inherited]]]]]]Span Run Capture Id Store PC Tail.
 split;last exact Tail. case Equal:(low 39 e==low 39 a).
 - move/eqP:Equal=>Equal. left. by rewrite PC Cursor Expected Equal.
 - have[All|[cause[Member Bad]]]:=causes_good_or_bad causes.
   + have Same:=L.route_sound _ _ _ _ _ _ _ _ Domain Route All. rewrite Same eq_refl in Equal. discriminate Equal.
   + right. exists cause. split;first exact(Inherited cause Member). split;first exact Bad.
     exists parent,first,captured,records,e,a,causes.
     exact(conj Route(conj Span(conj Run(conj Capture(conj Id(conj Store(conj Member(conj Expected(Logic.eq_trans PC Cursor))))))))).
Qed.
Lemma selected_pending choices initial whole current expected cursor debts parent first:
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 SL.selected_route choices initial whole parent first expected cursor debts ->
 Debt.safe_span choices initial whole first current ->
 K.cells_from(L.instance choices initial whole current)expected[::]cursor debts.
Proof.
 move=>Domain[e[a[causes[Route[Expected[Cursor Inherited]]]]]]Span.
 cbn[K.cells_from]. case Equal:(low 39 e==low 39 a).
 - move/eqP:Equal=>Equal. left. by rewrite Expected Cursor Equal.
 - have[All|[cause[Member Bad]]]:=causes_good_or_bad causes.
   + have Same:=L.route_sound _ _ _ _ _ _ _ _ Domain Route All. rewrite Same eq_refl in Equal. discriminate Equal.
   + right;left. exists cause. split;first exact(Inherited cause Member). split;first exact Bad.
     exists parent,first,e,a,causes. exact(conj Route(conj Span(conj Member(conj Expected Cursor)))).
Qed.
Definition boundary(rest:seq J.cell)(cursor:bits):bits:=
 match rest with[::]=>low 39 cursor|child::_=>J.cell_pc child end.
(* The odd alternative retains the complete actual successor ledger. It does
   not manufacture a blocked epoch: Wait3 can change the physical cursor. *)
Theorem actual_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired rest oldcursor debts owner receipt:
 Eval.eval_module choices F.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(C.zero_sample NutCoreModel.lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last_entry origins items sources owners ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(J.capture_id retired,J.capture_store retired) ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices before)))=J.cell_pc retired ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 K.cells_from(L.instance choices initial(Prefix.samples inputs)before)expected(retired::rest)oldcursor debts ->
 SL.chain choices initial(Prefix.samples inputs)before(retired::rest)oldcursor debts ->
 K.cells_from(L.instance choices initial(Prefix.samples inputs)before)(E.retired_successor receipt)rest oldcursor debts \/
 (E.is_jalr(E.retired_code receipt)=true /\lsb(J.cell_prediction retired)=true /\E.retired_saved_target receipt=J.cell_prediction retired /\
 SL.chain choices initial(Prefix.samples inputs)before(retired::rest)oldcursor debts /\
 low 39(E.retired_successor receipt)<>boundary rest oldcursor).
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger.
 have Finish:K.cells_from(L.instance choices initial(Prefix.samples inputs)before)(E.retired_successor receipt)rest oldcursor debts ->
 K.cells_from(L.instance choices initial(Prefix.samples inputs)before)(E.retired_successor receipt)rest oldcursor debts by [].
 case Rest:rest=>[|child tail]in Chain Ledger Finish|-*.
 - destruct Ledger as[parent[first[Id[Store[[plan]Span]]]]].
   have Paths:=receipt_exit_path choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired parent first oldcursor debts plan Init Domain Run Flow Link EvalAfter Retire Receipt Source PC Store NoRedirect.
   destruct Paths as[Path|[Jalr[Odd[Saved Path]]]].
   + left. apply Finish. exact(selected_pending _ _ _ _ _ _ _ _ _ (proj1 Domain)Path Span).
   + case Equal:(low 39(E.retired_successor receipt)==low 39 oldcursor).
     * left. apply Finish. left. exact(eqP Equal).
     * right. repeat split;try assumption.
       -- exists parent,first. exact(conj Id(conj Store(conj(inhabits plan)Span))).
       -- move=>Same. rewrite Same eq_refl in Equal. discriminate Equal.
 - destruct Ledger as[Adjacent SuffixLedger].
   destruct Adjacent as[parent[first[captured[captured_records[routecursor[Id[Store[[plan][Span[CapturedRun[Capture[ChildId[ChildStore ChildPC]]]]]]]]]]]]].
   have Paths:=receipt_exit_path choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired parent first routecursor(J.cell_causes child)plan Init Domain Run Flow Link EvalAfter Retire Receipt Source PC Store NoRedirect.
   have Tail:=proj2(proj2 Chain).
   destruct Paths as[Path|[Jalr[Odd[Saved Path]]]].
   + left. apply Finish. exact(selected_child _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Domain)Path Span CapturedRun Capture ChildId ChildStore ChildPC Tail).
   + case Equal:(low 39(E.retired_successor receipt)==J.cell_pc child).
     * left. apply Finish. split;last exact Tail. left. exact(Logic.eq_sym(eqP Equal)).
     * right. split;first exact Jalr. split;first exact Odd. split;first exact Saved. split.
       -- split;last exact SuffixLedger. exists parent,first,captured,captured_records,routecursor.
          exact(conj Id(conj Store(conj(inhabits plan)(conj Span(conj CapturedRun(conj Capture(conj ChildId(conj ChildStore ChildPC)))))))).
       -- move=>Same. rewrite Same eq_refl in Equal. discriminate Equal.
Qed.
Theorem actual_remove choices inputs initial before after records entry last_entry origins items sources owners expected last retired rest oldcursor newcursor debts owner receipt:
 Eval.eval_module choices F.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(C.zero_sample NutCoreModel.lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last_entry origins items sources owners ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(J.capture_id retired,J.capture_store retired) ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices before)))=J.cell_pc retired ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 W.quiet choices initial(Prefix.samples inputs)before after ->low 39 oldcursor=low 39 newcursor ->
 K.cells_from(L.instance choices initial(Prefix.samples inputs)before)expected(retired::rest)oldcursor debts ->
 SL.chain choices initial(Prefix.samples inputs)before(retired::rest)oldcursor debts ->
 K.cells_from(L.instance choices initial(Prefix.samples inputs)after)(E.advance choices before after expected last).1 rest newcursor debts \/
 (E.is_jalr(E.retired_code receipt)=true /\lsb(J.cell_prediction retired)=true /\E.retired_saved_target receipt=J.cell_prediction retired /\
 SL.chain choices initial(Prefix.samples inputs)before(retired::rest)oldcursor debts /\
 low 39(E.retired_successor receipt)<>boundary rest oldcursor).
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Clear Quiet Cursor Chain Ledger.
 have Result:=actual_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired rest oldcursor debts owner receipt Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger.
 destruct Result as[New|Odd];last by right.
 left. rewrite/E.advance Clear Retire Receipt /=. exact(quiet_chain _ _ _ _ _ _ _ _ _ _ Quiet Cursor New).
Qed.
End IMPCSuccessorRetirement.
