From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCSuccessorRetirement IMPCReceiptLedgerLift IMCFCapturePCEven IMPCReceiptCausalProvenance IMPCActualSuccessorLedger IMBRUCurrentReceiptNoRedirect.
Module IMPCOddReceiptEntry.
Module X:=IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.
Module SL:=IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.
Module R:=IMPCActualCausalRoutes.IMPCActualCausalRoutes.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module F:=LoFormalExpr.LoFormalExpr.
Module C:=LoCircuit.LoCircuit.
Module Eval:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Lemma actual_entry choices inputs initial before after records entry last origins items sources owners owner receipt parent:
 Eval.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last origins items sources owners ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 owners owner=Some(P.cycle choices parent,Debt.point_store choices parent) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 E.is_jalr(E.retired_code receipt)=true ->is_zero(Store.acc 46584%num(Debt.point_store choices before))=true ->
 lsb(E.retired_saved_target receipt)=true ->
 X.receipt_entry choices initial(Prefix.samples inputs)parent(E.retired_successor receipt) /\
 lsb(low 39(Store.acc 51298%num(Debt.point_store choices parent)))=true.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd.
 have Bru:E.is_bru(E.retired_code receipt)=true by rewrite/E.is_bru Jalr orbT.
 have Saved:=IMBRUCurrentReceiptNoRedirect.IMBRUCurrentReceiptNoRedirect.current_receipt_prediction choices inputs initial before after records entry last origins items sources owners owner receipt(J.CFCell(P.cycle choices parent)(Debt.point_store choices parent)J.Buffered[::])Init Domain Run Flow Source Link EvalAfter Retire Receipt NoRedirect Bru.
 change(E.retired_saved_target receipt=low 39(Store.acc 51298%num(Debt.point_store choices parent)))in Saved.
 split.
 - exact(X.actual_jalr choices initial(Prefix.samples inputs)parent(E.retired_successor receipt)before after records entry last origins items sources owners owner receipt Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Saved Odd Logic.eq_refl).
 - by rewrite -Saved.
Qed.
(* The actual receipt determines the normalized entry. The physical route
   remains intact, including its original raw input and complete cause list. *)
Lemma normalized_path choices initial whole parent first expected cursor debts:
 X.receipt_entry choices initial whole parent expected ->
 SL.selected_route choices initial whole parent first(Store.acc 51298%num(Debt.point_store choices parent))cursor debts ->
 exists raw actual causes,
 R.route choices initial whole parent first raw actual causes /\
 X.route choices initial whole parent first expected actual causes /\
 low 39 raw=low 39(Store.acc 51298%num(Debt.point_store choices parent)) /\
 low 39 cursor=low 39 actual /\(forall cause,List.In cause causes ->List.In cause debts).
Proof.
 move=>Entry[raw[actual[causes[Route[Input[Output Inherited]]]]]].
 exists raw,actual,causes. split;first exact Route. split.
 - exact(X.normalized_receipt choices initial whole parent first expected raw actual causes Entry(Logic.eq_sym Input)Route).
 - exact(conj(Logic.eq_sym Input)(conj Output Inherited)).
Qed.
Lemma odd_route_end choices initial whole parent first raw actual causes:
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 R.route choices initial whole parent first raw actual causes ->
 low 39 raw=low 39(Store.acc 51298%num(Debt.point_store choices parent)) ->
 lsb(low 39(Store.acc 51298%num(Debt.point_store choices parent)))=true ->
 (forall cause,List.In cause causes ->J.raw_compatibility cause) ->lsb(low 39 actual)=true.
Proof.
 move=>Domain Route Input Odd Compatible.
 have Same:=R.route_sound _ _ _ _ _ _ _ _ Domain Route Compatible.
 by rewrite -Same Input.
Qed.
Lemma adjacent_explanations choices initial whole parentcell child expected:
 (forall parent,J.capture_id parentcell= P.cycle choices parent ->J.capture_store parentcell=Debt.point_store choices parent ->
 X.receipt_entry choices initial whole parent expected /\lsb(low 39(Store.acc 51298%num(Debt.point_store choices parent)))=true) ->
 SL.adjacent choices initial whole parentcell child ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 exists causes,(forall cause,List.In cause causes ->List.In cause(J.cell_causes child)) /\
 (forall cause,List.In cause causes ->X.cell_fact choices initial whole expected child cause) /\
 ((forall cause,List.In cause causes ->J.raw_compatibility cause) ->lsb(J.cell_pc child)=true).
Proof.
 move=>Entry[parent[first[captured[records[cursor[Id[Store[[plan][Span[Run[Capture[ChildId[ChildStore PC]]]]]]]]]]]]]Domain.
 have[Receipt Odd]:=Entry parent Id Store.
 have[raw[actual[causes[Route[Normalized[Input[Output Inherited]]]]]]]:=normalized_path _ _ _ _ _ _ _ _ Receipt(SL.prediction_path _ _ _ _ _ _ _ plan).
 exists causes. split;first exact Inherited. split.
 - move=>cause Member. exists parent,first,captured,records,expected,actual,causes.
   exact(conj Normalized(conj Span(conj Run(conj Capture(conj ChildId(conj ChildStore(conj Member(conj Logic.eq_refl(Logic.eq_trans PC Output))))))))).
 - move=>Compatible. rewrite PC Output. exact(odd_route_end _ _ _ _ _ _ _ _ Domain Route Input Odd Compatible).
Qed.
Lemma pending_explanations choices initial whole current parentcell expected cursor debts:
 (forall parent,J.capture_id parentcell= P.cycle choices parent ->J.capture_store parentcell=Debt.point_store choices parent ->
 X.receipt_entry choices initial whole parent expected /\lsb(low 39(Store.acc 51298%num(Debt.point_store choices parent)))=true) ->
 SL.pending choices initial whole current parentcell cursor debts ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 exists causes,(forall cause,List.In cause causes ->List.In cause debts) /\
 (forall cause,List.In cause causes ->X.pending choices initial whole current expected cursor cause) /\
 ((forall cause,List.In cause causes ->J.raw_compatibility cause) ->lsb(low 39 cursor)=true).
Proof.
 move=>Entry[parent[first[Id[Store[[plan]Span]]]]]Domain.
 have[Receipt Odd]:=Entry parent Id Store.
 have[raw[actual[causes[Route[Normalized[Input[Output Inherited]]]]]]]:=normalized_path _ _ _ _ _ _ _ _ Receipt(SL.prediction_path _ _ _ _ _ _ _ plan).
 exists causes. split;first exact Inherited. split.
 - move=>cause Member. exists parent,first,expected,actual,causes.
   exact(conj Normalized(conj Span(conj Member(conj Logic.eq_refl Output)))).
 - move=>Compatible. rewrite Output. exact(odd_route_end _ _ _ _ _ _ _ _ Domain Route Input Odd Compatible).
Qed.
Theorem actual_adjacent_explanations choices inputs initial before after records entry last origins items sources owners owner receipt parentcell child:
 Eval.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last origins items sources owners ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 owners owner=Some(J.capture_id parentcell,J.capture_store parentcell) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 E.is_jalr(E.retired_code receipt)=true ->is_zero(Store.acc 46584%num(Debt.point_store choices before))=true ->
 lsb(E.retired_saved_target receipt)=true ->
 SL.adjacent choices initial(Prefix.samples inputs)parentcell child ->
 exists causes,(forall cause,List.In cause causes ->List.In cause(J.cell_causes child)) /\
 (forall cause,List.In cause causes ->X.cell_fact choices initial(Prefix.samples inputs)(E.retired_successor receipt)child cause) /\
 ((forall cause,List.In cause causes ->J.raw_compatibility cause) ->lsb(J.cell_pc child)=true).
Proof.
 move=>Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Adjacent.
 apply(adjacent_explanations choices initial(Prefix.samples inputs)parentcell child(E.retired_successor receipt));[|exact Adjacent|exact(proj1 Domain)].
 move=>parent Id Store. apply(actual_entry choices inputs initial before after records entry last origins items sources owners owner receipt parent Init Domain Run Flow Link EvalAfter);try assumption.
 by rewrite -Id -Store.
Qed.
Theorem actual_pending_explanations choices inputs initial before after records entry last origins items sources owners owner receipt parentcell cursor debts:
 Eval.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last origins items sources owners ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 owners owner=Some(J.capture_id parentcell,J.capture_store parentcell) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 E.is_jalr(E.retired_code receipt)=true ->is_zero(Store.acc 46584%num(Debt.point_store choices before))=true ->
 lsb(E.retired_saved_target receipt)=true ->
 SL.pending choices initial(Prefix.samples inputs)before parentcell cursor debts ->
 exists causes,(forall cause,List.In cause causes ->List.In cause debts) /\
 (forall cause,List.In cause causes ->X.pending choices initial(Prefix.samples inputs)before(E.retired_successor receipt)cursor cause) /\
 ((forall cause,List.In cause causes ->J.raw_compatibility cause) ->lsb(low 39 cursor)=true).
Proof.
 move=>Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Pending.
 apply(pending_explanations choices initial(Prefix.samples inputs)before parentcell(E.retired_successor receipt)cursor debts);[|exact Pending|exact(proj1 Domain)].
 move=>parent Id Store. apply(actual_entry choices inputs initial before after records entry last origins items sources owners owner receipt parent Init Domain Run Flow Link EvalAfter);try assumption.
 by rewrite -Id -Store.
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
Lemma pending_await_chain choices reset_sample initial whole current expected cursor debts cache relay q seed pending0 anchor:
 Eval.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 IMFetchActivePendingHistory.IMFetchActivePendingHistory.history choices initial whole current cache relay q seed pending0 ->
 J.cursor_realized choices current q pending0(J.AwaitInput anchor) ->low 39 cursor=low 39 anchor ->
 (exists causes,(forall cause,List.In cause causes ->List.In cause debts) /\
 (forall cause,List.In cause causes ->X.pending choices initial whole current expected cursor cause) /\
 ((forall cause,List.In cause causes ->J.raw_compatibility cause) ->lsb(low 39 cursor)=true)) ->
 IMPCJointSchema.IMPCJointSchema.cells_from(X.instance choices initial whole current)expected[::]cursor debts.
Proof.
 move=>Init Domain History Realized Cursor[causes[Inherited[Explains Odd]]].
 have[All|[cause[Member Bad]]]:=causes_good_or_bad causes.
 - right;right. have OddCursor:=Odd All.
   have OddAnchor:lsb anchor=true by rewrite Cursor(@lsb_low anchor 39 (erefl true:0<39))in OddCursor.
   exact(R.actual_odd choices initial whole current expected cursor reset_sample cache relay q seed pending0 anchor Init Domain History Realized OddAnchor Cursor).
 - right;left. exists cause. exact(conj(Inherited cause Member)(conj Bad(Explains cause Member))).
Qed.
Theorem actual_pending_await_input choices inputs initial before after records entry last origins items sources owners owner receipt parentcell cursor debts cache relay q seed pending0 anchor:
 Eval.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last origins items sources owners ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 owners owner=Some(J.capture_id parentcell,J.capture_store parentcell) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 E.is_jalr(E.retired_code receipt)=true ->is_zero(Store.acc 46584%num(Debt.point_store choices before))=true ->
 lsb(E.retired_saved_target receipt)=true ->
 SL.pending choices initial(Prefix.samples inputs)before parentcell cursor debts ->
 IMFetchActivePendingHistory.IMFetchActivePendingHistory.history choices initial(Prefix.samples inputs)before cache relay q seed pending0 ->
 J.cursor_realized choices before q pending0(J.AwaitInput anchor) ->low 39 cursor=low 39 anchor ->
 IMPCJointSchema.IMPCJointSchema.cells_from(X.instance choices initial(Prefix.samples inputs)before)(E.retired_successor receipt)[::]cursor debts.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Pending History Realized Cursor.
 have Explained:=actual_pending_explanations choices inputs initial before after records entry last origins items sources owners owner receipt parentcell cursor debts Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Pending.
 exact(pending_await_chain choices _ initial(Prefix.samples inputs)before(E.retired_successor receipt)cursor debts cache relay q seed pending0 anchor Init(proj1 Domain)History Realized Cursor Explained).
Qed.
Lemma adjacent_child_even choices initial whole parentcell child:
 SL.adjacent choices initial whole parentcell child ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->lsb(J.cell_pc child)=false.
Proof.
 move=>[parent[first[captured[records[cursor[Id[Store[Plan[Span[Run[Capture[ChildId[ChildStore PC]]]]]]]]]]]]]Domain.
 rewrite/J.cell_pc ChildStore.
 exact(IMCFCapturePCEven.IMCFCapturePCEven.actual_capture_low_even choices initial whole captured records Run Domain Capture).
Qed.
Theorem actual_adjacent_entry choices inputs initial before after records entry last origins items sources owners owner receipt parentcell child:
 Eval.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last origins items sources owners ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 owners owner=Some(J.capture_id parentcell,J.capture_store parentcell) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 E.is_jalr(E.retired_code receipt)=true ->is_zero(Store.acc 46584%num(Debt.point_store choices before))=true ->
 lsb(E.retired_saved_target receipt)=true ->
 SL.adjacent choices initial(Prefix.samples inputs)parentcell child ->
 exists cause,List.In cause(J.cell_causes child) /\~J.raw_compatibility cause /\
 X.cell_fact choices initial(Prefix.samples inputs)(E.retired_successor receipt)child cause.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Adjacent.
 have[causes[Inherited[Explains OddEnd]]]:=actual_adjacent_explanations choices inputs initial before after records entry last origins items sources owners owner receipt parentcell child Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Adjacent.
 have Even:=adjacent_child_even _ _ _ _ _ Adjacent(proj1 Domain).
 have[All|[cause[Member Bad]]]:=causes_good_or_bad causes.
 - have Impossible:=OddEnd All. rewrite Even in Impossible. discriminate Impossible.
 - exists cause. exact(conj(Inherited cause Member)(conj Bad(Explains cause Member))).
Qed.
Theorem actual_adjacent_chain choices inputs initial before after records entry last origins items sources owners owner receipt parentcell child rest cursor debts:
 Eval.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last origins items sources owners ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 owners owner=Some(J.capture_id parentcell,J.capture_store parentcell) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 E.is_jalr(E.retired_code receipt)=true ->is_zero(Store.acc 46584%num(Debt.point_store choices before))=true ->
 lsb(E.retired_saved_target receipt)=true ->
 SL.adjacent choices initial(Prefix.samples inputs)parentcell child ->
 IMPCJointSchema.IMPCJointSchema.cells_from(R.instance choices initial(Prefix.samples inputs)before)(J.cell_prediction child)rest cursor debts ->
 IMPCJointSchema.IMPCJointSchema.cells_from(X.instance choices initial(Prefix.samples inputs)before)(E.retired_successor receipt)(child::rest)cursor debts.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Adjacent Tail.
 split;last exact(IMPCReceiptLedgerLift.IMPCReceiptLedgerLift.chain_lift _ _ _ _ _ _ _ _ Tail). right.
 exact(actual_adjacent_entry choices inputs initial before after records entry last origins items sources owners owner receipt parentcell child Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Adjacent).
Qed.
Theorem actual_nonempty_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired child tail oldcursor debts owner receipt:
 Eval.eval_module choices F.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(C.zero_sample NutCoreModel.lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last_entry origins items sources owners ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(J.capture_id retired,J.capture_store retired) ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices before)))=J.cell_pc retired ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 IMPCJointSchema.IMPCJointSchema.cells_from(R.instance choices initial(Prefix.samples inputs)before)expected(retired::child::tail)oldcursor debts ->
 SL.chain choices initial(Prefix.samples inputs)before(retired::child::tail)oldcursor debts ->
 IMPCJointSchema.IMPCJointSchema.cells_from(X.instance choices initial(Prefix.samples inputs)before)(E.retired_successor receipt)(child::tail)oldcursor debts.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger.
 have Result:=IMPCSuccessorRetirement.IMPCSuccessorRetirement.actual_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired(child::tail)oldcursor debts owner receipt Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger.
 destruct Result as[New|[Jalr[Odd[Saved[ActualLedger Unequal]]]]].
 - exact(IMPCReceiptLedgerLift.IMPCReceiptLedgerLift.chain_lift _ _ _ _ _ _ _ _ New).
 - have RawOdd:lsb(E.retired_saved_target receipt)=true by rewrite Saved.
   exact(actual_adjacent_chain choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired child tail oldcursor debts Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect RawOdd(proj1 ActualLedger)(proj2(proj2 Chain))).
Qed.
Theorem actual_empty_remove_await_input choices inputs initial before after records entry last_entry origins items sources owners expected retired oldcursor debts owner receipt cache relay q seed pending0 anchor:
 Eval.eval_module choices F.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(C.zero_sample NutCoreModel.lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last_entry origins items sources owners ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(J.capture_id retired,J.capture_store retired) ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices before)))=J.cell_pc retired ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 IMPCJointSchema.IMPCJointSchema.cells_from(R.instance choices initial(Prefix.samples inputs)before)expected[::retired]oldcursor debts ->
 SL.chain choices initial(Prefix.samples inputs)before[::retired]oldcursor debts ->
 IMFetchActivePendingHistory.IMFetchActivePendingHistory.history choices initial(Prefix.samples inputs)before cache relay q seed pending0 ->
 J.cursor_realized choices before q pending0(J.AwaitInput anchor) ->low 39 oldcursor=low 39 anchor ->
 IMPCJointSchema.IMPCJointSchema.cells_from(X.instance choices initial(Prefix.samples inputs)before)(E.retired_successor receipt)[::]oldcursor debts.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger History Realized Cursor.
 have Result:=IMPCSuccessorRetirement.IMPCSuccessorRetirement.actual_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired[::]oldcursor debts owner receipt Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger.
 destruct Result as[New|[Jalr[Odd[Saved[ActualLedger Unequal]]]]].
 - exact(IMPCReceiptLedgerLift.IMPCReceiptLedgerLift.chain_lift _ _ _ _ _ _ _ _ New).
 - have RawOdd:lsb(E.retired_saved_target receipt)=true by rewrite Saved.
   exact(actual_pending_await_input choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired oldcursor debts cache relay q seed pending0 anchor Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect RawOdd ActualLedger History Realized Cursor).
Qed.
End IMPCOddReceiptEntry.
