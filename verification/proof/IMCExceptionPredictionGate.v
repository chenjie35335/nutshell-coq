From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCCaptureClassification IMCOrdinaryCaptureClassification
 IMCPCForceSequentialPrediction IMCWaitingInstructionEncoding IBFWaiting2SequentialPrediction
 IBFCompressedRetainPrediction IMCPCActualSuccessorLedger.
From NutProof Require IMCExceptionWait2Packet.
Module IMCExceptionPredictionGate.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.
Import IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.
Import IMCExceptionWait2Packet.IMCExceptionWait2Packet.
Local Opaque lo_module_0_stmts lo_module_0_ports TE.vtyp Store.acc LoFormalCircuit.LoFormalCircuit.eval_module.

(* A non-branch may inherit a packet prediction only in these cases.
   In particular, state two and forced offset-two captures are absent. *)
Definition prediction_input (s:Store.t) :=
 Store.acc 51294%num s=from_nat 2 3 \/
 (Store.acc 51324%num s=[::false] /\ finish_shape s) \/
 (Store.acc 51324%num s=[::true] /\
  (Store.acc 51406%num s=from_nat 3 2 \/ Store.acc 51406%num s=from_nat 3 6 \/
   nth false(Store.acc 46500%num s)0=true)).
Definition owner_check cause :=
 match cause with
 | FinishPrediction k s=> prediction_input s -> raw_compatibility (FinishPrediction k s)
 | other=> packet_check other
 end.

Lemma compressed_sequential choices (current:point choices) :
 Store.acc 51324%num(point_store choices current)=[::true] ->
 sequential_pc(point_store choices current)=IBFCompressedRetainPrediction.IBFCompressedRetainPrediction.plus2(point_store choices current).
Proof.
 move=>Compressed.
 have Bit:=IBFHalfwordPCContract.IBFHalfwordPCContract.actual_compressed(actual choices current).
 rewrite Compressed /IBFHalfwordPCContract.IBFHalfwordPCContract.compressed IBFCapturedIMWord.IBFCapturedIMWord.extract_zero in Bit.
 unfold sequential_pc,IBFCompressedRetainPrediction.IBFCompressedRetainPrediction.plus2,
  IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment,
  IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary.
 change([::true]=[::~~(low 2(Store.acc 51300%num(point_store choices current))==ones 2)])in Bit.
 case Code:(low 2(Store.acc 51300%num(point_store choices current))==ones 2)in Bit|-*;first discriminate Bit.
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 by rewrite -!to_Zpos_mod_pow2 !LoFirrtl.to_Zpos_addB_ext.
Qed.

Theorem actual_prediction choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(point_store choices current) ->
 let s:=point_store choices current in
 (prediction_input s -> low 39(Store.acc 51298%num s)=sequential_pc s) ->
 low 39(Store.acc 51298%num s)=sequential_pc s.
Proof.
 move=>Run Capture s Law.
 have [Valid [Ready [_ [Mask _]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole current records Run Capture.
 have [Wait2|[Wait3|[extra [State Offsets]]]]:=
   IMCCaptureClassification.IMCCaptureClassification.actual_capture_cases choices initial whole current records Run Capture.
 - have Ordinary:=IMCWaitingInstructionEncoding.IMCWaitingInstructionEncoding.waiting_ordinary
     choices initial whole current records Run (or_introl Wait2).
   have Seq:=IMCPCForceSequentialPrediction.IMCPCForceSequentialPrediction.ordinary_sequential(actual choices current) Ordinary.
   have Prediction:=IBFWaiting2SequentialPrediction.IBFWaiting2SequentialPrediction.actual_sequential(actual choices current) Wait2 Mask.
   rewrite /s /point_store Prediction Seq /plus4 (low_low _ (leqnn 39)). reflexivity.
 - exact(Law(or_introl Wait3)).
 - have Encoding:=IBFHalfwordPCContract.IBFHalfwordPCContract.actual_compressed(actual choices current).
   case Comp:(IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num s))in Encoding.
   + have Retained:forall (upper:bool),Store.acc 51406%num s=from_nat 3(if upper then 4 else 0) ->
       nth false(Store.acc 46500%num s)0=false ->
       low 39(Store.acc 51298%num s)=sequential_pc s.
     { move=>upper Offset Branch.
       have Fire:(lsb(Store.acc 46226%num s)&&lsb(Store.acc 46490%num s))=true by rewrite Valid Ready.
       have Prediction:=IBFCompressedRetainPrediction.IBFCompressedRetainPrediction.actual_retained
         (actual choices current) extra upper State Offset Encoding Branch Fire Mask.
       have Seq:=compressed_sequential choices current Encoding.
       change (low 39(Store.acc 51298%num (point_store choices current))=sequential_pc(point_store choices current)).
       rewrite Seq Prediction /IBFCompressedRetainPrediction.IBFCompressedRetainPrediction.plus2 (low_low _ (leqnn 39)). reflexivity. }
     case Branch:(nth false(Store.acc 46500%num s)0).
     * exact(Law(or_intror(or_intror(conj Encoding(or_intror(or_intror Branch)))))).
     * destruct Offsets as[Zero|[Two|[Four|Six]]].
       -- exact(Retained false Zero Branch).
       -- exact(Law(or_intror(or_intror(conj Encoding(or_introl Two))))).
       -- exact(Retained true Four Branch).
       -- exact(Law(or_intror(or_intror(conj Encoding(or_intror(or_introl Six)))))).
   + have Normal:Store.acc 51294%num s=from_nat 2 0 \/Store.acc 51294%num s=from_nat 2 1.
     { destruct extra;[right|left];exact State. }
     have Apply:finish_shape s -> low 39(Store.acc 51298%num s)=sequential_pc s
       by move=>Shape;exact(Law(or_intror(or_introl(conj Encoding Shape)))).
     have [Zero|[Two|Four]]:=IMCOrdinaryCaptureClassification.IMCOrdinaryCaptureClassification.actual_allowed
       (actual choices current) extra State Encoding Mask Valid.
     * exact(Apply(conj Normal(or_introl Zero))).
     * case Branch:(nth false(Store.acc 46500%num s)1).
       -- exact(Apply(conj Normal(or_intror(or_intror(conj Two Branch))))).
       -- have Prediction:=IMCPCForceSequentialPrediction.IMCPCForceSequentialPrediction.actual_offset_two
            (actual choices current) extra State Two Encoding Branch Mask.
          have Seq:=IMCPCForceSequentialPrediction.IMCPCForceSequentialPrediction.ordinary_sequential(actual choices current) Encoding.
          rewrite /s /point_store Prediction Seq /plus4 (low_low _ (leqnn 39)). reflexivity.
     * exact(Apply(conj Normal(or_intror(or_introl Four)))).
Qed.

Lemma finish_origin k store saved id s :
 List.In (FinishPrediction id s) (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born k store saved) ->
 s=store.
Proof.
 rewrite /IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born.
 move=>Member. destruct(List.in_app_or _ _ _ Member) as [Left|Right].
 - destruct (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num store)) in Left;first contradiction.
   destruct Left as [Eq|Empty];last contradiction. by inversion Eq.
 - case W3:(Store.acc 51294%num store==from_nat 2 3) in Right.
   + destruct Right as [Bad|Bad];[discriminate Bad|contradiction].
   + case W2:(Store.acc 51294%num store==from_nat 2 2) in Right.
     * destruct saved as [[i v]|];last contradiction.
       destruct Right as [Bad|Bad];[discriminate Bad|contradiction].
     * destruct (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.forceb store)
        in Right;cbn[List.In]in Right;intuition discriminate.
Qed.
Theorem from_owner choices initial whole parent child :
 adjacent choices initial whole parent child ->
 forall cause,List.In cause(cell_causes child) -> owner_check cause -> packet_check cause.
Proof.
 move=>Next cause Present Check.
 destruct cause as [id s|k t|sid src cid cur|i a j b];try exact Check.
 destruct Next as [producer [first [captured [records [path [ParentId [ParentStore
   [[Plan] [Span [Run [Capture [ChildId [ChildStore PC]]]]]]]]]]]]].
 destruct Plan as [ledger History [rs RunParent] Link Cap Birth Predicted Sequential].
 rewrite Birth in Present. have Same:=finish_origin _ _ _ _ _ Present. subst s.
 exact(actual_prediction choices initial whole producer rs RunParent Cap Check).
Qed.
End IMCExceptionPredictionGate.
