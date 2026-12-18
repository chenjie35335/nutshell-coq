From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import PCPortQueue PCPortRegisters PCPortCursor PCPortReference PCPortHistory RFPortLink.
Module RFJointPC.
Module T:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma ref_path:chain S.table S.base regs 64 19147%num 11601%num [::32493;91027].
Proof. vm_compute. reflexivity. Qed.
Lemma ex_path:chain S.table S.base regs 39 76112%num 7676%num [::23472;94051].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
(* Cursor is the committed architectural state calculated only from older
   cycles. An empty history does not supply a fabricated initial PC. *)
Fixpoint cursor stores :=
 match stores with
 | [::] => None
 | s::past => if is_zero (Store.acc 10444%num s)
              then option_map (fun pc=>PCPortReference.PCPortReference.retire pc s) (cursor past)
              else Some PCPortReference.PCPortReference.boot
 end.
Lemma next choices start xs final stores : logged choices start xs final stores ->
 forall pc, cursor stores=Some pc ->
 exists st, C.state_at [::] final=Some st /\ Store.acc 11601%num (C.next_registers st)=pc.
Proof.
 move=>Log. induction Log as [|pre prev past sample states st Log IH Eval Root];first by move=>pc.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 move=>pc Hit. change (cursor (lane_store v::past)=Some pc) in Hit.
 exists (view_state v). split;first exact (view_root v).
 rewrite (PCPortReference.PCPortReference.next v) /PCPortReference.PCPortReference.step. cbn [cursor] in Hit.
 case Reset:(is_zero (Store.acc 10444%num (lane_store v))) in Hit |- *;last exact (Some_inj Hit).
 case Old:(cursor past)=>[old|] in Hit;last discriminate.
 have [prior [Prev Val]]:=IH _ Old.
 have Carry:Store.acc 11601%num (lane_store v)=old:=Logic.eq_trans (PCPortRegisters.PCPortRegisters.carry v PCPortRegisters.PCPortRegisters.Arch _ Prev) Val.
 rewrite Carry. have No:Store.acc 10430%num (lane_store v)=[::false]:=PCPortCursor.PCPortCursor.no_sync (PCPortRegisters.PCPortRegisters.snap v).
 rewrite No. exact (Some_inj Hit).
Qed.
Lemma reference choices start xs final u stores pc :
 logged choices start xs final (u::stores) -> cursor stores=Some pc ->
 Store.acc 19147%num u=C.fit (Fuint 64) pc.
Proof.
 move=>Log Track. have [p [old [i [v [Prev [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [prior [Root Val]]:=next _ _ _ _ _ Prev _ Track.
 have Carry:Store.acc 11601%num (lane_store v)=pc:=Logic.eq_trans (PCPortRegisters.PCPortRegisters.carry v PCPortRegisters.PCPortRegisters.Arch _ Root) Val.
 rewrite Eq /lane_store (path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ ref_path).
 unfold lane_store in Carry. by rewrite Carry.
Qed.
Lemma length choices start xs final stores : logged choices start xs final stores -> size xs=size stores.
Proof. move=>Log. induction Log;first reflexivity. by rewrite size_rcons IHLog. Qed.
Section Track.
Variables (f:PCPortQueue.PCPortQueue.slot) (t j i m:nat) (pc:bits).
Hypotheses (TJ:t<j) (JI:j<i) (IM:i<m).
Local Notation packet:=(PCPortHistory.PCPortHistory.packet f t j i m (fun _=>pc)).
Local Notation stages:=(PCPortHistory.PCPortHistory.stages f t j i m (fun _=>pc)).
Fixpoint seen stores :=
 match stores with [::]=>True|s::past=>seen past /\ packet (size past) s end.
Lemma observe choices start xs final stores : logged choices start xs final stores ->
 seen stores ->
 match size xs with
 | 0=>True
 | k.+1=>exists old input (v:edge_view choices (F.Cycle k) old input final),
    packet k (lane_store v) /\ stages k (lane_store v)
 end.
Proof.
 move=>Log. induction Log as [|pre prev past sample states st Log IH Eval Root];first done.
 move=>[Scan Now]. rewrite size_rcons. have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 have Len:=length _ _ _ _ _ Log. rewrite -Len in Now.
 exists prev,sample,v. split;first exact Now.
 specialize (IH Scan). clear Root Eval Len. move: v Now. case N:(size pre)=>[|k] in IH |- *.
 - move=> v Now. unfold PCPortHistory.PCPortHistory.stages. rewrite !ltn0. repeat split;by move=> //.
 - move=> v Now. have [before [other [u [Taken Saved]]]]:=IH.
   exact (PCPortHistory.PCPortHistory.advance f t j i m (fun _=>pc) TJ JI IM u v Taken Saved).
Qed.
Lemma execute choices start xs final x stores :
 logged choices start xs final (x::stores) ->
 seen (x::stores) -> size stores=m -> Store.acc 76112%num x=C.fit (Fuint 39) pc.
Proof.
 move=> Log Track Len.
 have Hist:=observe _ _ _ _ _ Log Track.
 have [pre [prev [sample [v [Old [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have L:size xs=m.+1 by rewrite (length _ _ _ _ _ Log) /= Len.
 rewrite L in Hist. have [prior [input [u [_ [_ [_ [Ex _]]]]]]]:=Hist.
 have R:=view_root v. rewrite (view_root u) in R. have E:=Some_inj R.
 have K:=Ex IM (leqnn m). unfold lane_store in K.
 rewrite Eq /lane_store -E (path_value (PCPortRegisters.PCPortRegisters.snap u) _ _ _ _ ex_path) K T.fit_idempotent. reflexivity.
Qed.
End Track.
Print Assumptions execute.
Print Assumptions reference.
End RFJointPC.
