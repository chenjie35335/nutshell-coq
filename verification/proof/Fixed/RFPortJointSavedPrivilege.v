From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require Import CSRPortStatusCones CSRPortStatusPorts CSRPortStatusTrace
 CSRPortTrapMux CSRPortTrapLogic CSRPortPhysical CSRPortStatusPacked CSRPortStatusShape CSRPortStatusMasks
 CSRPortStatusIntent CSRPortALU CSRPortActivity ActualEdgeSnapshot RegisterEdge.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import RFPortJointStatusCarry CSRPortModeLogic CSRPortStatusPolicy.
From NutFixed Require LatestVisibleWrite.
Module RFJointSavedPrivilege.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortStatusPorts CSRPortStatusBindings CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow
 CSRPortStatusFields.CSRPortStatusFields CSRPortStatusPolicy.CSRPortStatusPolicy
 CSRPortStatusPacked.CSRPortStatusPacked CSRPortReserved.CSRPortReserved CSRPortArithmetic.CSRPortArithmetic
 CSRPortALU.CSRPortALU CSRPortStatusInstructions RFJointStatusCarry.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
(* Exactly the bits carried into the privilege register on MRET/SRET.
   Writes to unrelated status fields impose no condition. *)
Inductive slot:=SPP|ML|MH.
Definition index p:=match p with SPP=>8 |ML=>11 |MH=>12 end.
Definition bit p x:=nth false x (index p).
Lemma bound p:index p<64.
Proof. by destruct p. Qed.
Lemma normal p x:bit p (norm x)=bit p x.
Proof. by rewrite /bit /norm fit_uint_low (nth_low_inside _ _ _ (bound p)). Qed.
Lemma sd_irrelevant p x:bit p (recompute x)=bit p x.
Proof. by destruct p. Qed.
Lemma mask p x y:size x=64 ->bit p (inter x y)=(bit p x && bit p y).
Proof. move=> X. rewrite /inter normal /bit nth_and_bits;first reflexivity. by rewrite X bound. Qed.
Lemma merge_at p x y:size x=64 ->bit p (union x y)=(bit p x || bit p y).
Proof. move=> X. rewrite /union normal /bit nth_or_bits;first reflexivity. by rewrite X bound. Qed.
Lemma size_mask x y:size (inter x y)=64.
Proof. by rewrite /inter width. Qed.
Definition pass p old source:=match p with SPP=>bit p source|_=>bit p old end.
Lemma supervisor p x y:size x=64 ->size y=64 ->
 bit p (writeS x y)=pass p x y /\ bit p (referenceS x y)=pass p x y.
Proof.
 move=> X Y. rewrite /writeS /referenceS /direct /merge !(merge_at _ _ _ (size_mask _ _)).
 rewrite !(mask _ _ _ X) !(mask _ _ _ Y).
 destruct p;cbn [pass];[case:(bit SPP x);case:(bit SPP y)|case:(bit ML x);case:(bit ML y)|case:(bit MH x);case:(bit MH y)];split;reflexivity.
Qed.
Lemma machine p x y:size x=64 ->size y=64 ->
 bit p (writeM x y)=bit p y /\ bit p (referenceM x y)=bit p y.
Proof.
 move=> X Y. rewrite /writeM /referenceM /direct /merge !(merge_at _ _ _ (size_mask _ _)).
 rewrite !(mask _ _ _ X) !(mask _ _ _ Y).
 destruct p;[case:(bit SPP x);case:(bit SPP y)|case:(bit ML x);case:(bit ML y)|case:(bit MH x);case:(bit MH y)];split;reflexivity.
Qed.
Definition put (p:slot) (c:command):option bool:=match c with
 |Machine req=>Some (bit p (data req))
 |Supervisor req=>if p is SPP then Some (bit p (data req)) else None
 |Exception delegated mode=>
   match p with SPP=>if delegated then Some (nth false mode 0) else None
               |ML=>if delegated then None else Some (nth false mode 0)
               |MH=>if delegated then None else Some (nth false mode 1) end
 |ReturnM=>if p is SPP then None else Some false
 |ReturnS _=>if p is SPP then Some false else None
 |ReturnU=>None end.
Definition run (change:option bool) (old:bool):=if change is Some b then b else old.
Lemma size_data r:size (data r)=64.
Proof. destruct r;cbn [data];apply width. Qed.
Lemma dut p c x:size x=64 ->bit p (candidate x c)=run (put p c) (bit p x).
Proof.
 move=> X. destruct c as [r|r|d mode| |flag|].
 - rewrite /candidate sd_irrelevant. exact (proj1 (machine p _ _ X (size_data r))).
 - rewrite /candidate sd_irrelevant (proj1 (supervisor p _ _ X (size_data r))). by destruct p.
 - by destruct p,d.
 - by destruct p.
 - by destruct p.
 by destruct p.
Qed.
Definition spec_put p c:=if c is ReturnS true then None else put p c.
Lemma ref p c x:size x=64 ->bit p (reference x c)=run (spec_put p c) (bit p x).
Proof.
 move=> X. destruct c as [r|r|d mode| |flag|].
 - rewrite /reference sd_irrelevant. exact (proj2 (machine p _ _ X (size_data r))).
 - rewrite /reference sd_irrelevant (proj2 (supervisor p _ _ X (size_data r))). by destruct p.
 - by destruct p,d.
 - by destruct p.
 - by destruct p,flag.
 by destruct p.
Qed.
Definition pulse p (capture:slot->command->option bool) q:=
 if q is Some c then capture p c else None.
Definition issue_port p x:=if reset x then Some (bit p status_reset)
 else pulse p put (status_issue x).
Definition report_port p x:=if active x 10444%num then Some (bit p status_reset)
 else pulse p spec_put (status_reference x).
Definition replay (port:Store.t->option bool) stores:=LatestVisibleWrite.latest port (fun q:bool=>q) false stores.
Lemma advance p q x old:size x=64 ->bit p x=bit p old ->
 bit p (norm (resolve (option_map (candidate x) q) old))=
 run (pulse p put q) (bit p old).
Proof.
 move=> W H. rewrite normal. case:q=>[cmd|];last reflexivity.
 change (bit p (candidate x cmd)=run (put p cmd) (bit p old)). by rewrite (dut _ _ _ W) H.
Qed.
Lemma report_at p q old:size old=64 ->
 bit p (norm (resolve (option_map (reference old) q) old))=
 run (pulse p spec_put q) (bit p old).
Proof.
 move=> W. rewrite normal. case:q=>[cmd|];last reflexivity. exact (ref _ _ _ W).
Qed.
Lemma update p choices init start xs states x past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states (x::past) ->
 bit p (core (x::past))=run (issue_port p x) (bit p (core past)) /\
 bit p (spec (x::past))=run (report_port p x) (bit p (spec past)) /\
 bit p (visible (x::past))=run (pulse p spec_put (status_reference x)) (bit p (spec past)).
Proof.
 move=> Init Log.
 have [p0 [prev [j [v [_ [X [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Size:=RFJointStatusCarry.sized _ _ _ _ _ _ Init Log.
 have Shape:=CSRPortStatusLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortStatusShape.sized (view_root v) in Size.
 rewrite /CSRPortStatusLocal.good (view_root v) in Shape.
 have [Ops Body]:=Shape.
 have [D R]:=status_projection _ Ops (Body (proj1 Size)).
 have Width:=proj1 (proj1 Size).
 fold (lane_store v) in D,R,Width. rewrite -X in D R Width.
 have [[_ [_ Right]] Left]:=RFJointStatusCarry.actual _ _ _ _ _ _ _ Init Log.
 change (Store.acc 21061%num x=spec past) in Right.
 split.
 - cbn [core]. rewrite /RFJointStatusCarry.execute /issue_port.
   case Clear:(reset x);first reflexivity.
   rewrite /issue Clear in D.
   change (option_map (candidate (Store.acc 76599%num x)) (status_issue x)=mstatus_port x) in D.
   rewrite -D. apply (advance _ _ _ _ Width).
   unfold read in Left. exact (Logic.eq_trans (Logic.eq_sym (normal p _)) (f_equal (bit p) Left)).
 have Vis:bit p (report x (spec past))=run (pulse p spec_put (status_reference x)) (bit p (spec past)).
 {
 change (option_map (reference (Store.acc 21061%num x)) (status_reference x)=mstatus_write x) in R.
 rewrite Right in R. rewrite /report -R. apply report_at.
 rewrite (spec_norm past). exact (CSRPortArithmetic.CSRPortArithmetic.width _). }
 split;last exact Vis. cbn [spec]. rewrite /retire /report_port.
 case:(active x 10444%num);first reflexivity. exact Vis.
Qed.
Theorem history p choices init start xs states stores:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states stores ->
 bit p (core stores)=replay (issue_port p) stores /\
 bit p (spec stores)=replay (report_port p) stores.
Proof.
 move=> Init Log. induction Log as [|prefix prev past j now st Tail IH Eval Root].
 - destruct p;split;reflexivity.
 have [D [R _]]:=update p _ _ _ _ _ _ _ Init (RFObservation.append _ _ _ _ _ _ _ _ Tail Eval Root).
 rewrite D R (proj1 IH) (proj2 IH). split;reflexivity.
Qed.
Lemma two x:size x= 2 -> x=[::nth false x 0;nth false x 1].
Proof. by destruct x as [|a [|b [|c xs]]]. Qed.
Lemma one x:size x= 1 -> x=[::nth false x 0].
Proof. by destruct x as [|a [|b xs]]. Qed.
Lemma mpp x:CSRPortModeLogic.CSRPortModeLogic.mpp x=[::bit ML x;bit MH x].
Proof.
 rewrite /CSRPortModeLogic.CSRPortModeLogic.mpp /CSRPortModeLogic.CSRPortModeLogic.narrow fit_uint_low.
 have W:size (extract 12 11 (norm x))= 2 by rewrite size_extract.
 have L:low 2 (extract 12 11 (norm x))=extract 12 11 (norm x) by rewrite -{1}W low_size.
 rewrite L (two _ W) /extract /high size_low -[bit ML x]normal -[bit MH x]normal.
 change ([::nth false (drop 11 (low 13 (norm x))) 0;nth false (drop 11 (low 13 (norm x))) 1]=[::bit ML (norm x);bit MH (norm x)]).
 rewrite !nth_drop (nth_low_inside 13 _ 11 erefl) (nth_low_inside 13 _ 12 erefl). reflexivity.
Qed.

Lemma spp x:CSRPortModeLogic.CSRPortModeLogic.spp x=[::bit SPP x;false].
Proof.
 have W:size (extract 8 8 (norm x))= 1 by rewrite size_extract.
 have A:extract 8 8 (norm x)=[::bit SPP x].
 { rewrite (one _ W) /extract /high size_low -[bit SPP x]normal.
   change ([::nth false (drop 8 (low 9 (norm x))) 0]=[::bit SPP (norm x)]).
   rewrite nth_drop (nth_low_inside 9 _ 8 erefl). reflexivity. }
 rewrite /CSRPortModeLogic.CSRPortModeLogic.spp A. reflexivity.
Qed.
Definition selected (m:bool) x:=if m then CSRPortModeLogic.CSRPortModeLogic.mpp x
 else CSRPortModeLogic.CSRPortModeLogic.spp x.
Definition rows p w x z past:=
 replay (issue_port p) (z::past)=
 run (pulse p spec_put (status_reference w)) (replay (report_port p) (x::z::past)).
Definition sources (m:bool) w x z past:=
 if m then rows ML w x z past /\ rows MH w x z past else rows SPP w x z past.
Lemma projection m a b:selected m a=selected m b <->
 if m then bit ML a=bit ML b /\ bit MH a=bit MH b else bit SPP a=bit SPP b.
Proof.
 destruct m;rewrite /selected.
 - rewrite !mpp. split;first by move=> [-> ->].
   by move=> [-> ->].
 rewrite !spp. split;first by move=> [->].
 by move=> ->.
Qed.
Theorem exact_sources m choices init start xs states w x z past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states (w::x::z::past) ->
 (selected m (core (z::past))=selected m (visible (w::x::z::past)) <-> sources m w x z past).
Proof.
 move=> Init Log.
 have [p1 [s1 [j1 [v1 [Prior _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p0 [s0 [j0 [v0 [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
 have Bit p:bit p (core (z::past))=bit p (visible (w::x::z::past)) <->rows p w x z past.
 { have D:=proj1 (history p _ _ _ _ _ _ Init Before).
   have R:=proj2 (history p _ _ _ _ _ _ Init Prior).
   have V:=proj2 (proj2 (update p _ _ _ _ _ _ _ Init Log)).
   rewrite D V R. exact (iff_refl _). }
 rewrite projection /sources. destruct m;last exact (Bit SPP).
 split;move=> [L H].
 - exact (conj (proj1 (Bit ML) L) (proj1 (Bit MH) H)).
 exact (conj (proj2 (Bit ML) L) (proj2 (Bit MH) H)).
Qed.
End RFJointSavedPrivilege.
Definition saved_privilege_audit:=
 (@RFJointSavedPrivilege.supervisor,@RFJointSavedPrivilege.machine,
 @RFJointSavedPrivilege.dut,@RFJointSavedPrivilege.ref,
 @RFJointSavedPrivilege.update,@RFJointSavedPrivilege.history,
 @RFJointSavedPrivilege.projection,@RFJointSavedPrivilege.exact_sources).
Print Assumptions saved_privilege_audit.

