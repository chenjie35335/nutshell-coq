From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring TLBExecution
 CSRPortQueueRead CSRPortQueuePush CSRPortIssueRegisters CSRPortIssueCapture
 CSRPortDecoderPaths CSRPortUnitOrigin ActualEdgeSnapshot RFPortObservation RFPortProduct
 MemoryWidthMatch MemoryWidthReference MemoryDataSizes MemoryWidthHistory.
Module MemoryWidthSame.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortDecoderPaths.CSRPortDecoderPaths.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Read.
Context {c ph ss st t} (snap:S.snapshot c ph ss st t).
Theorem same load kind choices init start xs states x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states (x::past) ->
 Store.acc 8367%num x=from_nat 3 1 ->
 MemoryDataSizes.MemoryDataSizes.selected (MemoryWidthReference.opcode load) (C.current_values st)=Some kind ->
 Store.acc 19145%num (C.current_values st)=low 32 (Store.acc 8408%num x) ->
 low 2 (Store.acc 8366%num x)=MemoryWidthMatch.lanes kind /\
 nth false (Store.acc 8366%num x) 3= ~~load.
Proof.
 move=> Init Log U D Word.
 have [xs0 [prev [i [v [Before [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst x.
 have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Before.
 have Live:held Unit (lane_store v)<>zeros 3.
 { change (Store.acc 8367%num (lane_store v)<>zeros 3). rewrite U. discriminate. }
 have [issue [Past Saved]]:=CSRPortUnitIssue.origin _ _ _ xs0 Init _ _ _ _ v Trace Live.
 have UnitIssue:fresh Unit issue=from_nat 3 1:=Logic.eq_trans (Logic.eq_sym (Saved Unit)) U.
 destruct Past as [prefix [x [suffix [before [after [u [List [Run [Eval [En At]]]]]]]]]].
 have N:Store.acc 8937%num issue<>zeros 3.
 { change (C.fit (Fuint 3) (Store.acc 8937%num issue)=from_nat 3 1) in UnitIssue.
   move=> Z. rewrite Z in UnitIssue. discriminate. }
 rewrite At in N.
 have [slot [p [packet [Pos [Push Fields]]]]]:=
    CSRPortUnitOrigin.provenance _ _ _ prefix Init _ _ _ _ u Run N.
 rewrite -At in Fields.
 destruct Push as [p0 [i0 [rest [s0 [s1 [z [_ [_ [_ [_ [_ Packet]]]]]]]]]]]. subst packet.
 have View:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap z.
 change (C.fit (Fuint 3) (Store.acc (output FunctionalUnit) issue)=from_nat 3 1) in UnitIssue.
 rewrite (Fields FunctionalUnit) in UnitIssue.
 have H:=Saved Inst.
 change (Store.acc 8408%num (lane_store v)=C.fit (Fuint 64) (Store.acc (output Instruction) issue)) in H.
 rewrite H Fields in Word. unfold lane_store at 1 in Word.
 rewrite (word_value View) in Word.
 change (Store.acc 19145%num (C.current_values st)=low 32 (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc (word p) (C.current_values (view_state z)))))) in Word.
 rewrite fit_idempotent fit_uint_low (low_low _ (Logic.eq_refl true:32<=64)) in Word.
 have Data:=Saved Func.
 change (Store.acc 8366%num (lane_store v)=C.fit (Fuint 7) (Store.acc (output Op) issue)) in Data.
 rewrite Data Fields.
 exact (MemoryWidthMatch.matches View p load snap kind D Word UnitIssue).
Qed.
End Read.
Print Assumptions same.
End MemoryWidthSame.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 CSRPortIssueRegisters CSRPortIssueCapture CSRPortThreeView EventPortSignals CheckerWiring
 ActualEdgeSnapshot RFPortObservation RFPortProduct MemoryLaneReference MemoryLaneDecode
 MemoryWidthReference MemoryWidthMatch.
Module MemoryWidthInterval.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
(* Source can have been captured in the retiring EX sample itself, or
   while that EX instruction was waiting with the issue strobe low. *)
Inductive resident:Store.t -> seq Store.t -> Store.t -> Prop :=
| now x xs:resident x xs x
| stalled x y xs q:is_zero (Store.acc 8924%num y)=true ->
    resident y xs q -> resident x (y::xs) q.
Lemma retained choices start x older q:
 resident x older q -> forall xs state,
 RFObservation.logged choices start xs state (x::older) ->
 Store.acc 8408%num x=Store.acc 8408%num q.
Proof.
 move=> H. induction H as [x xs|x y past q Quiet Old IH];move=> path state Log;first reflexivity.
 have [p [s1 [i [u [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [r [s0 [j [v [Mid [Y _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 refine (Logic.eq_trans _ (IH _ _ Tail)).
 subst x y. exact ((proj1 (CSRPortIssueCapture.CSRPortIssueCapture.locked v u)) Quiet CSRPortIssueRegisters.CSRPortIssueRegisters.Inst).
Qed.
Theorem retired choices start xs final y w x past q phase st te read:
 RFObservation.logged choices start xs final (y::w::x::past) ->
 S.snapshot choices phase final st te ->
 enabled (MemoryWidthReference.check read) choices phase st ->
 resident x past q ->
 Store.acc 19145%num (C.current_values st)=low 32 (Store.acc 8408%num q).
Proof.
 move=> Log Snap On Held.
 have [p [s1 [i [u [Tail [Y _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [t [s0 [j [v [Mid [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [s [k [ex [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 rewrite -(retained _ _ _ _ _ Held _ _ Mid) X.
 have [Live _]:=MemoryLaneReference.access Snap read (number (MemoryWidthReference.check read))
  (MemoryWidthReference.reset read) ltac:(destruct read;exact On).
 have [a [b [D _]]]:=MemoryWidthReference.expected Snap read On.
 have [row [In [Decode K]]]:=MemoryWidthMatch.chosen _ _ _ D.
 have /andP[M _]:=N.all_list_member _ _ _ _ (MemoryWidthMatch.cert true read) In.
 have [Real _]:=MemoryLaneDecode.unique Snap _ M Decode.
 have T:=view_root u. rewrite (S.root Snap) in T. have E:=Some_inj T.
 subst st.
 have [I _]:=CSRPortThreeView.CSRPortThreeView.committed ex v u (negbTE Live) Real.
 change (Store.acc 19145%num (C.current_values (view_state u))=
   CSRPortThreeView.CSRPortThreeView.payload (Store.acc 76035%num (C.current_values (view_state ex)))) in I.
 rewrite I (path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap ex) _ _ _ _ EventPortSignals.EventPortSignals.dut).
 rewrite /CSRPortThreeView.CSRPortThreeView.payload -(@low_as_extract 32 _ Logic.eq_refl) !fit_uint_low.
 by rewrite (low_low _ (leqnn 32)) (low_low _ (Logic.eq_refl true:32<=64)).
Qed.
Print Assumptions retired.
End MemoryWidthInterval.
