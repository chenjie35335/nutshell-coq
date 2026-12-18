From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortQueueBanks CSRPortQueueRead CSRPortQueuePushTypes.
From NutFixed Require Import CSRPortQueuePush.
From NutFixed Require Import CSRPortQueueStep CSRPortQueueCursor.
From NutFixed Require Import CSRPortQueueOrigin CSRPortPriority CSRPortDecoderTable CSRPortDecoderPaths CSRPortDecoderOverride
 RFPortJointUnitRegister RFPortJointUnitCapture RFPortJointWBIssueRegisters RFPortJointWBIssueCapture
 RFPortObservation RFPortRun RFPortJointLaneHistory RFPortWriteback RFPortReference RFPortStorage RFPortLocalStep
 RFPortAssertions RFPortTypes RFPortEffect CheckerRoutes DUTAdd64Cone.
From NutProof Require Import ReferenceRFEffectSemantics.
Module RFJointUnitRange.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Definition allowed (x:bits):=x \in [::from_nat 3 0;from_nat 3 1;from_nat 3 2;from_nat 3 3;from_nat 3 4].
Lemma fit_ok x:allowed x ->allowed (C.fit (Fuint 3) x).
Proof.
 rewrite /allowed !in_cons. move=> /orP[/eqP ->|/orP[/eqP ->|/orP[/eqP ->|/orP[/eqP ->|/orP[/eqP ->|H]]]]];try reflexivity.
 discriminate H.
Qed.
Section Table.
Import CSRPortPriority.CSRPortPriority CSRPortDecoderTable.CSRPortDecoderTable.
Definition safe r:=(size (payload r)<=3) && allowed (low 3 (padded 3 (payload r))).
Lemma valid p: all safe (program p FU).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma table_width i j xs:all safe xs ->
 width (Footer i j [::false;false;true] [::true;true]) xs=3.
Proof.
 elim:xs=>[|r xs IH];first reflexivity.
 move=> /andP[/andP[W _] H]. cbn [width]. rewrite (IH H). exact (maxn_idPr W).
Qed.
Lemma outputs choices phase s te src i j xs:
 equations choices phase s te src (Footer i j [::false;false;true] [::true;true]) xs ->
 all safe xs -> allowed (Store.acc (root (Footer i j [::false;false;true] [::true;true]) xs) s).
Proof.
 elim:xs=>[|r xs IH] H V.
 - have [_ E]:=node_legacy _ _ _ _ _ _ _ (H i
    (@Emux VarOrder.T (ref j) (lit [::false;false;true]) (lit [::true;true])) ltac:(by left)) Logic.eq_refl.
   unfold ref,lit in E. rewrite value_mux value_ref !value_literal in E.
   cbn [L.type_of_fexpr] in E. cbn [root final]. rewrite E. case:(is_zero (Store.acc j s));reflexivity.
 - have /andP[/andP[_ A] B]:=V.
   have X:=IH (rest _ _ _ _ _ _ _ _ H) B.
   have E:=select _ _ _ _ _ _ _ _ H.
   rewrite (table_width _ _ _ V) (table_width _ _ _ B) subnn zext0 in E.
   change (allowed (Store.acc (dest r) s)). rewrite E.
   case:(is_zero (Store.acc (test r) s));last exact A.
   rewrite -fit_uint_low. exact (fit_ok _ X).
Qed.
End Table.
Section Decode.
Import CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable
 CSRPortDecoderOverride.CSRPortDecoderOverride.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma decoder p:allowed (decoded FunctionalUnit p s).
Proof.
 have U:allowed (Store.acc (ubase p) s).
 { have H:CSRPortPriority.CSRPortPriority.equations choices phase s te (src p) (bottom p FU) (program p FU).
   { move=> d e M. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member p FU _ M)). }
   destruct p; exact (outputs _ _ _ _ _ _ _ _ H (valid _)). }
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (widths snap);reflexivity.
 have [T1 E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 unfold ref in E1. rewrite value_mux !value_ref value_literal in E1.
 cbn [L.type_of_fexpr] in E1. rewrite TU in E1.
 change (Store.acc (unit p) s = C.fit (Fuint 3)
  (if ~~is_zero (Store.acc (uctl p) s) then [::true;true;false] else zext 0 (Store.acc (ubase p) s))) in E1.
 rewrite (unit_value snap) E1 /fitted zext0. apply fit_ok. apply fit_ok.
 case:(is_zero (Store.acc (uctl p) s));first exact U. reflexivity.
Qed.
End Decode.
Import PCPortQueue.PCPortQueue CSRPortQueueBanks.CSRPortQueueBanks.
Definition constant f := match f with A=>1699%num|B=>1644%num|D=>1589%num|E=>1534%num end.
Definition positions f := match f with A=>[::101766;101986]|B=>[::101821;102041]|D=>[::101876;102096]|E=>[::101931;102151] end.
Definition statements f := [:: @Snode VarOrder.T (constant f) (@Econst VarOrder.T (Fuint 3) (zeros 3));
 @Snode VarOrder.T (initial (FunctionalUnit,f)) (ref (constant f))].
Lemma locations f : CheckerWiring.select (positions f) = statements f.
Proof. destruct f; vm_compute; reflexivity. Qed.
Lemma bounds f : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions f).
Proof. destruct f; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma member f st : List.In st (statements f) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations f). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions f)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds f) M).
Qed.
Lemma reset {choices phase states state te} (snap:S.snapshot choices phase states state te) f :
 Store.acc (initial (FunctionalUnit,f)) (C.current_values state) = zeros 3.
Proof.
 have [T U] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member f
  (@Snode VarOrder.T (constant f) (@Econst VarOrder.T (Fuint 3) (zeros 3))) ltac:(by left))) Logic.eq_refl.
 have [_ V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member f
  (@Snode VarOrder.T (initial (FunctionalUnit,f)) (@Eref VarOrder.T (constant f))) ltac:(right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [L.type_of_fexpr] in V. rewrite V T U value_literal. reflexivity.
Qed.
Section Edges.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p1 s0 i1 s1).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Lemma cleared f : is_zero (Store.acc 2%num x) = false -> retained (FunctionalUnit,f) y = zeros 3.
Proof.
 move=> Rst. rewrite /retained /fitted (CSRPortQueueStep.CSRPortQueueStep.transition v u) Rst /lane_store (reset (PCPortRegisters.PCPortRegisters.snap v)).
 reflexivity.
Qed.
End Edges.
Lemma initialized f choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (reg (FunctionalUnit,f)) (C.current_values st) = zeros 3 /\
 Store.acc (reg (FunctionalUnit,f)) (C.next_registers st) = zeros 3.
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed (FunctionalUnit,f)).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (declared (FunctionalUnit,f)) Q Frame Init).
Qed.
Section Initex.
Import RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters.
Lemma initialized_ex choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (reg Unit) (C.current_values st) = zeros 3 /\
 Store.acc (reg Unit) (C.next_registers st) = zeros 3.
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed Unit).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (declared Unit) Q Frame Init).
Qed.
End Initex.
Section Initwb.
Import RFPortJointUnitRegister.RFPortJointUnitRegister.
Lemma initialized_wb choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (reg FunctionUnit) (C.current_values st) = zeros 3 /\
 Store.acc (reg FunctionUnit) (C.next_registers st) = zeros 3.
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed FunctionUnit).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (declared FunctionUnit) Q Frame Init).
Qed.
End Initwb.
Definition execute choices start xs :=
 R.execute_samples choices 0 [::lo_module_0] (0%num) xs start.
Lemma ex_route:chain S.table S.base CheckerWiring.regs 3 8367%num 7596%num [::94091].
Proof. vm_compute. reflexivity. Qed.
Definition good (s:Store.t):=
 (forall f,allowed (retained (FunctionalUnit,f) s)) /\
 allowed (Store.acc 8367%num s) /\ allowed (Store.acc 8279%num s).
Lemma reachable choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 forall phase prev sample states (u:edge_view choices phase prev sample states),
 execute choices start xs = Some prev -> good (lane_store u).
Proof.
 move=> Init. elim/last_ind: xs => [|xs x IH] phase prev sample states u Trace.
 - change (Some start = Some prev) in Trace. have Same:=Some_inj Trace. subst prev.
   split.
   + move=> f. have [st [Root [_ Z]]]:=initialized f _ _ _ Init.
     rewrite /retained /fitted (carry u _ _ Root) Z. reflexivity.
   + split.
     * have [st [Root [_ Z]]]:=initialized_ex _ _ _ Init.
       have C0:=RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters.carry u RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters.Unit _ Root.
       have V:Store.acc 7596%num (lane_store u)=zeros 3:=eq_trans C0 Z.
       unfold lane_store in V |- *. rewrite (path_value (PCPortRegisters.PCPortRegisters.snap u) _ _ _ _ ex_route) V. reflexivity.
     * have [st [Root [_ Z]]]:=initialized_wb _ _ _ Init.
       have C0:=RFPortJointUnitRegister.RFPortJointUnitRegister.carry u RFPortJointUnitRegister.RFPortJointUnitRegister.FunctionUnit _ Root.
       have V:Store.acc 7484%num (lane_store u)=zeros 3:=eq_trans C0 Z.
       unfold lane_store in V |- *. rewrite (path_value (PCPortRegisters.PCPortRegisters.snap u) _ _ _ _ RFJointWriteOrigin.route) V. reflexivity.
 - unfold execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] (0%num) xs start) => [before|] in Trace; last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] (0%num) [::] before x false) => [next|] in Trace; last discriminate.
   change (Some next = Some prev) in Trace. have Same := Some_inj Trace. subst next.
   have [v _] := successful_edge_view _ _ _ _ _ Ev.
   have [Q [EX WB]]:=IH _ _ _ _ v Pre.
   split.
   + move=> f. case Rst:(is_zero (Store.acc 2%num (lane_store v))).
     * have Saved:=CSRPortQueueStep.CSRPortQueueStep.step v u f Rst FunctionalUnit.
       rewrite Saved. case:(select_source f (lane_store v) (view_types v))=>[p|].
       -- exact (decoder (PCPortRegisters.PCPortRegisters.snap v) p).
       -- exact (Q f).
     * rewrite (cleared v u f Rst). reflexivity.
   + split.
     * have [f Pos]:=CSRPortQueueCursor.CSRPortQueueCursor.cursor _ _ _ xs Init _ _ _ _ v Pre.
       have T:Store.acc 8937%num (lane_store v)=retained (FunctionalUnit,f) (lane_store v):=
         joint (PCPortRegisters.PCPortRegisters.snap v) f Pos FunctionalUnit.
       have E:Store.acc 8367%num (lane_store u)=
        (if is_zero (Store.acc 8924%num (lane_store v)) then Store.acc 8367%num (lane_store v)
         else C.fit (Fuint 3) (Store.acc 8937%num (lane_store v))):=
        RFPortJointWBIssueCapture.RFPortJointWBIssueCapture.step v u RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters.Unit.
       rewrite E T. case:(is_zero (Store.acc 8924%num (lane_store v)));first exact EX.
       exact (fit_ok _ (Q f)).
     * case En:(is_zero (Store.acc 8856%num (lane_store v))).
       -- have Eq:Store.acc 8279%num (lane_store u)=Store.acc 8279%num (lane_store v):=
            proj1 (RFPortJointUnitCapture.RFPortJointUnitCapture.locked v u) En RFPortJointUnitRegister.RFPortJointUnitRegister.FunctionUnit.
          rewrite Eq. exact WB.
       -- rewrite (RFPortJointUnitCapture.RFPortJointUnitCapture.unit_at_wb v u En). exact (fit_ok _ EX).
Qed.
Import RFObservation RFWriteback ReferenceLayout ReferenceTypes RFAssertions RFEffect LoRunPrefixSamples.LoRunPrefixSamples.
Lemma executed choices initial path final stores:
 logged choices initial path final stores ->execute choices initial path=Some final.
Proof.
 move=> Log. unfold execute. induction Log as [|prefix previous prior sample states st Log IH Eval Root];first reflexivity.
 rewrite -cats1 R.execute_samples_append add0n IH. cbn [R.execute_samples]. rewrite Eval. reflexivity.
Qed.
Definition lane_of (tag:bits):=
 if tag==from_nat 3 0 then AluLane else if tag==from_nat 3 1 then LsuLane else
 if tag==from_nat 3 2 then MduLane else if tag==from_nat 3 3 then CsrLane else MouLane.
Definition result_at (s:Store.t):=C.fit (Fuint 64) (Store.acc (reg (lane_of (Store.acc 8279%num s))) s).
Lemma selected s:allowed (Store.acc 8279%num s) -> RFJointWriteOrigin.port s=result_at s.
Proof.
 rewrite /RFJointWriteOrigin.port /result_at /allowed !in_cons.
 move=> /orP[/eqP ->|/orP[/eqP ->|/orP[/eqP ->|/orP[/eqP ->|/orP[/eqP ->|H]]]]];try reflexivity.
 discriminate H.
Qed.
Definition physical e stores:=
 if latest (index e) stores is Some owner then result_at owner else zeros 64.
Lemma history choices init initial path final stores e:
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some initial ->
 logged choices initial path final stores -> RFJointWriteOrigin.physical e stores=physical e stores.
Proof.
 move=> Init Log. induction Log as [|prefix previous prior sample states st Log IH Eval Root];first reflexivity.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have H:=view_root v. rewrite Root in H. have Eq:=Some_inj H. subst st.
 have [_ [_ Ok]]:=reachable _ _ _ prefix Init _ _ _ _ v (executed _ _ _ _ _ Log).
 pose x:=lane_store v.
 change (RFJointWriteOrigin.physical e (x::prior)=physical e (x::prior)).
 rewrite /RFJointWriteOrigin.physical /physical in IH |- *. cbn [latest].
 case:(is_zero (Store.acc 8544%num x));last reflexivity.
 case:(is_zero (Store.acc 8429%num x));first exact IH.
 case:(to_nat (Store.acc 8427%num x)==index e);last exact IH.
 exact (selected x Ok).
Qed.
Lemma before e choices inputs result stores:
 actual_log choices inputs result stores ->
 RFJointWriteOrigin.physical e (behead stores)=physical e (behead stores).
Proof.
 move=> [start [Init Log]]. destruct Log;first reflexivity.
 exact (history _ _ _ _ _ _ e Init Log).
Qed.
Local Notation phase:=LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition scope e choices inputs result:=forall state stores,
 C.state_at [::] (C.final_state result)=Some state ->
 actual_log choices inputs result stores ->
 enabled (target (path e)) choices (phase inputs) state ->
 physical e (behead stores)=
 RFJointReadOrigin.current e (C.current_values state) (behead stores).
Section Exact.
Variables (e:entry) (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Member:List.In e lanes.
Hypothesis Run:generated_lo_run choices inputs=Some result.
Lemma equivalent:
 property (target (path e)) choices (phase inputs) (C.final_state result) <->scope e choices inputs result.
Proof.
 refine (iff_trans (RFJointLaneHistory.equivalent _ _ _ _ Member Run) _).
 split=> H st stores Root Log Enabled.
 - rewrite -(before e _ _ _ _ Log). exact (H _ _ Root Log Enabled).
 - rewrite (before e _ _ _ _ Log). exact (H _ _ Root Log Enabled).
Qed.
End Exact.
End RFJointUnitRange.
Definition unit_range_audit:=(@RFJointUnitRange.outputs,@RFJointUnitRange.decoder,@RFJointUnitRange.reachable,
 @RFJointUnitRange.history,@RFJointUnitRange.equivalent).
Print Assumptions unit_range_audit.
