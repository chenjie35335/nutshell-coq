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
From NutFixed Require Import RFPortJointLoadFUClear RFPortJointUnitRange RFPortJointWBQueueRead RFPortJointWBQueueBanks RFPortJointWBQueueStep RFPortJointWBQueuePush RFPortJointWBIssue RFPortJointEnableOrigin RFPortCSRHistory RFPortProduct RFPortJointWindow.
Module RFJointDecodePair.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Definition alu_tags:=[::1;2;3;4;5;6;7;8;13;33;37;40;45;64;96].
Definition mdu_tags:=[::0;1;2;3;4;5;6;7;8;12;13;14;15].
Definition lsu_tags:=[::0;1;2;3;4;5;6;8;9;10;11;32;33;34;36;37;38;48;49;50;55;99].
Definition known a b:=
 ((a==from_nat 3 0) ==> ((b \in map (from_nat 7) alu_tags) || (extract 4 4 b==[::true]))) &&
 ((a==from_nat 3 2) ==> (b \in map (from_nat 7) mdu_tags)) &&
 ((a==from_nat 3 1) ==> (b \in map (from_nat 7) lsu_tags)).
Section Table.
Import CSRPortPriority.CSRPortPriority CSRPortDecoderTable.CSRPortDecoderTable.
Definition lift fs rows tail b:=low (width fs rows) (zext (width fs rows-width fs tail) b).
Definition seen fs rows r:=low (width fs rows) (padded (width fs rows) (payload r)).
Fixpoint aligned (us fs:seq row):bool:=match us,fs with
 | [::],[::]=>true | u::ut,f::ft=>(test u==test f) && aligned ut ft | _,_=>false end.
Fixpoint pairs (a b:footer) (us fs:seq row):seq (bits*bits):=match us,fs with
 | [::],[::]=>[::(from_nat 3 3,[::false]);(from_nat 3 3,[::true]);(from_nat 3 4,[::false]);(from_nat 3 4,[::true])]
 | u::ut,f::ft=>(seen a us u,seen b fs f)::
    map (fun xy=>(lift a us ut xy.1,lift b fs ft xy.2)) (pairs a b ut ft)
 | _,_=>[::] end.
Lemma tables p:aligned (program p FU) (program p Function).
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma matched choices phase s te source i j k g us fs:
 let a:=Footer i j [::false;false;true] [::true;true] in let b:=Footer k g [::true] [::false] in
 equations choices phase s te source a us -> equations choices phase s te source b fs ->
 aligned us fs ->List.In (Store.acc (root a us) s,Store.acc (root b fs) s) (pairs a b us fs).
Proof.
 move=> a b. elim:us fs=>[|u us IH] [|f fs] H J M;try discriminate M.
 - have [_ U]:=node_legacy _ _ _ _ _ _ _ (H i
     (@Emux VarOrder.T (ref j) (lit [::false;false;true]) (lit [::true;true])) ltac:(by left)) Logic.eq_refl.
   have [_ V]:=node_legacy _ _ _ _ _ _ _ (J k
     (@Emux VarOrder.T (ref g) (lit [::true]) (lit [::false])) ltac:(by left)) Logic.eq_refl.
   unfold ref,lit in U,V. rewrite value_mux value_ref !value_literal in U. rewrite value_mux value_ref !value_literal in V.
   cbn [L.type_of_fexpr] in U,V. change (List.In (Store.acc i s,Store.acc k s)
     [::(from_nat 3 3,[::false]);(from_nat 3 3,[::true]);(from_nat 3 4,[::false]);(from_nat 3 4,[::true])]).
   rewrite U V. case:(is_zero (Store.acc j s));case:(is_zero (Store.acc g s)).
   + left;reflexivity.
   + right;left;reflexivity.
   + do 2 right;left;reflexivity.
   + do 3 right;left;reflexivity.
 have /andP[/eqP Eq A]:=M.
 have Rec:=IH fs (rest _ _ _ _ _ _ _ _ H) (rest _ _ _ _ _ _ _ _ J) A.
 have U:=select _ _ _ _ _ _ _ _ H. have V:=select _ _ _ _ _ _ _ _ J.
 change (List.In (Store.acc (dest u) s,Store.acc (dest f) s) (pairs a b (u::us) (f::fs))).
 rewrite U V Eq. case:(is_zero (Store.acc (test f) s));last by left.
 right. exact (List.in_map _ _ _ Rec).
Qed.
Definition sane a b:=known (C.fit (Fuint 3) a) (C.fit (Fuint 7) b).
Lemma good_tables p:all (fun xy=>sane xy.1 xy.2) (pairs (bottom p FU) (bottom p Function) (program p FU) (program p Function)).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma bare {choices phase states st te} (snap:S.snapshot choices phase states st te) p:
 let s:=C.current_values st in sane (Store.acc (CSRPortDecoderOverride.CSRPortDecoderOverride.ubase p) s)
 (Store.acc (CSRPortDecoderOverride.CSRPortDecoderOverride.fbase p) s).
Proof.
 pose s:=C.current_values st.
 have H:forall col,equations choices phase s te (src p) (bottom p col) (program p col).
 { move=> col d e M. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member p col _ M)). }
 have Match:=tables p. have Check:=good_tables p.
 have U:=H FU. have V:=H Function. destruct p;
   exact (N.all_list_member _ _ _ _ Check (matched _ _ _ _ _ _ _ _ _ _ _ U V Match)).
Qed.
End Table.
Section Flags.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import RFJointLoadFUClear.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma equal_or p d e a b z:List.In (or_node d a z) (statements p) ->List.In (or_node e b z) (statements p) ->
 TE.vtyp a te=TE.vtyp b te ->Store.acc a s=Store.acc b s ->
 TE.vtyp d te=TE.vtyp e te /\ Store.acc d s=Store.acc e s.
Proof.
 move=> A B T V. unfold or_node,ref in A,B.
 have [T1 V1]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p _ A)) Logic.eq_refl.
 have [T2 V2]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p _ B)) Logic.eq_refl.
 rewrite value_binary !value_ref in V1. rewrite value_binary !value_ref in V2. cbn [L.type_of_fexpr] in T1,T2,V1,V2.
 rewrite T in T1,V1. rewrite V in V1. split;[exact (Logic.eq_trans T1 (Logic.eq_sym T2))|exact (Logic.eq_trans V1 (Logic.eq_sym V2))].
Qed.
Lemma together p: Store.acc (kflag p) s=Store.acc (fflag p) s.
Proof.
 have [T V]:=equal_or p (kpre p) (fpre p) (irq p) (irq p) (page p)
   ltac:(do 3 right;by left) ltac:(do 5 right;by left) Logic.eq_refl Logic.eq_refl.
 exact (proj2 (equal_or p (kflag p) (fflag p) _ _ (access p)
   ltac:(do 4 right;by left) ltac:(do 6 right;by left) T V)).
Qed.
End Flags.
Import CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderOverride.CSRPortDecoderOverride.
Definition choose (p:bool) (x y:VarOrder.T):=if p then x else y.
Definition pick_alt p:=choose p 85460%num 84075%num.
Definition mid_alt p:=choose p 85463%num 84078%num.
Definition top_alt p:=choose p 85461%num 84076%num.
Definition opmux d i v a:=@Snode VarOrder.T d
 (@Emux VarOrder.T (ref i) (@Econst VarOrder.T (Fuint 7) (from_nat 7 v)) (ref a)).
Definition muxes p:=[::opmux (pick_alt p) (choose p 85472%num 84087%num) 92 (tmp p);
 opmux (mid_alt p) (choose p 85468%num 84083%num) 94 (pick_alt p);
 opmux (top_alt p) (choose p 85464%num 84079%num) 92 (mid_alt p);
 @Snode VarOrder.T (alt p) (@Emux VarOrder.T (ref (choose p 85462%num 84077%num)) (ref (top_alt p)) (ref (pick_alt p)))].
Definition positions (p:bool):=if p then [::11620;11625;11629;11630] else [::13167;13172;13176;13177].
Lemma locations p:CheckerWiring.select (positions p)=muxes p.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma bounds p:let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions p).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma contains p st:List.In st (muxes p)->List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations p). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions p)).
 move=> i H. exact (N.all_list_member _ _ _ _ (bounds p) H).
Qed.
Definition alternate f g:=g=f \/ g=from_nat 7 92 \/ g=from_nat 7 94.
Lemma route u f g:RFJointUnitRange.allowed u -> known u f -> alternate f g ->
 known u (if ~~is_zero (C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (Fuint 1) u [::false]))
 then g else f).
Proof.
 rewrite /RFJointUnitRange.allowed !in_cons.
 move=> /orP[/eqP->|/orP[/eqP->|/orP[/eqP->|/orP[/eqP->|/orP[/eqP->|H]]]]] K A;try discriminate H;try exact K.
 change (known (from_nat 3 0) g). case:A=>[->|[->|->]];try exact K;reflexivity.
Qed.
Section Decoder.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma stage p d i v a:List.In (opmux d i v a) (muxes p) ->TE.vtyp a te=Fuint 7 ->
 TE.vtyp d te=Fuint 7 /\ (Store.acc d s=from_nat 7 v \/ Store.acc d s=C.fit (Fuint 7) (Store.acc a s)).
Proof.
 move=> M TypeA. unfold opmux,ref in M.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (contains p _ M)) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in V. cbn [L.type_of_fexpr] in T,V. rewrite TypeA in T,V.
 split;first exact T. rewrite V. case:(is_zero (Store.acc i s)).
 - right. change (C.fit (Fuint 7) (zext 0 (Store.acc a s))=C.fit (Fuint 7) (Store.acc a s)). by rewrite zext0.
 left. change (C.fit (Fuint 7) (zext 0 (from_nat 7 v))=from_nat 7 v).
 rewrite zext0. exact (fit_at_width _ _ (size_from_nat _ _)).
Qed.
Lemma remap p:TE.vtyp (tmp p) te=Fuint 7 ->
 alternate (C.fit (Fuint 7) (Store.acc (tmp p) s)) (C.fit (Fuint 7) (Store.acc (alt p) s)).
Proof.
 move=> T.
 have [A X]:=stage p (pick_alt p) (choose p 85472%num 84087%num) 92 _ ltac:(by left) T.
 have [B Y]:=stage p (mid_alt p) (choose p 85468%num 84083%num) 94 _ ltac:(right;by left) A.
 have [D Z]:=stage p (top_alt p) (choose p 85464%num 84079%num) 92 _ ltac:(do 2 right;by left) B.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (contains p
  (@Snode VarOrder.T (alt p) (@Emux VarOrder.T (ref (choose p 85462%num 84077%num)) (ref (top_alt p)) (ref (pick_alt p))))
   ltac:(do 3 right;by left))) Logic.eq_refl.
 unfold ref in V. rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V. rewrite A D in V.
 change (Store.acc (alt p) s=C.fit (Fuint 7) (if ~~is_zero (Store.acc (choose p 85462%num 84077%num) s)
  then zext 0 (Store.acc (top_alt p) s) else zext 0 (Store.acc (pick_alt p) s))) in V.
 rewrite V !zext0 fit_idempotent.
 have Base:alternate (C.fit (Fuint 7) (Store.acc (tmp p) s)) (C.fit (Fuint 7) (Store.acc (pick_alt p) s)).
 { case:X=>->;first by right;left. rewrite fit_idempotent. by left. }
 case:(is_zero _);first exact Base. case:Z=>->;first by right;left.
 rewrite fit_idempotent. case:Y=>->;first by right;right.
 by rewrite fit_idempotent.
Qed.
Theorem decode p:known (decoded FunctionalUnit p s) (decoded Op p s).
Proof.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (widths snap);reflexivity.
 have TF : TE.vtyp (fbase p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have TA : TE.vtyp (alt p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have [T1 E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 have [T2 E2] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (tmp p) (@Emux VarOrder.T (ref (fctl p)) zero (ref (fbase p)))) ltac:(do 2 right;by left))) Logic.eq_refl.
 have [T3 E3] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (alu p) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (unit p)) zero)) ltac:(do 3 right;by left))) Logic.eq_refl.
 have [T4 E4] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (function p) (@Emux VarOrder.T (ref (alu p)) (ref (alt p)) (ref (tmp p)))) ltac:(do 4 right;by left))) Logic.eq_refl.
 unfold ref,zero in E2,E3. unfold ref in E1,E4.
 rewrite value_mux !value_ref value_literal in E1. rewrite value_mux !value_ref value_literal in E2.
 rewrite value_binary value_ref value_literal in E3.
 rewrite value_mux !value_ref in E4.
 cbn [L.type_of_fexpr ref zero] in T1,T2,E1,E2,E3,E4.
 rewrite TU in T1,E1. rewrite TF in T2,E2.
 rewrite T1 in E3. rewrite TA T2 in E4.
 change (Store.acc (unit p) s = C.fit (Fuint 3)
  (if ~~is_zero (Store.acc (uctl p) s) then [::true;true;false] else zext 0 (Store.acc (ubase p) s))) in E1.
 change (Store.acc (tmp p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (fctl p) s) then zeros 7 else zext 0 (Store.acc (fbase p) s))) in E2.
 change (Store.acc (function p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (alu p) s) then zext 0 (Store.acc (alt p) s) else zext 0 (Store.acc (tmp p) s))) in E4.
 have Equal:Store.acc (uctl p) s=Store.acc (fctl p) s:=together snap p.
 have U:=RFJointUnitRange.decoder snap p. rewrite (unit_value snap) /fitted E1 fit_idempotent in U.
 have Jump:=remap p T2.
 rewrite (unit_value snap) (function_value snap) /fitted E4 !zext0 !fit_idempotent E3 E1 fit_idempotent.
 rewrite E2 fit_idempotent in Jump. rewrite E2.
 rewrite Equal zext0 in U. rewrite !zext0 in Jump. rewrite Equal !zext0.
 case F:(is_zero (Store.acc (fctl p) s)) in U Jump |- *;last reflexivity.
 have A:=route _ _ _ U (bare snap p) Jump.
 change (known (C.fit (Fuint 3) (Store.acc (ubase p) s))
 (C.fit (Fuint 7) (if ~~is_zero (C.fit (Fuint 1)
 (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (Fuint 1) (C.fit (Fuint 3) (Store.acc (ubase p) s)) [::false]))
 then Store.acc (alt p) s else C.fit (Fuint 7) (Store.acc (fbase p) s)))).
 case:(is_zero _) in A |- *;first by rewrite fit_idempotent. exact A.
Qed.
End Decoder.
End RFJointDecodePair.
Module RFJointDecodeWindow.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane RFJointDecodePair PCPortQueue.PCPortQueue
 RFPortJointWBQueueRead.RFPortJointWBQueueRead RFPortJointWBQueueBanks.RFPortJointWBQueueBanks RFPortJointWBQueuePush.RFPortJointWBQueuePush.
Definition constant f := match f with A=>1695%num|B=>1640%num|D=>1585%num|E=>1530%num end.
Definition positions f := match f with A=>[::101770;101990]|B=>[::101825;102045]|D=>[::101880;102100]|E=>[::101935;102155] end.
Definition statements f := [:: @Snode VarOrder.T (constant f) (@Econst VarOrder.T (Fuint 1) (zeros 1));
 @Snode VarOrder.T (initial (WriteEnable,f)) (ref (constant f))].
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
 Store.acc (initial (WriteEnable,f)) (C.current_values state) = zeros 1.
Proof.
 have [T U] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member f
  (@Snode VarOrder.T (constant f) (@Econst VarOrder.T (Fuint 1) (zeros 1))) ltac:(by left))) Logic.eq_refl.
 have [_ V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member f
  (@Snode VarOrder.T (initial (WriteEnable,f)) (@Eref VarOrder.T (constant f))) ltac:(right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [L.type_of_fexpr] in V. rewrite V T U value_literal. reflexivity.
Qed.
Section Edges.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p1 s0 i1 s1).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Lemma cleared f : is_zero (Store.acc 2%num x) = false -> retained (WriteEnable,f) y = zeros 1.
Proof.
 move=> Rst. rewrite /retained /fitted (RFPortJointWBQueueStep.RFPortJointWBQueueStep.transition v u) Rst /lane_store (reset (PCPortRegisters.PCPortRegisters.snap v)).
 reflexivity.
Qed.
End Edges.
Lemma initialized f choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (reg (WriteEnable,f)) (C.current_values st) = zeros 1 /\
 Store.acc (reg (WriteEnable,f)) (C.next_registers st) = zeros 1.
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed (WriteEnable,f)).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (declared (WriteEnable,f)) Q Frame Init).
Qed.
Definition issued_ok f s:=is_zero (retained (WriteEnable,f) s)=false ->
 known (CSRPortQueuePush.CSRPortQueuePush.retained (CSRPortQueueRead.CSRPortQueueRead.FunctionalUnit,f) s)
 (CSRPortQueuePush.CSRPortQueuePush.retained (CSRPortQueueRead.CSRPortQueueRead.Op,f) s).
Lemma queue choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 forall phase prev sample states (u:edge_view choices phase prev sample states),
 RFJointUnitRange.execute choices start xs=Some prev ->forall f,issued_ok f (lane_store u).
Proof.
 move=> Init. elim/last_ind: xs => [|xs x IH] phase prev sample states u Trace.
 - change (Some start = Some prev) in Trace. have Same:=Some_inj Trace. subst prev.
   move=> f. have [st [Root [_ Z]]]:=initialized f _ _ _ Init.
   rewrite /issued_ok /retained /fitted (carry u _ _ Root) Z. discriminate.
 - unfold RFJointUnitRange.execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] (0%num) xs start) => [before|] in Trace; last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] (0%num) [::] before x false) => [next|] in Trace; last discriminate.
   change (Some next = Some prev) in Trace. have Same := Some_inj Trace. subst next.
   have [v _] := successful_edge_view _ _ _ _ _ Ev.
   move=> f. rewrite /issued_ok.
   case Rst:(is_zero (Store.acc 2%num (lane_store v))).
   + rewrite (RFPortJointWBQueueStep.RFPortJointWBQueueStep.step v u f Rst)
     !(CSRPortQueueStep.CSRPortQueueStep.step v u f Rst).
     have Same:select_source f (lane_store v) (view_types v)=CSRPortQueuePush.CSRPortQueuePush.select_source f (lane_store v) (view_types v) by reflexivity.
     rewrite Same. case:(CSRPortQueuePush.CSRPortQueuePush.select_source _ _ _)=>[port|].
     * move=> _. exact (decode (PCPortRegisters.PCPortRegisters.snap v) port).
     exact (IH _ _ _ _ v Pre f).
   rewrite (cleared v u f Rst). discriminate.
Qed.
Import RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters RFPortJointWBIssueCapture.RFPortJointWBIssueCapture RFObservation.
Theorem actual choices init start past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 forall xs prev phase input states (v:edge_view choices phase prev input states),
 logged choices start xs prev past ->
 is_zero (Store.acc 8363%num (lane_store v))=false ->
 known (Store.acc 8367%num (lane_store v)) (Store.acc 8366%num (lane_store v)).
Proof.
 move=> Init. induction past as [|s rest IH].
 - move=> xs prev phase input states v Log Live.
   have [issue Pick]:=RFJointEnableOrigin.issue _ _ _ _ Init _ _ _ _ _ v Log Live. discriminate Pick.
 move=> xs prev phase input states v Log Live.
 have [p [before [i [w [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst s. have [Hold Fire]:=RFPortJointWBIssueCapture.RFPortJointWBIssueCapture.locked w v.
 change (is_zero (held Enable (lane_store v))=false) in Live.
 change (known (held Unit (lane_store v)) (held Func (lane_store v))).
 case Hit:(is_zero (Store.acc 8924%num (lane_store w))).
 - rewrite (Hold Hit Enable) in Live. rewrite (Hold Hit Unit) (Hold Hit Func).
   exact (IH _ _ _ _ _ w Tail Live).
 have Snap:=RFStorage.snapshot w.
 rewrite (Fire Hit Enable) (RFJointWBIssue.actual Snap Enable) in Live.
 rewrite (Fire Hit Unit) (Fire Hit Func).
 have Ex:=RFJointUnitRange.executed _ _ _ _ _ Tail.
 have [f Pos]:=CSRPortQueueCursor.CSRPortQueueCursor.cursor _ _ _ _ Init _ _ _ _ w Ex.
 have P:Store.acc 8497%num (lane_store w)=retained (WriteEnable,f) (lane_store w):=
   RFPortJointWBQueueRead.RFPortJointWBQueueRead.joint Snap f Pos WriteEnable.
 have Q:=queue _ _ _ _ Init _ _ _ _ w Ex f.
 have Sel:=CSRPortQueueRead.CSRPortQueueRead.joint Snap f Pos.
 have U:Store.acc 8937%num (lane_store w)=CSRPortQueuePush.CSRPortQueuePush.retained
  (CSRPortQueueRead.CSRPortQueueRead.FunctionalUnit,f) (lane_store w):=
  Sel CSRPortQueueRead.CSRPortQueueRead.FunctionalUnit.
 have O:Store.acc 8936%num (lane_store w)=CSRPortQueuePush.CSRPortQueuePush.retained
  (CSRPortQueueRead.CSRPortQueueRead.Op,f) (lane_store w):=Sel CSRPortQueueRead.CSRPortQueueRead.Op.
 change (is_zero (C.fit (Fuint 1) (Store.acc 8497%num (lane_store w)))=false) in Live.
 rewrite P /retained /fitted fit_idempotent in Live.
 change (known (C.fit (Fuint 3) (Store.acc 8937%num (lane_store w))) (C.fit (Fuint 7) (Store.acc 8936%num (lane_store w)))).
 rewrite U O /CSRPortQueuePush.CSRPortQueuePush.retained /CSRPortQueuePush.CSRPortQueuePush.fitted !fit_idempotent.
 exact (Q Live).
Qed.
End RFJointDecodeWindow.
Definition decode_pair_audit:=(
 @RFJointDecodePair.tables,@RFJointDecodePair.matched,@RFJointDecodePair.good_tables,@RFJointDecodePair.bare,@RFJointDecodePair.together,
 @RFJointDecodePair.remap,@RFJointDecodePair.decode,@RFJointDecodeWindow.reset,@RFJointDecodeWindow.initialized,@RFJointDecodeWindow.queue,@RFJointDecodeWindow.actual).
Print Assumptions decode_pair_audit.
