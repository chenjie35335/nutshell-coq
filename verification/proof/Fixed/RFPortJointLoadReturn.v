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
From NutFixed Require Import DUTAdd64Cone RFPortArithmetic RFPortLocalStep.

From NutFixed Require Import RFPortWriteback RFPortStorage CSRPortCursorBase
 RFPortProduct RFPortJoint CheckerRowsExact CSRPortLog.
From NutProof Require DUTImmediatePayloadFormats Word32SignExtensionFacts SignedWordQuotientAgreement.
From NutProof Require Import LoRFInitializationFacts.
From NutFixed Require Import RFPortCapture RFPortCommit RFPortJointUnitRegister RFPortJointUnitCapture RFPortJointLaneHistory RFPortJointUnitRange RFPortCompare RFPortLink
 RFPortLoadReference RFPortLoadReferenceShift FixedCSRReadResult FixedCSRCommon FixedCSRReadPorts
 FixedCSRPrefixWires FixedCSRPrefixTypes FixedCSRPresence FixedCSRXLen CSRPortCompressedRead CSRPortResetRun EventPortCommit
 RFPortCLUIReference RFPortDivUnsigned RFPortDivUnsignedWord RFPortMulMoreBindings RFPortShiftRef RFPortSignedReferenceSelect RFPortSignedRemainderSelect RFPortSignedWordReference RFPortWordReference.
From NutProof Require SLLWArithmeticFacts SRLWArithmeticFacts SRAWArithmeticFacts.
From NutFixed Require Import RFPortALU RFPortLogical RFPortShiftDUT RFPortWordDUT RFPortSub RFPortLoadRoute
 RFPortSignedDIV RFPortSignedREM RFPortSignedWord RFPortMul RFPortJointCSRDUT RFPortCSRVisible
 CheckerSnapshot CheckerWiring RFPortLoadEffects.
From NutFixed Require Import RFPortJointEffects RFPortJointReads RFPortJointCompressed RFPortJointWordReads
 RFPortJointRouted RFPortJointOperands RFPortRS2Bank CSRPortRS1Bank RFPortJointWindow RFPortJointActive
 RFPortJointHistory RFPortJointLastRead RFPortJointCycle RFPortJointDynamic RFPortIMC.
From NutFixed Require Import RFPortJointRetiredMDU RFPortJointBus RFPortLoadHistoryRAM RFPortLoadHistoryReport RFPortLoadHistoryOffset
 MemoryDataBypass MemoryDataQueueMemory MemoryDataQueuePorts MemoryDataQueueEdge MemoryQueueOccupancyCone MemoryQueueOccupancyStep
 MemoryQueueControlBits MemoryQueueActualTransition MemoryQueueOrigin MemoryQueueRunHistory MemoryQueuePayloadHistory MemoryQueuePayloadObservation MemoryPayloadBus.
From NutFixed Require Import PCRegisterCapture CSRPortZeroRead CSRPortRS1 RFPortJointLoadReads ForwardNodes RFPortProduct RFPortJointSourceValues RFPortJointIssuePayload RFPortLoadHistoryLatch RFPortLoadBindings RFPortLoadOffset RFPortLoadSelect.
Module RFJointLoadPrime.
Import LoExpressionFacts.
Import PCRegisterCapture.PCRegisterCapture CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFPortReference.ReferenceLayout
 RFPortJointLoadReads.RFJointLoadReads CSRPortZeroRead.CSRPortZeroRead CSRPortRS1.CSRPortRS1.
(* Same priority read as RFJointLoadReads. The four selectors are
   different nodes with the same concatenation, so only the width
   witness and destinations are instantiated separately. *)
Definition encoded:=@Eprim_binop VarOrder.T Bcat
 (@Econst VarOrder.T (Fuint 2) [::true;false]) (ref 56156%num).
Inductive port:=SD|SW|LD|LW.
Definition dest0 k:=match k with SD=>72303%num|SW=>71880%num|LD=>75648%num|LW=>74416%num end.
Definition index0 k:=match k with SD=>52612%num|SW=>56326%num|LD=>52978%num|LW=>56717%num end.
Definition relabel k r:=Row (BinNat.N.add (dest0 k) (BinNat.N.sub (dest r) 74416%num)) (input r) (label r).
Definition original:=nth (Col 0%num 0%num 0%num encoded [::]) columns 0.
Definition col k:=Col (dest0 k) (index0 k) (BinNat.N.add (dest0 k) 31%num) encoded
  (map (relabel k) (rows original)).
Definition verified c:=
 ForwardNodes.CSRRead.hit (addr c) encoded && G.check_node G.dictionary (@Snode VarOrder.T (addr c) (body c)) &&
 (out c (rows c)==output c) && all (G.check_node G.dictionary) (net c (rows c)) &&
 all (fun r=> ((input r,64) \in required) && misses r) (rows c) &&
 (pick (rows c) (zeros 5)==Some 19286%num) && all (RFPortJointLoadReads.RFJointLoadReads.route c) lanes.
Lemma table k:verified (col k).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma original_index:ForwardNodes.CSRRead.hit 56717%num encoded.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp G.dictionary columns.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma index_word {i} :ForwardNodes.CSRRead.hit i encoded ->
 TE.vtyp i te=Fuint 5 /\ Store.acc i s=Store.acc 56717%num s.
Proof.
 move=> H. have [A B]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 have [U V]:=ForwardNodes.CSRRead.read snap _ _ original_index Logic.eq_refl.
 have W:=X.widths snap 56717%num 5 Logic.eq_refl.
 split; [by rewrite A -U | by rewrite B V].
Qed.
Section Column.
Variable k:port.
Local Notation c:=(col k).
Local Notation operand:=(Store.acc (addr c) s).
Lemma ok:verified c. Proof. exact (table k). Qed.
Lemma pick_value v : pick (rows c) operand=Some v ->
 Store.acc (output c) s=C.fit (Fuint 64) (Store.acc v s).
Proof.
 have /andP[/andP[/andP[/andP[/andP[/andP[TW _] /eqP Out] Listed] Valid] _] _]:=ok.
 have Incl st:List.In st (net c (rows c))->List.In st lo_module_0_stmts.
 { move=>H. exact (G.find_member _ (N.all_list_member _ _ _ _ Listed H)). }
 have Src:=widths snap 19286%num 64 Logic.eq_refl.
 have Idx:=proj1 (index_word TW).
 have loop xs : (forall st,List.In st (net c xs) -> List.In st lo_module_0_stmts) ->
    all (fun r=> ((input r,64) \in required) && misses r) xs ->
    TE.vtyp (out c xs) te = Fuint 64 /\
    (pick xs operand=Some v -> Store.acc (out c xs) s = C.fit (Fuint 64) (Store.acc v s)).
 { elim:xs=>[|r tail IH] Members Good.
   - have [Ty [word [Eval Eq]]]:=S.nodes snap _ _ (Members (@Snode VarOrder.T (bottom c) (last_row c)) ltac:(by left)).
     cbn [L.type_of_fexpr last_row ref] in Ty,Eq. rewrite Src in Ty Eq.
     split;first exact Ty. cbn [pick out]. case Index:(operand==zeros 5); last discriminate.
     move=> Pick. have Z:=eqP Index. rewrite -(Some_inj Pick).
     cbn [F.formal_value F.formal_value_at L.type_of_fexpr last_row ref cmp] in Eval.
     rewrite Z Idx in Eval. change (Some (Store.acc 19286%num s)=Some word) in Eval.
     by rewrite Eq -(Some_inj Eval).
   - have /andP[/andP[Known _] Rest]:=Good.
     have [T Z]:=IH ltac:(move=>st M;apply Members;right;exact M) Rest.
     have W:=widths snap (input r) 64 Known.
     have [Ty E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (Members
       (@Snode VarOrder.T (dest r) (branch c r tail)) ltac:(by left))) Logic.eq_refl.
     unfold branch,cmp,ref in E. rewrite value_mux value_binary !value_ref value_literal in E.
     cbn [L.type_of_fexpr branch ref] in Ty,E. rewrite T W in Ty E.
     rewrite Idx in E. split;first exact Ty.
     cbn [pick out]. case M:(matched_label r operand).
     + unfold matched_label in M. rewrite M Nat.max_id subnn zext0 in E.
       move=> H. rewrite -(Some_inj H). exact E.
     + unfold matched_label in M. rewrite M Nat.max_id subnn zext0 in E.
       move=> H. rewrite (Z H) in E.
       change (Store.acc (dest r) s = C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc v s))) in E.
       by rewrite fitted_twice in E. }
 rewrite -Out. exact (proj2 (loop (rows c) Incl Valid)).
Qed.
Theorem read_lane values : B.bank values s -> Store.acc 11599%num s=zeros 64 ->
 Store.acc (output c) s=B.select values operand.
Proof.
 move=> Prior Zero.
 have /andP[/andP[/andP[/andP[/andP[/andP[TW Node] _] _] _] /eqP Z] Routes]:=ok.
 have Idx:=proj1 (index_word TW).
 have [Ty [w [_ Eq]]]:=S.nodes snap _ _ (G.find_member _ Node).
 have W:size operand= 5 by rewrite Eq -Ty Idx fit_uint_low size_low.
 have Enc:=from_nat_to_nat operand. rewrite W in Enc.
 have Bound:=to_nat_bounded operand. rewrite W in Bound.
 rewrite /B.select. case E:(to_nat operand==0).
 - rewrite (eqP E) in Enc. have H:operand=zeros 5:=Logic.eq_sym Enc.
   have Y:=pick_value 19286%num ltac:(by rewrite H).
   rewrite Y (path_value snap _ _ _ _ CSRPortZeroRead.CSRPortZeroRead.route) Zero. reflexivity.
 - have Pos:0<to_nat operand by rewrite lt0n E.
   have [e [Member Id]]:=B.entry_at _ Pos Bound.
   have Addr:operand=from_nat 5 (index e) by rewrite Id.
   have /eqP Route:=N.all_list_member _ _ _ _ Routes Member.
   have /andP[_ Link]:=N.all_list_member _ _ _ _ checked Member.
   have Y:=pick_value (hold e) ltac:(by rewrite Addr).
   by rewrite Y (path_value snap _ _ _ _ Link) fitted_twice dut_fit_uint_low (Prior e Member) Id.
Qed.
End Column.
Lemma prior values:B.bank values s -> Store.acc 11599%num s=zeros 64 ->
 forall k,Store.acc (dest0 k) s=B.select values (Store.acc 56717%num s).
Proof.
 move=> Prior Zero k.
 have /andP[/andP[/andP[/andP[/andP[/andP[TW _] _] _] _] _] _]:=table k.
 have Word:=read_lane k values Prior Zero.
 rewrite (proj2 (index_word TW)) in Word. exact Word.
Qed.
End Actual.
(* Aggregate audit: RFJointLoadPrime.prior. *)
End RFJointLoadPrime.
Module RFJointLoadReturn.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRRead RFLoadReport.
Lemma data_path:chain S.table S.base regs 64 1064%num 3440%num [::102451;99282;102836;95016;102771;99561].
Proof. vm_compute. reflexivity. Qed.
Definition input_id op:=let src:=RFLoadOffset.A.operand (RFLoadOffset.row op) in
 if src==19282%num then 11596%num else
 if src==74838%num then 75648%num else
 if src==74415%num then 74416%num else 30773%num.
Lemma operand_route op:CSRRead.hit (RFLoadOffset.A.operand (RFLoadOffset.row op)) (CSRRead.ref (input_id op)).
Proof. destruct op;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation returned:=MemoryPayloadBus.MemoryPayloadBus.returned.
Local Notation count_full:=MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full.
Local Notation event:=MemoryQueueActualTransition.MemoryQueueActualTransition.event.
Local Notation packet:=MemoryDataQueueMemory.MemoryDataQueueMemory.LoadWidth.
Definition report_word x past:=if is_zero (Store.acc 1808%num x) || is_zero (Store.acc 13%num x)
 then zeros 64 else C.fit (Fuint 64) (returned past).
Fixpoint pending past:=match past with
 | [::]=>zeros 64
 | x::older=>if is_zero (Store.acc 11052%num x) then pending older else C.fit (Fuint 64) (report_word x older)
 end.
Definition load_word x past:=if is_zero (Store.acc 11046%num x) then C.fit (Fuint 64) (pending past)
 else C.fit (Fuint 64) (report_word x past).
Section Run.
Variables (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Lemma bus_word xs final x past:logged choices start xs final (x::past) ->
 Store.acc 1064%num x=returned past.
Proof.
 move=> Log.
 have /andP[Path _]:=MemoryPayloadBus.MemoryPayloadBus.bus.
 have Source:=MemoryPayloadBus.MemoryPayloadBus.consumed choices init start Init _ _ _ _ Log.
 have [p [state [i [v [_ [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 rewrite Eq in Source |- *. have Snap:=RFStorage.snapshot v.
 rewrite (path_value Snap _ _ _ _ Path) !T.fit_uint_low ?ForwardAliases.trim in Source.
 by rewrite (path_value Snap _ _ _ _ data_path) !T.fit_uint_low ?ForwardAliases.trim.
Qed.
Lemma reported_word xs final x past:logged choices start xs final (x::past) ->
 Store.acc 9048%num x=report_word x past.
Proof.
 move=> Log. have Source:=bus_word _ _ _ _ Log.
 have [p [state [i [v [_ [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 rewrite Eq in Source |- *. have snap:=RFStorage.snapshot v.
 have [A a]:=mux snap _ _ (Wire 1064%num) None h1815 (wire snap _ _ wide1064) Logic.I.
 have [B b]:=mux snap _ _ (Wire 1815%num) None h1793 A Logic.I.
 have [D d]:=ForwardAliases.alias snap _ _ h1792 B.
 have [_ f]:=ForwardAliases.alias snap _ _ h983 D.
 rewrite (path_value snap _ _ _ _ to9048) f d b. cbn [field_val]. rewrite a. cbn [field_val].
 rewrite /enabled /report_word Source !T.fit_uint_low.
 by case:(is_zero (Store.acc 1808%num _));case:(is_zero (Store.acc 13%num _));rewrite ?ForwardAliases.trim.
Qed.
Lemma stored xs final past:logged choices start xs final past ->
 forall state,C.state_at [::] final=Some state ->
 Store.acc (count_full true) (C.next_registers state)=[::true] ->
 RFLoadRAM.cell (C.next_memories state)=pending past.
Proof.
 move=> Log. induction Log as [|p prev tail i final st Before IH Eval Root].
 - move=> state At Full.
   have [old [E [_ Zero]]]:=MemoryQueueRunHistory.MemoryQueueRunHistory.initialized true choices _ _ Init.
   rewrite At in E. have Same:=Some_inj E. subst old. rewrite Zero in Full. discriminate.
 move=> state At Full. have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root,At. have Same:=Some_inj Root. subst st. have Same:=Some_inj At. subst state.
 have Trace:=RFJointBus.execution _ _ _ _ _ Before.
 have [old [filled [OldRoot [Saved _]]]]:=MemoryQueueRunHistory.MemoryQueueRunHistory.history choices true init start p Init prev Trace.
 have Current:Store.acc (count_full true) (lane_store v)=[::filled]
   by rewrite (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry v true old OldRoot) Saved.
 have Next:=MemoryQueueActualTransition.MemoryQueueActualTransition.next_exact v true filled Current.
 rewrite Next in Full.
 have Live:MemoryQueueOrigin.MemoryQueueOrigin.next filled (event v true)=true:=congr1 (head false) Full.
 case E:(event v true)=>[reset push pop] in Live.
 cbn [MemoryQueueOrigin.MemoryQueueOrigin.next] in Live. destruct reset;first discriminate.
 change (RFLoadRAM.cell (C.next_memories (view_state v))=pending (lane_store v::tail)).
 have Fire:Store.acc 11052%num (lane_store v)=[::push]:=
   MemoryQueuePayloadHistory.MemoryQueuePayloadHistory.actual_fire v packet push (f_equal MemoryQueueOrigin.MemoryQueueOrigin.push E).
 rewrite (RFLoadRAM.update v Eval push Fire). cbn [pending]. rewrite Fire.
 destruct push.
 - have Edge:logged choices start (rcons p i) final (lane_store v::tail)
   by econstructor;[exact Before|exact Eval|exact (view_root v)].
   by rewrite (reported_word _ _ _ _ Edge).
 destruct pop;first discriminate.
 change (filled=true) in Live.
 rewrite /MemoryDataQueuePorts.MemoryDataQueuePorts.previous_ram OldRoot.
 exact (IH old OldRoot ltac:(by rewrite Saved Live)).
Qed.
Theorem consumed xs final x past:logged choices start xs final (x::past) ->
 Store.acc 53066%num x=load_word x past.
Proof.
 move=> Log. have Report:=reported_word _ _ _ _ Log.
 have [p [prev [i [v [Earlier [Eq [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 rewrite Eq in Report |- *. rewrite (RFLoadReport.reference (RFStorage.snapshot v)) /load_word Report.
 case Active:(is_zero (Store.acc 11046%num (lane_store v)));last reflexivity.
 have NotEmpty:=MemoryQueuePayloadObservation.MemoryQueuePayloadObservation.full_when_nonempty v packet Active.
 have Trace:=RFJointBus.execution _ _ _ _ _ Earlier.
 have [old [filled [Root [Saved _]]]]:=MemoryQueueRunHistory.MemoryQueueRunHistory.history choices true init start p Init prev Trace.
 have Current:Store.acc (count_full true) (lane_store v)=[::filled]
    by rewrite (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry v true old Root) Saved.
 have Filled:filled=true.
 { destruct filled;first reflexivity. exact (False_rect _ (NotEmpty Current)). }
 rewrite Filled in Saved.
 have Load:=stored _ _ _ Earlier old Root Saved.
 rewrite (RFLoadRAM.old_value v Eval) /MemoryDataQueuePorts.MemoryDataQueuePorts.previous_ram Root.
 exact (f_equal (C.fit (Fuint 64)) Load).
Qed.
Import ReferenceLoads.
Local Notation old:=RFJointSourceValues.previous_value.
Local Notation bank:=CSRPortRS1Bank.CSRPortRS1Bank.bank.
Local Notation choose:=CSRPortRS1Bank.CSRPortRS1Bank.select.
Definition read_base op x past:=C.fit (Fuint 64)
 (if input_id op==11596%num then old past 2 else
 if input_id op==30773%num then choose (old past) (Store.acc 26367%num x)
 else choose (old past) (Store.acc 56717%num x)).
Definition requested op x past:=RFLoadOffset.A.effective (read_base op x past) (Store.acc 52564%num x).
Lemma read_bank xs final x past:logged choices start xs final (x::past) ->
 bank (old past) x /\ Store.acc 11599%num x=zeros 64.
Proof.
 move=> Log.
 have Exec:=RFJointOperands.execution _ _ _ _ _ Log.
 have [st [Root [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
 have [p [state [j [v [Tail [Eq [st1 [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
 have X0:=proj2 (RFJointReads.zero _ _ _ _ _ _ Init Hist) (RFJointOperands.samples _ _ _ _ _ _ Log).
 split;last by rewrite -U.
 rewrite Eq. move=> e Member.
 have [prior [At [Before _]]]:=RFJointReadOrigin.state e _ _ _ Member Init _ _ _ Tail.
 rewrite (RFStorage.carry v e _ Member At) Before /RFJointSourceValues.previous_value (RFJointSourceValues.reg_index e Member).
 exact (RFJointEffects.previous _ _ _ _ _ _ Tail).
Qed.
Lemma original choices0 phase states st te (snap:S.snapshot choices0 phase states st te) op:
 RFLoadOffset.base op (C.current_values st)=C.fit (Fuint 64) (Store.acc (input_id op) (C.current_values st)).
Proof.
 have [_ [_ Op]]:=RFLoadOffset.includes _ _ (RFLoadOffset.row_ok op).
 have Ty:=RFLoadOffset.A.Types.typed snap (RFLoadOffset.A.operand (RFLoadOffset.row op))
   ltac:(rewrite RFLoadOffset.A.layout;apply List.in_or_app;right;apply List.in_or_app;by right).
 have [X [y [Ey V]]]:=S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ (operand_route op)).
 change (Some (Store.acc (input_id op) (C.current_values st))=Some y) in Ey.
 have Y:=Some_inj Ey. subst y. unfold RFLoadOffset.base. by rewrite V -X Ty.
Qed.
Lemma address_source xs final x past op:logged choices start xs final (x::past) ->
 Store.acc (ReferenceLoads.address op) x=requested op x past.
Proof.
 move=> Log. have [Bank Zero]:=read_bank _ _ _ _ Log.
 have [p [prev [i [v [_ [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 rewrite Eq in Bank,Zero |- *. have Snap:=RFStorage.snapshot v.
 have First:=CSRPortRS1Bank.CSRPortRS1Bank.indexed Snap _ Bank Zero (RFJointReads.widths Snap false).
 have Stack:Store.acc 11596%num (lane_store v)=old past 2.
 { rewrite (path_value Snap _ _ _ _ RFJointRouted.sp) fit_uint_low.
   exact (Bank lane_2 member_2). }
 have Prime:=RFJointLoadPrime.prior Snap _ Bank Zero.
 rewrite (RFLoadOffset.actual Snap op) /RFLoadOffset.requested (original _ _ _ _ _ Snap op).
 unfold requested,read_base,RFLoadOffset.offset. f_equal. f_equal.
 destruct op;first [exact First|exact Stack|exact (Prime RFJointLoadPrime.LD)|exact (Prime RFJointLoadPrime.LW)].
Qed.
Definition read_rows:=[::LB;LH;LW;LBU;LHU;LWU;LD;CLW;CLWSP;CLD;CLDSP].
Fixpoint supplied rows x past id:=match rows with
 | [::]=>if id==53066%num then load_word x past else RFJointSourceValues.fetch past x id
 | op::rest=>if id==ReferenceLoads.address op then requested op x past else supplied rest x past id
 end.
Lemma values xs final x past:logged choices start xs final (x::past) ->
 forall rows id,supplied rows x past id=Store.acc id x.
Proof.
 move=> Log. have Word:=consumed _ _ _ _ Log.
 have [p [prev [i [v [Earlier [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 elim=> [|op rows IH] id.
 - cbn [supplied]. case:eqP=>[->|_];first exact (Logic.eq_sym Word).
   exact (RFJointSourceValues.loaded _ _ _ _ _ _ _ Init Log id).
 cbn [supplied]. case:eqP=>[->|_];last exact (IH id).
 exact (Logic.eq_sym (address_source _ _ _ _ op Log)).
Qed.
Definition rhs e u w tail:=if selected e u is Some k then
 RFJointSourceValues.replay (supplied read_rows u (w::tail)) u k else RFJointSourceValues.r_hold e w tail.
Lemma reference_value xs final e u w tail:logged choices start xs final (u::w::tail) ->
 RFJointSourceValues.r_winner e u w tail=rhs e u w tail.
Proof.
 move=> Log. rewrite /RFJointSourceValues.r_winner /rhs.
 case:(selected e u)=>[k|];last reflexivity.
 rewrite (RFJointSourceValues.decoded _ _ _ _ _ _ _ Init Log).
 exact (Logic.eq_sym (RFJointSourceValues.replayed _ _ _ (values _ _ _ _ Log read_rows))).
Qed.
Import DUTLoadFormatGuards DUTLoadByteOffsetGuards.
Definition displacement a:=
 if low 3 a==from_nat 3 0 then Byte0 else if low 3 a==from_nat 3 1 then Byte1 else
 if low 3 a==from_nat 3 2 then Byte2 else if low 3 a==from_nat 3 3 then Byte3 else
 if low 3 a==from_nat 3 4 then Byte4 else if low 3 a==from_nat 3 5 then Byte5 else
 if low 3 a==from_nat 3 6 then Byte6 else Byte7.
Lemma displaced a k:low 3 a=from_nat 3 (DUTLoadByteOffsetGuards.code k) ->displacement a=k.
Proof. move=> Eq. rewrite /displacement Eq. by destruct k. Qed.
Definition formats:=[::SignedByte;SignedHalf;SignedWord;UnsignedByte;UnsignedHalf;UnsignedWord].
Fixpoint formatted rows x a data:=match rows with
 | [::]=>Store.acc 80518%num x
 | k::rest=>if Store.acc 80169%num x==from_nat 7 (DUTLoadFormatGuards.code k)
   then DUTLoadNarrowFormatSelect.calculate k (shifted (displacement a) data)
   else formatted rest x a data
 end.
Lemma narrow choices0 phase previous sample states (v:edge_view choices0 phase previous sample states) rows:
 Store.acc 80518%num (lane_store v)=formatted rows (lane_store v) (Store.acc 80459%num (lane_store v)) (Store.acc 80448%num (lane_store v)).
Proof.
 elim:rows=>[|k rest IH];first reflexivity. cbn [formatted].
 case:eqP=>[Control|_];last exact IH.
 have [off [Eq Out]]:=DUTLoadByteOffsetSelect.actual_narrow_shape v k Control.
 by rewrite (displaced _ _ Eq).
Qed.
Definition partial x past:=match past with
 | [::]=>formatted formats x (Store.acc 80459%num x) (Store.acc 80448%num x)
 | y::older=>formatted formats x (C.fit (Fuint 64) (Store.acc 80172%num y)) (C.fit (Fuint 64) (returned older))
 end.
Lemma narrow_word xs final x past:logged choices start xs final (x::past) ->
 Store.acc 80518%num x=partial x past.
Proof.
 move=> Log. have [p [prev [i [v [Earlier [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 rewrite Eq (narrow _ _ _ _ _ v formats).
 destruct past as [|y older];first reflexivity.
 have Source:=bus_word _ _ _ _ Earlier.
 have [q [s0 [j [w [_ [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
 have [Data Address]:=DUTLoadLatchValues.actual_raw_capture _ _ _ _ _ _ _ _ w v.
 rewrite -Y Source in Data. rewrite -Y in Address. by rewrite Data Address.
Qed.
Definition response x past:=
 if is_zero (Store.acc 80211%num x) then
   if is_zero (Store.acc 80213%num x) then
     if is_zero (Store.acc 80519%num x) then C.fit (Fuint 64) (returned past)
     else C.fit (Fuint 64) (partial x past)
   else C.fit (Fuint 64) (Store.acc 80150%num x)
 else C.fit (Fuint 64) (zext 63 (Store.acc 80210%num x)).
Lemma selected_response xs final x past:logged choices start xs final (x::past) ->
 DUTLoadResultRoute.selected_data x=response x past.
Proof.
 move=> Log. by rewrite /DUTLoadResultRoute.selected_data /response (bus_word _ _ _ _ Log) (narrow_word _ _ _ _ Log).
Qed.
Definition output d older:=match RFJointUnitRange.lane_of (C.fit (Fuint 3) (Store.acc 8367%num d)) with
 | RFWriteback.LsuLane=>Some (C.fit (Fuint 64) (response d older))
 | _=>RFJointRetiredMDU.selected_value d older
 end.
Definition lhs e w tail:=if wrote (index e) w then
   if tail is d::older then output d older else None
 else Some (RFJointSourceValues.d_hold e w tail).
Lemma physical_value xs final e u w tail:logged choices start xs final (u::w::tail) ->
 RFJointRetiredMDU.picked e w tail=lhs e w tail.
Proof.
 move=> Log. rewrite /RFJointRetiredMDU.picked /lhs.
 case:(wrote _ _);last reflexivity. destruct tail as [|x past];first reflexivity.
 have [p [prev [i [v [Earlier _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [w0 [Old _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
 rewrite /output /RFJointRetiredMDU.selected_value /RFJointIssuePayload.execute.
 case:(RFJointUnitRange.lane_of _);try reflexivity.
 exact (f_equal (@Some bits) (f_equal (C.fit (Fuint 64)) (selected_response _ _ _ _ Old))).
Qed.
Definition required e u w tail (earlier:Prop):Prop:=
 if (selected e u==None) && ~~wrote (index e) w then
   if is_zero (Store.acc 8544%num w) then earlier else True
 else (~RFJointSourceValues.recognized e u w tail ->lhs e w tail=Some (rhs e u w tail)).
Fixpoint remaining e (stores:seq Store.t):Prop:=
 if stores is u::past then
  if past is w::tail then required e u w tail (remaining e past) else True
 else True.
Lemma replay e stores:forall xs final,logged choices start xs final stores ->
 (RFJointRetiredMDU.remaining e stores <->remaining e stores).
Proof.
 elim:stores=>[|u older IH] xs final Log;first reflexivity.
 destruct older as [|w tail];first reflexivity.
 have [p [prev [j [v [Tail _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 change (RFJointRetiredMDU.required e u w tail (RFJointRetiredMDU.remaining e (w::tail)) <->
   required e u w tail (remaining e (w::tail))).
 unfold required,RFJointRetiredMDU.required.
 case:((selected e u==None) && ~~wrote (index e) w).
 - case:(is_zero _);last reflexivity. exact (IH _ _ Tail).
 have Replace:forall (a b:option bits) (c d:bits) (P:Prop), a=b -> c=d ->
    ((P->a=Some c)<->(P->b=Some d)).
 { move=> aa bb cc dd PP -> ->. reflexivity. }
 exact (Replace _ _ _ _ _ (physical_value _ _ e _ _ _ Log) (reference_value _ _ e _ _ _ Log)).
Qed.
End Run.
Local Notation phase:=LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition scope e choices inputs result:=forall state stores,
 C.state_at [::] (C.final_state result)=Some state ->
 actual_log choices inputs result stores ->
 CheckerRows.CheckerRows.enabled (CheckerWiring.target (path e)) choices (phase inputs) state ->remaining e stores.
Theorem exact e choices inputs result:List.In e lanes ->generated_lo_run choices inputs=Some result ->
 (property (CheckerWiring.target (path e)) choices (phase inputs) (C.final_state result) <->scope e choices inputs result).
Proof.
 move=> Member Run. refine (iff_trans (RFJointRetiredMDU.exact _ _ _ _ Member Run) _).
 split=> H st stores Root [start0 [Initial Log]] On.
 - exact (proj1 (replay _ _ _ Initial e _ _ _ Log)
    (H _ _ Root (ex_intro _ start0 (conj Initial Log)) On)).
 exact (proj2 (replay _ _ _ Initial e _ _ _ Log)
    (H _ _ Root (ex_intro _ start0 (conj Initial Log)) On)).
Qed.
End RFJointLoadReturn.
Definition load_return_audit:=(
 @RFJointLoadPrime.prior,
 @RFJointLoadReturn.bus_word,
 @RFJointLoadReturn.reported_word,
 @RFJointLoadReturn.stored,
 @RFJointLoadReturn.consumed,
 @RFJointLoadReturn.read_bank,
 @RFJointLoadReturn.original,
 @RFJointLoadReturn.address_source,
 @RFJointLoadReturn.values,
 @RFJointLoadReturn.reference_value,
 @RFJointLoadReturn.displaced,
 @RFJointLoadReturn.narrow,
 @RFJointLoadReturn.narrow_word,
 @RFJointLoadReturn.selected_response,
 @RFJointLoadReturn.physical_value,
 @RFJointLoadReturn.replay,
 @RFJointLoadReturn.exact).
Print Assumptions load_return_audit.
