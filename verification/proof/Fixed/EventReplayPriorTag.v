From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import SharedCircuitAliases ActualEdgeSnapshot RFPortStorage RFPortObservation
 CSRPortHistoryExtras CSRPortEventQueueRead RFPortCSRHistory.
Import CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples.
From NutFixed Require Import PCPortQueue CSRPortPCProtocol CSRPortPCResolved77 CSRPortIFUDirect CSRPortPCFetchTrace CSRPortPCFetchWalk
 CSRPortPCFetchFrontier CSRPortPCFetchRead CSRPortPCResident CSRPortCommitReady
 CSRPortEventQueuePaths CSRPortEventPacket CSRPortEventTrace ForwardNodes IBF91Cone.
Module EventReplayIPFBanks.
Import ActualFlatEdgeView ActualRegisterLane.
Export SharedCircuitAliases.ExportNodes.
Inductive bank := Row0 | Row1 | Row2 | Row3 | Saved | Decode.
Definition clock b:=match b with
 | Row0=>81615%num
 | Row1=>81615%num
 | Row2=>81615%num
 | Row3=>81615%num
 | Saved=>81787%num
 | Decode=>1344%num
 end.
Definition decl b:=match b with
 | Row0=>13630
 | Row1=>13669
 | Row2=>13708
 | Row3=>13747
 | Saved=>9814
 | Decode=>14884
 end.
Definition drive b:=match b with
 | Row0=>14716
 | Row1=>14755
 | Row2=>14794
 | Row3=>14833
 | Saved=>10025
 | Decode=>16040
 end.
Definition reg b:=match b with
 | Row0=>83145%num
 | Row1=>83028%num
 | Row2=>82911%num
 | Row3=>82794%num
 | Saved=>86750%num
 | Decode=>81491%num
 end.
Definition width (_:bank):=1.
Definition body b:=match b with
 | Row0=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Eref VarOrder.T (83144%num)) (@Eref VarOrder.T (83143%num)))
 | Row1=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Eref VarOrder.T (83027%num)) (@Eref VarOrder.T (83026%num)))
 | Row2=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Eref VarOrder.T (82910%num)) (@Eref VarOrder.T (82909%num)))
 | Row3=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Eref VarOrder.T (82793%num)) (@Eref VarOrder.T (82792%num)))
 | Saved=>(@Emux VarOrder.T (@Eref VarOrder.T (81786%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (86749%num)))
 | Decode=>(@Eref VarOrder.T (81490%num))
 end.
Definition banks:=[::Row0;Row1;Row2;Row3;Saved;Decode].
Lemma listed b : List.In b banks.
Proof. destruct b; cbn [banks List.In];tauto. Qed.
Definition before i := take i lo_module_0_stmts.
Definition after i := drop i.+1 lo_module_0_stmts.
Lemma declarations : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (decl b)) banks =
 map (fun b=>@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg b) (width b) (clock b))) banks.
Proof. vm_compute. reflexivity. Qed.
Lemma drivers : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (drive b)) banks =
 map (fun b=>@Sfcnct VarOrder.T (reg b) (body b)) banks.
Proof. vm_compute. reflexivity. Qed.
Definition valid ss (regs:seq VarOrder.T) pending n b :=
 (decl b < n) && ((drive b < n) && ((reg b \in regs) &&
 (all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg b)) (take (decl b) ss) &&
 (all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg b)) (drop (decl b).+1 ss) &&
 (all (register_outside (reg b)) (drop (drive b).+1 ss) &&
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (reg b)) pending))))).
Lemma checked : all (valid lo_module_0_stmts (C.reg_ids lo_module_0_stmts) nut_pending (size lo_module_0_stmts)) banks.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp.
Lemma mapped (A B:Type) (f g:A->B) xs : map f xs = map g xs ->
 forall b, List.In b xs -> f b = g b.
Proof.
 elim: xs => [|x xs IH] Eq b; first by move=> [].
 injection Eq => Tail Head. move=> [<-|M]; first exact Head. exact (IH Tail b M).
Qed.
Lemma declared b : lo_module_0_stmts = before (decl b) ++
 @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg b) (width b) (clock b))::after (decl b).
Proof.
 have /andP [B _] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ declarations b (listed b).
 rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Lemma driven b : lo_module_0_stmts = before (drive b) ++
 @Sfcnct VarOrder.T (reg b) (body b)::after (drive b).
Proof.
 have /andP [_ /andP[B _]] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ drivers b (listed b).
 rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Section Runtime.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Lemma next b :
 Store.acc (reg b) (C.next_registers (view_state v)) =
 C.fit (Fuint (width b)) (C.value (body b) (lane_store v) (view_types v)).
Proof.
 have /andP[_ /andP[_ /andP[M /andP[P /andP[Q /andP[R _]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 have [word [Ev Eq]]:=lane_driver_value v _ _ _ _ _ _ _ _ (declared b) (driven b) M P Q R.
 have Free : F.invalid_free (body b)=true by destruct b.
 rewrite (F.invalid_free_value (body b) choices phase [::] (F.ConnectionBody (reg b))
   (lane_store v) (view_types v) Free) in Ev.
 by rewrite Eq -(Some_inj Ev).
Qed.
Lemma carry b prior : C.state_at [::] previous = Some prior ->
 Store.acc (reg b) (lane_store v) = Store.acc (reg b) (C.next_registers prior).
Proof.
 move=> Root. have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 exact (lane_current_carry v _ _ _ _ _ prior Root (declared b) Q Frame).
Qed.
End Runtime.
Lemma initial choices sample states b :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\ Store.acc (reg b) (C.next_registers st)=zeros (width b).
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 have [st [Root [_ Cold]]]:=RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] 0%num
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (declared b) Q Frame Init.
 exists st. split;first exact Root. by destruct b.
Qed.
(* Aggregate audit: EventReplayIPFBanks.initial. *)
(* Aggregate audit: EventReplayIPFBanks.carry. *)
End EventReplayIPFBanks.

Module EventReplayIPFSelect.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 PCPortQueue.PCPortQueue.
Inductive field:=Tag.
Definition bits_of (_:field):=1.
Definition output (_:field):=81747%num.
Definition alias_node (_:field):=83222%num.
Definition route (_:field):=[::15868;14676].
Definition positions (_:field):=[::14214;14215;14216;14217;14635].
Definition regA (_:field):=83145%num.
Definition regB (_:field):=83028%num.
Definition regD (_:field):=82911%num.
Definition regE (_:field):=82794%num.
Definition base_node (_:field):=83507%num.
Definition second (_:field):=83506%num.
Definition third (_:field):=83505%num.
Definition fourth (_:field):=83263%num.
Lemma pointer:check_wire S.table S.base 82729%num 2.
Proof. vm_compute;reflexivity. Qed.
Definition lane z f := match f with A=>regA z|B=>regB z|D=>regD z|E=>regE z end.
Definition select_node out f l r := @Snode VarOrder.T out
 (@Emux VarOrder.T (cond f 82729%num) (ref l) (ref r)).
Definition statements z :=
 [:: @Snode VarOrder.T (base_node z) (@Evalidif VarOrder.T (cond A 82729%num) (ref (regA z)));
  select_node (second z) B (regB z) (base_node z);
  select_node (third z) D (regD z) (second z);
  select_node (fourth z) E (regE z) (third z);
  @Snode VarOrder.T (alias_node z) (ref (fourth z))].
Lemma locations z : CheckerWiring.select (positions z) = statements z.
Proof. destruct z; vm_compute; reflexivity. Qed.
Lemma bounds z : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions z).
Proof. destruct z; vm_compute; reflexivity. Qed.
Lemma path z : chain S.table S.base CheckerWiring.regs (bits_of z) (output z) (alias_node z) (route z).
Proof. destruct z; vm_compute; reflexivity. Qed.
Lemma widths z f : check_wire S.table S.base (lane z f) (bits_of z).
Proof. destruct z,f; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member z st : List.In st (statements z) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations z). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions z)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds z) M).
Qed.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma select_field z d k l r :
 List.In (select_node d k l r) (statements z) ->
 TE.vtyp l te = Fuint (bits_of z) -> TE.vtyp r te = Fuint (bits_of z) ->
 TE.vtyp d te = Fuint (bits_of z) /\
 Store.acc d s = C.fit (Fuint (bits_of z)) (if is_zero (C.value (cond k 82729%num) s te) then Store.acc r s else Store.acc l s).
Proof.
 move=> M X Y. unfold select_node,ref in M. have [T V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ _ M)) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr ref] in T,V.
 rewrite X Y in T V. split; first by rewrite T maxnn.
 rewrite V ?Nat.max_id ?maxnn ?subnn ?zext0. by case:(is_zero _).
Qed.
Lemma joint f : Store.acc 82729%num s = index f -> forall z,
 Store.acc (output z) s = C.fit (Fuint (bits_of z)) (Store.acc (lane z f) s).
Proof.
 move=> Pos z. have X:=pointer.
 have [T [word [Eval Eq]]] := S.nodes snap _ _ (member z
   (@Snode VarOrder.T (base_node z) (@Evalidif VarOrder.T (cond A 82729%num) (ref (regA z)))) ltac:(by left)).
 have TA : TE.vtyp (regA z) te = Fuint (bits_of z) := wire snap _ _ (widths z A).
 cbn [L.type_of_fexpr ref] in T,Eq. rewrite TA in T Eq.
 have [U J] := select_field z (second z) B (regB z) (base_node z) ltac:(right;by left) (wire snap _ _ (widths z B)) T.
 have [V K] := select_field z (third z) D (regD z) (second z) ltac:(do 2 right;by left) (wire snap _ _ (widths z D)) U.
 have [W M] := select_field z (fourth z) E (regE z) (third z) ltac:(do 3 right;by left) (wire snap _ _ (widths z E)) V.
 have [_ H] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member z
   (@Snode VarOrder.T (alias_node z) (ref (fourth z))) ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite value_ref in H. cbn [L.type_of_fexpr ref] in H. rewrite W in H.
 rewrite (path_value snap _ _ _ _ (path z)) H M K J !(equal_slot _ _ f (wire snap _ _ X) Pos).
 destruct f.
 - cbn [F.formal_value F.formal_value_at L.type_of_fexpr ref cond] in Eval.
   rewrite Pos (wire snap _ _ X) in Eval.
   change (Some (Store.acc (regA z) s)=Some word) in Eval.
   rewrite Eq -(Some_inj Eval). cbn [index lane]. by rewrite !fitted_twice.
 all: cbn [index lane]; by rewrite !fitted_twice.
Qed.
End Snapshot.
(* Aggregate audit: EventReplayIPFSelect.joint. *)
End EventReplayIPFSelect.


Module EventReplayIPFWires.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes EventReplayIPFBanks.
Definition clean (s:Store.t):=forall b, Store.acc (reg b) s=[::false].
Lemma t83145:check_wire S.table S.base 83145%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t83028:check_wire S.table S.base 83028%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t82911:check_wire S.table S.base 82911%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t82794:check_wire S.table S.base 82794%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t86750:check_wire S.table S.base 86750%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t81491:check_wire S.table S.base 81491%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t5842:check_wire S.table S.base 5842%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t81747:check_wire S.table S.base 81747%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t81575:check_wire S.table S.base 81575%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t82703:check_wire S.table S.base 82703%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma m96684:check_node dictionary lo_module_0_stmt_96684.
Proof. vm_compute;reflexivity. Qed.
Lemma m13867:check_node dictionary lo_module_0_stmt_13867.
Proof. vm_compute;reflexivity. Qed.
Lemma m13868:check_node dictionary lo_module_0_stmt_13868.
Proof. vm_compute;reflexivity. Qed.
Lemma m13869:check_node dictionary lo_module_0_stmt_13869.
Proof. vm_compute;reflexivity. Qed.
Lemma m13870:check_node dictionary lo_module_0_stmt_13870.
Proof. vm_compute;reflexivity. Qed.
Lemma m13871:check_node dictionary lo_module_0_stmt_13871.
Proof. vm_compute;reflexivity. Qed.
Lemma m14048:check_node dictionary lo_module_0_stmt_14048.
Proof. vm_compute;reflexivity. Qed.
Lemma m14049:check_node dictionary lo_module_0_stmt_14049.
Proof. vm_compute;reflexivity. Qed.
Lemma m14050:check_node dictionary lo_module_0_stmt_14050.
Proof. vm_compute;reflexivity. Qed.
Lemma m14051:check_node dictionary lo_module_0_stmt_14051.
Proof. vm_compute;reflexivity. Qed.
Lemma m14323:check_node dictionary lo_module_0_stmt_14323.
Proof. vm_compute;reflexivity. Qed.
Lemma m14362:check_node dictionary lo_module_0_stmt_14362.
Proof. vm_compute;reflexivity. Qed.
Lemma m14401:check_node dictionary lo_module_0_stmt_14401.
Proof. vm_compute;reflexivity. Qed.
Lemma m14440:check_node dictionary lo_module_0_stmt_14440.
Proof. vm_compute;reflexivity. Qed.
Lemma m14479:check_node dictionary lo_module_0_stmt_14479.
Proof. vm_compute;reflexivity. Qed.
Lemma m14518:check_node dictionary lo_module_0_stmt_14518.
Proof. vm_compute;reflexivity. Qed.
Lemma m14557:check_node dictionary lo_module_0_stmt_14557.
Proof. vm_compute;reflexivity. Qed.
Lemma m14596:check_node dictionary lo_module_0_stmt_14596.
Proof. vm_compute;reflexivity. Qed.
Lemma m9865:check_node dictionary lo_module_0_stmt_9865.
Proof. vm_compute;reflexivity. Qed.
Lemma m9872:check_node dictionary lo_module_0_stmt_9872.
Proof. vm_compute;reflexivity. Qed.
Lemma m9896:check_node dictionary lo_module_0_stmt_9896.
Proof. vm_compute;reflexivity. Qed.
Lemma m9903:check_node dictionary lo_module_0_stmt_9903.
Proof. vm_compute;reflexivity. Qed.
Lemma m9927:check_node dictionary lo_module_0_stmt_9927.
Proof. vm_compute;reflexivity. Qed.
Lemma m9936:check_node dictionary lo_module_0_stmt_9936.
Proof. vm_compute;reflexivity. Qed.
Lemma m9945:check_node dictionary lo_module_0_stmt_9945.
Proof. vm_compute;reflexivity. Qed.
Lemma m9967:check_node dictionary lo_module_0_stmt_9967.
Proof. vm_compute;reflexivity. Qed.
Lemma m9968:check_node dictionary lo_module_0_stmt_9968.
Proof. vm_compute;reflexivity. Qed.
Lemma m9969:check_node dictionary lo_module_0_stmt_9969.
Proof. vm_compute;reflexivity. Qed.
Lemma m9970:check_node dictionary lo_module_0_stmt_9970.
Proof. vm_compute;reflexivity. Qed.
Lemma m9971:check_node dictionary lo_module_0_stmt_9971.
Proof. vm_compute;reflexivity. Qed.
Lemma m14923:check_node dictionary lo_module_0_stmt_14923.
Proof. vm_compute;reflexivity. Qed.
Lemma p81575:chain S.table S.base CheckerWiring.regs 1 81575%num 5780%num [::15998;9572;15836;102320;96750].
Proof. vm_compute;reflexivity. Qed.
Lemma p82703:chain S.table S.base CheckerWiring.regs 1 82703%num 86765%num [::9998].
Proof. vm_compute;reflexivity. Qed.
Lemma p83840:chain S.table S.base CheckerWiring.regs 1 83840%num 81491%num [::13456;15912].
Proof. vm_compute;reflexivity. Qed.

Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary R.eval_module.
Section Step.
Context {choices phase prev i states} (v:edge_view choices phase prev i states).
Local Notation s:=(C.current_values (view_state v)).
Local Notation te:=(view_types v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Definition low_bit d:=TE.vtyp d te=Fuint 1 /\ Store.acc d s=[::false].
Lemma const_zero d :
 N.final_node_equation choices phase [::] te s d (@Econst VarOrder.T (Fuint 1) [::false]) -> low_bit d.
Proof.
 move=> Node. exact (node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl).
Qed.
Lemma alias_zero d l :
 N.final_node_equation choices phase [::] te s d (@Eref VarOrder.T l) ->
 low_bit l ->low_bit d.
Proof.
 move=> Node [T Z]. have [Y V]:=node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite value_ref in V. cbn [L.type_of_fexpr] in Y,V. rewrite T in Y. rewrite T Z in V. exact (conj Y V).
Qed.
Lemma mux_zero c d l r :
 N.final_node_equation choices phase [::] te s d
    (@Emux VarOrder.T c (@Eref VarOrder.T l) (@Eref VarOrder.T r)) ->
 F.invalid_free c=true ->low_bit l ->low_bit r ->low_bit d.
Proof.
 move=> Node Free [TL Left] [TR Right].
 have Def:F.invalid_free (@Emux VarOrder.T c (@Eref VarOrder.T l) (@Eref VarOrder.T r))=true
    by cbn [F.invalid_free];rewrite Free.
 have [T V]:=node_legacy _ _ _ _ _ _ _ Node Def.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in T,V.
 rewrite TL TR in T V. rewrite Left Right in V.
 split;first exact T. by case:(~~is_zero (C.value c s te)) in V.
Qed.
Lemma stimulus:low_bit 81575%num.
Proof.
 have Off:=CSRPortIFUDirect.CSRPortIFUDirect.quiet v.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m96684)) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V.
 unfold lane_store in Off. rewrite Off (CheckerRows.CheckerRows.wire snap _ _ t5842) in V.
 split;first exact (CheckerRows.CheckerRows.wire snap _ _ t81575).
 by rewrite (path_value snap _ _ _ _ p81575) V.
Qed.
Lemma exposed: clean s -> Store.acc 83840%num s=[::false].
Proof.
 move=> Old. have Z:Store.acc 81491%num s=[::false]:=Old Decode.
 by rewrite (path_value snap _ _ _ _ p83840) Z.
Qed.
Lemma step f :Store.acc 82729%num s=PCPortQueue.PCPortQueue.index f ->
 clean s -> clean (C.next_registers (view_state v)).
Proof.
 move=> Pos Old.
 have Z83145:low_bit 83145%num:=conj (CheckerRows.CheckerRows.wire snap _ _ t83145) (Old Row0).
 have Z83028:low_bit 83028%num:=conj (CheckerRows.CheckerRows.wire snap _ _ t83028) (Old Row1).
 have Z82911:low_bit 82911%num:=conj (CheckerRows.CheckerRows.wire snap _ _ t82911) (Old Row2).
 have Z82794:low_bit 82794%num:=conj (CheckerRows.CheckerRows.wire snap _ _ t82794) (Old Row3).
 have Z86750:low_bit 86750%num:=conj (CheckerRows.CheckerRows.wire snap _ _ t86750) (Old Saved).
 have Z81491:low_bit 81491%num:=conj (CheckerRows.CheckerRows.wire snap _ _ t81491) (Old Decode).
 have Head:Store.acc 81747%num s=C.fit (Fuint 1) (Store.acc (EventReplayIPFSelect.lane EventReplayIPFSelect.Tag f) s):=
       EventReplayIPFSelect.joint snap f Pos EventReplayIPFSelect.Tag.
 have Z81747:low_bit 81747%num.
 { split;first exact (CheckerRows.CheckerRows.wire snap _ _ t81747).
   rewrite Head. destruct f;cbn [EventReplayIPFSelect.lane EventReplayIPFSelect.regA EventReplayIPFSelect.regB EventReplayIPFSelect.regD EventReplayIPFSelect.regE];[rewrite (proj2 Z83145)|rewrite (proj2 Z83028)|
      rewrite (proj2 Z82911)|rewrite (proj2 Z82794)];reflexivity. }
 have Z81575:=stimulus.
 have Z83751:=alias_zero _ _ (S.nodes snap _ _ (find_member _ m13867)) Z81575.
 have Z83655:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m13868)) Logic.eq_refl Z83751 Z83145.
 have Z83654:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m13869)) Logic.eq_refl Z83751 Z83028.
 have Z83653:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m13870)) Logic.eq_refl Z83751 Z82911.
 have Z83652:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m13871)) Logic.eq_refl Z83751 Z82794.
 have Z83143:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m14048)) Logic.eq_refl Z83655 Z83145.
 have Z83026:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m14049)) Logic.eq_refl Z83654 Z83028.
 have Z82909:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m14050)) Logic.eq_refl Z83653 Z82911.
 have Z82792:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m14051)) Logic.eq_refl Z83652 Z82794.
 have Z83419:=const_zero _ (S.nodes snap _ _ (find_member _ m14323)).
 have Z83380:=const_zero _ (S.nodes snap _ _ (find_member _ m14362)).
 have Z83341:=const_zero _ (S.nodes snap _ _ (find_member _ m14401)).
 have Z83302:=const_zero _ (S.nodes snap _ _ (find_member _ m14440)).
 have Z83144:=alias_zero _ _ (S.nodes snap _ _ (find_member _ m14479)) Z83419.
 have Z83027:=alias_zero _ _ (S.nodes snap _ _ (find_member _ m14518)) Z83380.
 have Z82910:=alias_zero _ _ (S.nodes snap _ _ (find_member _ m14557)) Z83341.
 have Z82793:=alias_zero _ _ (S.nodes snap _ _ (find_member _ m14596)) Z83302.
 have Z86886:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m9865)) Logic.eq_refl Z81747 Z86750.
 have Z86815:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m9872)) Logic.eq_refl Z81747 Z86886.
 have Z86858:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m9896)) Logic.eq_refl Z81747 Z86750.
 have Z86832:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m9903)) Logic.eq_refl Z81747 Z86858.
 have Z86814:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m9927)) Logic.eq_refl Z86832 Z86750.
 have Z86803:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m9936)) Logic.eq_refl Z86815 Z86814.
 have Z86749:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m9945)) Logic.eq_refl Z86803 Z86750.
 have T79:TE.vtyp 86779%num te=Fuint 1:=proj1 (S.nodes snap _ _ (find_member _ m9967)).
 have T78:TE.vtyp 86778%num te=Fuint 1:=proj1 (S.nodes snap _ _ (find_member _ m9968)).
 have T77:=proj1 (S.nodes snap _ _ (find_member _ m9969)).
 cbn [L.type_of_fexpr] in T77. rewrite T79 T78 in T77.
 have [T76 V76]:=IBF91Cone.band_value _ _ _ _ 86776%num 86750%num 86777%num
     (proj1 Z86750) T77 (S.nodes snap _ _ (find_member _ m9970)).
 rewrite (proj2 Z86750) in V76.
 have [_ V65]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m9971)) Logic.eq_refl.
 rewrite value_binary in V65. cbn [L.type_of_fexpr] in V65.
 rewrite !value_ref (proj1 Z81747) T76 (proj2 Z81747) V76 in V65.
 have Z82703:low_bit 82703%num.
 { split;first exact (CheckerRows.CheckerRows.wire snap _ _ t82703).
   by rewrite (path_value snap _ _ _ _ p82703) V65. }
 have Z81490:=mux_zero _ _ _ _ (S.nodes snap _ _ (find_member _ m14923)) Logic.eq_refl Z82703 Z81491.
 move=> b. rewrite (EventReplayIPFBanks.next v b).
 destruct b;cbn [body]; unfold lane_store; rewrite ?value_mux !value_ref;
   cbn [L.type_of_fexpr].
 - by rewrite (proj1 Z83144) (proj2 Z83144) (proj1 Z83143) (proj2 Z83143) ;case:(~~is_zero _).
 - by rewrite (proj1 Z83027) (proj2 Z83027) (proj1 Z83026) (proj2 Z83026) ;case:(~~is_zero _).
 - by rewrite (proj1 Z82910) (proj2 Z82910) (proj1 Z82909) (proj2 Z82909) ;case:(~~is_zero _).
 - by rewrite (proj1 Z82793) (proj2 Z82793) (proj1 Z82792) (proj2 Z82792) ;case:(~~is_zero _).
 - by rewrite (proj1 Z86749) (proj2 Z86749) ;case:(~~is_zero _).
 - by rewrite (proj2 Z81490).
Qed.
End Step.

Section Run.
Import LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortEventQueueRead.CSRPortEventQueueRead CSRPortEventPacket.CSRPortEventPacket
 CSRPortEventTrace.CSRPortEventTrace CSRPortData.CSRPortData.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Theorem history start past :
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final past ->
 (exists st,C.state_at [::] final=Some st /\ clean (C.next_registers st)) /\
 (forall packet,List.In packet past -> Store.acc 83840%num packet=[::false]).
Proof.
 move=> Init. induction past as [|s past IH];move=> xs final rest Split Log.
 - have Same:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Log Logic.eq_refl).
   subst final. split;last (move=> packet E;exact (False_rect _ E)).
   have [st [At _]]:=EventReplayIPFBanks.initial choices _ _ Row0 Init.
   exists st. split;first exact At. move=> b.
   have [r [Root Cold]]:=EventReplayIPFBanks.initial choices _ _ b Init.
   rewrite At in Root. inversion Root;subst r. exact Cold.
 have [h [t [m [[_ [Lt [_ [Tail _]]]] _]]]]:=
   CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained choices inputs result Run start past Init
    xs final rest s Split Log.
 have [p [prev [i [v [Old [Sx [P Eval]]]]]]]:=
    CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 have [[r [Root Before]] Prior]:=IH _ _ _ Cut Old. subst s.
 have Now:clean (lane_store v).
 { move=> b.
   exact (Logic.eq_trans (EventReplayIPFBanks.carry v b _ Root) (Before b)). }
 split.
 - exists (view_state v). split;first exact (view_root v).
   rewrite (CSRPortPCFetchWalk.CSRPortPCFetchWalk.code _ Lt) in Tail.
   exact (step v _ Tail Now).
 move=> pkt [<-|InHere];first exact (exposed v Now).
 exact (Prior _ InHere).
Qed.
Theorem visible start xs i j k tail prev s0 s1 s2 past
 (v:edge_view choices (F.Cycle (size xs)) prev i s0)
 (w:edge_view choices (F.Cycle (size xs).+1) s0 j s1)
 (u:edge_view choices (F.Cycle (size xs).+2) s1 k s2) :
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs (i::j::k::tail) ->
 RFObservation.logged choices start xs prev past ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev i false=Some s0 ->
 active (lane_store u) 11610%num=true ->
 value Flag15 (origin past)=false.
Proof.
 move=> Init Cut Past EX Live.
 have [Valid _]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u Live.
 have Entry:is_zero (Store.acc 7680%num (lane_store v))=false.
 { have On:is_zero (Store.acc 8409%num (lane_store v))=false by rewrite Valid.
   unfold lane_store in On. rewrite (path_value (RFStorage.snapshot v) _ _ _ _ EventPortCommit.EventPortCommit.entry) in On.
   exact (EventPortCommit.EventPortCommit.unfit _ _ On). }
 have Log:=RFObservation.append _ _ _ _ _ _ _ _ Past EX (view_root v).
 have [issue [f [pkt [Issued [Push Pos]]]]]:=CSRPortPCResident.CSRPortPCResident.actual
   choices _ start past Init _ _ _ Log Entry.
 have Low:=proj2 (history start past Init _ _ _ Cut Past) pkt (RFCSRInstruction.issued _ _ _ _ Push).
 unfold CSRPortEventTrace.CSRPortEventTrace.origin.
 rewrite Issued (CSRPortEventTrace.CSRPortEventTrace.positioned _ _ Pos) Push.
 change (~~is_zero (C.fit (Fuint 1) (Store.acc 83840%num pkt))=false).
 by rewrite Low.
Qed.
End Run.
Print Assumptions visible.
End EventReplayIPFWires.
