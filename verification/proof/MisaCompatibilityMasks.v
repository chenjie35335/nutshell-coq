From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaActualNoChangeCompatibility CSRProofSupportMscratchCoveredRMWMath CSRDelegationReservedBitsMath ReferenceMscratchReadBindings MisaReferenceNext.
Module MisaCompatibilityMasks.
Import MisaActualNoChangeCompatibility.MisaActualNoChangeCompatibility.
Module B:=CSRProofSupportMscratchCoveredRMWMath.CSRProofSupportMscratchCoveredRMWMath.
Module N:=CSRDelegationReservedBitsMath.CSRDelegationReservedBitsMath.
Definition rmw set old source:=if set then orB old source else andB old(invB source).
Definition changed_mask set old source:=if set then andB source(invB old)else andB old source.
Lemma bit_unchanged set old source:
 ((if set then old ||source else old && ~~source)=old <->(if set then source && ~~old else old &&source)=false).
Proof. destruct set,old,source;split;move=>H;try reflexivity;discriminate H. Qed.
Lemma rmw_hold_mask set old source:
 size old=64 ->size source=64 ->(rmw set old source=old <->changed_mask set old source=zeros 64).
Proof.
 move=>WO WS.
 have WUpdate:size(rmw set old source)=64 by destruct set;rewrite /rmw ?size_orB ?size_andB ?size_invB WO WS maxnn.
 have WMask:size(changed_mask set old source)=64 by destruct set;rewrite /changed_mask size_andB ?size_invB WO WS maxnn.
 have Local:forall index,index<64 ->(nth false(rmw set old source)index=nth false old index <->nth false(changed_mask set old source)index=false).
 { move=>index Bound. have BO:index<size old by rewrite WO. have BS:index<size source by rewrite WS.
   destruct set.
   - rewrite /rmw /changed_mask N.nth_or N.nth_and(B.nth_inv_inside old index BO). exact(bit_unchanged true _ _).
   - rewrite /rmw /changed_mask !N.nth_and(B.nth_inv_inside source index BS). exact(bit_unchanged false _ _). }
 split;move=>Equal.
 - apply(@eq_from_nth _ false);first by rewrite WMask size_zeros.
   move=>index Bound. rewrite WMask in Bound. rewrite B.nth_zeros_any.
   apply(proj1(Local index Bound)). exact(f_equal(fun word=>nth false word index)Equal).
 - apply(@eq_from_nth _ false);first by rewrite WUpdate WO.
   move=>index Bound. rewrite WUpdate in Bound. apply(proj2(Local index Bound)).
   have Bit:=f_equal(fun word=>nth false word index)Equal. by rewrite B.nth_zeros_any in Bit.
Qed.
Lemma low_rmw_mask set old source:
 size old=64 ->size source=64 ->
 ((low 64(rmw set old source)==old)=true <->(changed_mask set old source==zeros 64)=true).
Proof.
 move=>WO WS.
 have Width:size(rmw set old source)=64 by destruct set;rewrite /rmw ?size_orB ?size_andB ?size_invB WO WS maxnn.
 have Low:low 64(rmw set old source)=rmw set old source by rewrite -Width low_size.
 rewrite Low. split;move/eqP=>Equal;apply/eqP.
 - exact(proj1(rmw_hold_mask set old source WO WS)Equal).
 - exact(proj2(rmw_hold_mask set old source WO WS)Equal).
Qed.
Definition mask_compatible store:=match S.choice_10205 store with
 |None=>true
 |Some S.RW=>low 64(operand S.RW store)==low 64(Store.acc 14662%num store)
 |Some S.RWI=>low 64(operand S.RWI store)==low 64(Store.acc 14662%num store)
 |Some S.RS=>andB(operand S.RS store)(invB(low 64(Store.acc 14662%num store)))==zeros 64
 |Some S.RSI=>andB(operand S.RSI store)(invB(low 64(Store.acc 14662%num store)))==zeros 64
 |Some S.RC=>andB(low 64(Store.acc 14662%num store))(operand S.RC store)==zeros 64
 |Some S.RCI=>andB(low 64(Store.acc 14662%num store))(operand S.RCI store)==zeros 64 end.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma old_width {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):size(Store.acc 14662%num(A.lane_store view))=64.
Proof.
 have Node:=V.view_nodes view 14662%num(@Eref VarOrder.T 9698%num)ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 2 right;left;reflexivity).
 have[Q E]:=P.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 have Typ:=MisaReferenceNext.MisaReferenceNext.actual_type64 view 14662%num ltac:(unfold MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 67 right;left;reflexivity).
 rewrite -Q Typ in E. by rewrite E P.fit_uint_low size_low.
Qed.
Lemma operand_width {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)op:size(operand op(A.lane_store view))=64.
Proof.
 destruct op;cbn[operand];try exact(M.width_20102 view);
 rewrite size_zext(M.width_21679 view);reflexivity.
Qed.
Theorem canonical_compatibility {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 14551%num(A.lane_store view)=from_nat 8 64 ->
 (compatible(A.lane_store view)=true <->mask_compatible(A.lane_store view)=true).
Proof.
 move=>Mode.
 have Read:read_old(A.lane_store view)=Store.acc 14662%num(A.lane_store view)by rewrite /read_old Mode;reflexivity.
 have WO:=old_width view.
 have LowOld:low 64(Store.acc 14662%num(A.lane_store view))=Store.acc 14662%num(A.lane_store view)by rewrite -WO low_size.
 unfold compatible,mask_compatible.
 case Choice:(S.choice_10205(A.lane_store view))=>[op|];last by split.
 have WS:=operand_width view op.
 destruct op.
 - by split.
 - cbn[update_operand]. rewrite Read LowOld. exact(low_rmw_mask true _ _ WO WS).
 - cbn[update_operand]. rewrite Read LowOld. exact(low_rmw_mask false _ _ WO WS).
 - by split.
 - cbn[update_operand]. rewrite Read LowOld. exact(low_rmw_mask true _ _ WO WS).
 - cbn[update_operand]. rewrite Read LowOld. exact(low_rmw_mask false _ _ WO WS).
Qed.
Theorem actual_no_change_iff_masks {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 ->Store.acc 14551%num(A.lane_store view)=from_nat 8 64 ->
 (Store.acc 9848%num(A.lane_store view)=low 64(Store.acc 14662%num(A.lane_store view)) <->mask_compatible(A.lane_store view)=true).
Proof.
 move=>Address Mode. split.
 - move=>Hold. apply(proj1(canonical_compatibility view Mode)). exact(proj1(actual_no_change_iff view Address)Hold).
 - move=>Compatible. apply(proj2(actual_no_change_iff view Address)). exact(proj2(canonical_compatibility view Mode)Compatible).
Qed.
Print Assumptions actual_no_change_iff_masks.
End MisaCompatibilityMasks.
