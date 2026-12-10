From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryValidBoolean.
Module ReferenceMemoryForwardValidCore.
Module B:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.
Definition alignment_holds (required:option VarOrder.T) (store:Store.t) : Prop :=
 match required with None=>True |Some guard=>is_zero(Store.acc guard store)=false end.
Definition store_rows : seq (VarOrder.T*option VarOrder.T) := [::(30795%num,None);(30547%num,Some 30587%num);(30298%num,Some 30338%num);(28098%num,Some 28138%num);(27562%num,None);(26844%num,None);(24549%num,None);(23905%num,None)].
Lemma store_selected guard required store :
 List.In (guard,required) store_rows ->
 is_zero(Store.acc guard store)=false -> alignment_holds required store -> B.store_selected store=true.
Proof.
 unfold store_rows. intros Member Active Aligned.
 destruct Member as [Pair|[Pair|[Pair|[Pair|[Pair|[Pair|[Pair|[Pair|False]]]]]]]]; try contradiction.
 - inversion Pair; subst guard required.
   unfold B.store_selected, B.StoreBits.bit_14685, B.StoreBits.bit_23938, B.StoreBits.bit_24581, B.StoreBits.bit_26877, B.StoreBits.bit_27594, B.StoreBits.bit_28132, B.StoreBits.bit_28131, B.StoreBits.bit_30332, B.StoreBits.bit_30331, B.StoreBits.bit_30581, B.StoreBits.bit_30580, B.StoreBits.bit_14684.
   rewrite Active. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   change (is_zero(Store.acc 30587%num store)=false) in Aligned.
   unfold B.store_selected, B.StoreBits.bit_14685, B.StoreBits.bit_23938, B.StoreBits.bit_24581, B.StoreBits.bit_26877, B.StoreBits.bit_27594, B.StoreBits.bit_28132, B.StoreBits.bit_28131, B.StoreBits.bit_30332, B.StoreBits.bit_30331, B.StoreBits.bit_30581, B.StoreBits.bit_30580, B.StoreBits.bit_14684.
   rewrite Active Aligned. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   change (is_zero(Store.acc 30338%num store)=false) in Aligned.
   unfold B.store_selected, B.StoreBits.bit_14685, B.StoreBits.bit_23938, B.StoreBits.bit_24581, B.StoreBits.bit_26877, B.StoreBits.bit_27594, B.StoreBits.bit_28132, B.StoreBits.bit_28131, B.StoreBits.bit_30332, B.StoreBits.bit_30331, B.StoreBits.bit_30581, B.StoreBits.bit_30580, B.StoreBits.bit_14684.
   rewrite Active Aligned. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   change (is_zero(Store.acc 28138%num store)=false) in Aligned.
   unfold B.store_selected, B.StoreBits.bit_14685, B.StoreBits.bit_23938, B.StoreBits.bit_24581, B.StoreBits.bit_26877, B.StoreBits.bit_27594, B.StoreBits.bit_28132, B.StoreBits.bit_28131, B.StoreBits.bit_30332, B.StoreBits.bit_30331, B.StoreBits.bit_30581, B.StoreBits.bit_30580, B.StoreBits.bit_14684.
   rewrite Active Aligned. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   unfold B.store_selected, B.StoreBits.bit_14685, B.StoreBits.bit_23938, B.StoreBits.bit_24581, B.StoreBits.bit_26877, B.StoreBits.bit_27594, B.StoreBits.bit_28132, B.StoreBits.bit_28131, B.StoreBits.bit_30332, B.StoreBits.bit_30331, B.StoreBits.bit_30581, B.StoreBits.bit_30580, B.StoreBits.bit_14684.
   rewrite Active. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   unfold B.store_selected, B.StoreBits.bit_14685, B.StoreBits.bit_23938, B.StoreBits.bit_24581, B.StoreBits.bit_26877, B.StoreBits.bit_27594, B.StoreBits.bit_28132, B.StoreBits.bit_28131, B.StoreBits.bit_30332, B.StoreBits.bit_30331, B.StoreBits.bit_30581, B.StoreBits.bit_30580, B.StoreBits.bit_14684.
   rewrite Active. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   unfold B.store_selected, B.StoreBits.bit_14685, B.StoreBits.bit_23938, B.StoreBits.bit_24581, B.StoreBits.bit_26877, B.StoreBits.bit_27594, B.StoreBits.bit_28132, B.StoreBits.bit_28131, B.StoreBits.bit_30332, B.StoreBits.bit_30331, B.StoreBits.bit_30581, B.StoreBits.bit_30580, B.StoreBits.bit_14684.
   rewrite Active. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   unfold B.store_selected, B.StoreBits.bit_14685, B.StoreBits.bit_23938, B.StoreBits.bit_24581, B.StoreBits.bit_26877, B.StoreBits.bit_27594, B.StoreBits.bit_28132, B.StoreBits.bit_28131, B.StoreBits.bit_30332, B.StoreBits.bit_30331, B.StoreBits.bit_30581, B.StoreBits.bit_30580, B.StoreBits.bit_14684.
   rewrite Active. repeat rewrite if_same. reflexivity.
Qed.
Definition load_rows : seq (VarOrder.T*option VarOrder.T) := [::(32400%num,Some 32486%num);(32041%num,Some 32143%num);(31682%num,Some 31784%num);(31377%num,None);(31021%num,Some 31123%num);(28704%num,Some 28806%num);(28347%num,Some 28449%num);(27790%num,None);(27167%num,None);(24778%num,None);(24204%num,None)].
Lemma load_selected guard required store :
 List.In (guard,required) load_rows ->
 is_zero(Store.acc guard store)=false -> alignment_holds required store -> B.load_selected store=true.
Proof.
 unfold load_rows. intros Member Active Aligned.
 destruct Member as [Pair|[Pair|[Pair|[Pair|[Pair|[Pair|[Pair|[Pair|[Pair|[Pair|[Pair|False]]]]]]]]]]]; try contradiction.
 - inversion Pair; subst guard required.
   change (is_zero(Store.acc 32486%num store)=false) in Aligned.
   unfold B.load_selected, B.LoadBits.bit_14715, B.LoadBits.bit_24298, B.LoadBits.bit_24872, B.LoadBits.bit_27261, B.LoadBits.bit_27884, B.LoadBits.bit_28443, B.LoadBits.bit_28442, B.LoadBits.bit_28800, B.LoadBits.bit_28799, B.LoadBits.bit_31117, B.LoadBits.bit_31116, B.LoadBits.bit_31469, B.LoadBits.bit_31778, B.LoadBits.bit_31777, B.LoadBits.bit_32137, B.LoadBits.bit_32136, B.LoadBits.bit_32480, B.LoadBits.bit_14714.
   rewrite Active Aligned. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   change (is_zero(Store.acc 32143%num store)=false) in Aligned.
   unfold B.load_selected, B.LoadBits.bit_14715, B.LoadBits.bit_24298, B.LoadBits.bit_24872, B.LoadBits.bit_27261, B.LoadBits.bit_27884, B.LoadBits.bit_28443, B.LoadBits.bit_28442, B.LoadBits.bit_28800, B.LoadBits.bit_28799, B.LoadBits.bit_31117, B.LoadBits.bit_31116, B.LoadBits.bit_31469, B.LoadBits.bit_31778, B.LoadBits.bit_31777, B.LoadBits.bit_32137, B.LoadBits.bit_32136, B.LoadBits.bit_32480, B.LoadBits.bit_14714.
   rewrite Active Aligned. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   change (is_zero(Store.acc 31784%num store)=false) in Aligned.
   unfold B.load_selected, B.LoadBits.bit_14715, B.LoadBits.bit_24298, B.LoadBits.bit_24872, B.LoadBits.bit_27261, B.LoadBits.bit_27884, B.LoadBits.bit_28443, B.LoadBits.bit_28442, B.LoadBits.bit_28800, B.LoadBits.bit_28799, B.LoadBits.bit_31117, B.LoadBits.bit_31116, B.LoadBits.bit_31469, B.LoadBits.bit_31778, B.LoadBits.bit_31777, B.LoadBits.bit_32137, B.LoadBits.bit_32136, B.LoadBits.bit_32480, B.LoadBits.bit_14714.
   rewrite Active Aligned. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   unfold B.load_selected, B.LoadBits.bit_14715, B.LoadBits.bit_24298, B.LoadBits.bit_24872, B.LoadBits.bit_27261, B.LoadBits.bit_27884, B.LoadBits.bit_28443, B.LoadBits.bit_28442, B.LoadBits.bit_28800, B.LoadBits.bit_28799, B.LoadBits.bit_31117, B.LoadBits.bit_31116, B.LoadBits.bit_31469, B.LoadBits.bit_31778, B.LoadBits.bit_31777, B.LoadBits.bit_32137, B.LoadBits.bit_32136, B.LoadBits.bit_32480, B.LoadBits.bit_14714.
   rewrite Active. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   change (is_zero(Store.acc 31123%num store)=false) in Aligned.
   unfold B.load_selected, B.LoadBits.bit_14715, B.LoadBits.bit_24298, B.LoadBits.bit_24872, B.LoadBits.bit_27261, B.LoadBits.bit_27884, B.LoadBits.bit_28443, B.LoadBits.bit_28442, B.LoadBits.bit_28800, B.LoadBits.bit_28799, B.LoadBits.bit_31117, B.LoadBits.bit_31116, B.LoadBits.bit_31469, B.LoadBits.bit_31778, B.LoadBits.bit_31777, B.LoadBits.bit_32137, B.LoadBits.bit_32136, B.LoadBits.bit_32480, B.LoadBits.bit_14714.
   rewrite Active Aligned. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   change (is_zero(Store.acc 28806%num store)=false) in Aligned.
   unfold B.load_selected, B.LoadBits.bit_14715, B.LoadBits.bit_24298, B.LoadBits.bit_24872, B.LoadBits.bit_27261, B.LoadBits.bit_27884, B.LoadBits.bit_28443, B.LoadBits.bit_28442, B.LoadBits.bit_28800, B.LoadBits.bit_28799, B.LoadBits.bit_31117, B.LoadBits.bit_31116, B.LoadBits.bit_31469, B.LoadBits.bit_31778, B.LoadBits.bit_31777, B.LoadBits.bit_32137, B.LoadBits.bit_32136, B.LoadBits.bit_32480, B.LoadBits.bit_14714.
   rewrite Active Aligned. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   change (is_zero(Store.acc 28449%num store)=false) in Aligned.
   unfold B.load_selected, B.LoadBits.bit_14715, B.LoadBits.bit_24298, B.LoadBits.bit_24872, B.LoadBits.bit_27261, B.LoadBits.bit_27884, B.LoadBits.bit_28443, B.LoadBits.bit_28442, B.LoadBits.bit_28800, B.LoadBits.bit_28799, B.LoadBits.bit_31117, B.LoadBits.bit_31116, B.LoadBits.bit_31469, B.LoadBits.bit_31778, B.LoadBits.bit_31777, B.LoadBits.bit_32137, B.LoadBits.bit_32136, B.LoadBits.bit_32480, B.LoadBits.bit_14714.
   rewrite Active Aligned. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   unfold B.load_selected, B.LoadBits.bit_14715, B.LoadBits.bit_24298, B.LoadBits.bit_24872, B.LoadBits.bit_27261, B.LoadBits.bit_27884, B.LoadBits.bit_28443, B.LoadBits.bit_28442, B.LoadBits.bit_28800, B.LoadBits.bit_28799, B.LoadBits.bit_31117, B.LoadBits.bit_31116, B.LoadBits.bit_31469, B.LoadBits.bit_31778, B.LoadBits.bit_31777, B.LoadBits.bit_32137, B.LoadBits.bit_32136, B.LoadBits.bit_32480, B.LoadBits.bit_14714.
   rewrite Active. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   unfold B.load_selected, B.LoadBits.bit_14715, B.LoadBits.bit_24298, B.LoadBits.bit_24872, B.LoadBits.bit_27261, B.LoadBits.bit_27884, B.LoadBits.bit_28443, B.LoadBits.bit_28442, B.LoadBits.bit_28800, B.LoadBits.bit_28799, B.LoadBits.bit_31117, B.LoadBits.bit_31116, B.LoadBits.bit_31469, B.LoadBits.bit_31778, B.LoadBits.bit_31777, B.LoadBits.bit_32137, B.LoadBits.bit_32136, B.LoadBits.bit_32480, B.LoadBits.bit_14714.
   rewrite Active. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   unfold B.load_selected, B.LoadBits.bit_14715, B.LoadBits.bit_24298, B.LoadBits.bit_24872, B.LoadBits.bit_27261, B.LoadBits.bit_27884, B.LoadBits.bit_28443, B.LoadBits.bit_28442, B.LoadBits.bit_28800, B.LoadBits.bit_28799, B.LoadBits.bit_31117, B.LoadBits.bit_31116, B.LoadBits.bit_31469, B.LoadBits.bit_31778, B.LoadBits.bit_31777, B.LoadBits.bit_32137, B.LoadBits.bit_32136, B.LoadBits.bit_32480, B.LoadBits.bit_14714.
   rewrite Active. repeat rewrite if_same. reflexivity.
 - inversion Pair; subst guard required.
   unfold B.load_selected, B.LoadBits.bit_14715, B.LoadBits.bit_24298, B.LoadBits.bit_24872, B.LoadBits.bit_27261, B.LoadBits.bit_27884, B.LoadBits.bit_28443, B.LoadBits.bit_28442, B.LoadBits.bit_28800, B.LoadBits.bit_28799, B.LoadBits.bit_31117, B.LoadBits.bit_31116, B.LoadBits.bit_31469, B.LoadBits.bit_31778, B.LoadBits.bit_31777, B.LoadBits.bit_32137, B.LoadBits.bit_32136, B.LoadBits.bit_32480, B.LoadBits.bit_14714.
   rewrite Active. repeat rewrite if_same. reflexivity.
Qed.
Definition valid_id write : VarOrder.T := if write then 8774%num else 8781%num.
Definition rows write := if write then store_rows else load_rows.
Theorem actual_valid_from_class {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) write guard required :
 List.In (guard,required) (rows write) ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 alignment_holds required(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc(valid_id write)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=> Member Checker Active Aligned. destruct write.
 - have Selected:=store_selected guard required _ Member Active Aligned.
   have Equation:=B.store_valid_characterization view.
   rewrite Checker Selected in Equation. exact (negbTE Equation).
 - have Selected:=load_selected guard required _ Member Active Aligned.
   have Equation:=B.load_valid_characterization view.
   rewrite Checker Selected in Equation. exact (negbTE Equation).
Qed.
Print Assumptions actual_valid_from_class.
End ReferenceMemoryForwardValidCore.
