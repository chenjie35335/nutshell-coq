From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMscratchBranches ReferenceMscratchWritableValues ReferenceMscratchCSRRSIValue ReferenceMscratchCSRRWIValue ReferenceMscratchCSRRCValue ReferenceMscratchCSRRSValue ReferenceMscratchCSRRWValue ActualRegisterLane.
Module ReferenceMscratchWriteEffects.
Import NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.
Definition leaves : seq VarOrder.T := [:: (14660%num); (15800%num); (16729%num); (17629%num); (18588%num); (19514%num); (20416%num)].
Lemma choice_member store : List.In (reference_choice store) leaves.
Proof.
have H14660 : List.In (choice_14660 store) leaves.
{ unfold choice_14660, leaves. left. reflexivity. }
have H15800 : List.In (choice_15800 store) leaves.
{ unfold choice_15800, leaves. do 1! right. left. reflexivity. }
have H16729 : List.In (choice_16729 store) leaves.
{ unfold choice_16729, leaves. do 2! right. left. reflexivity. }
have H17629 : List.In (choice_17629 store) leaves.
{ unfold choice_17629, leaves. do 3! right. left. reflexivity. }
have H18588 : List.In (choice_18588 store) leaves.
{ unfold choice_18588, leaves. do 4! right. left. reflexivity. }
have H19514 : List.In (choice_19514 store) leaves.
{ unfold choice_19514, leaves. do 5! right. left. reflexivity. }
have H20416 : List.In (choice_20416 store) leaves.
{ unfold choice_20416, leaves. do 6! right. left. reflexivity. }
have H20093 : List.In (choice_20093 store) leaves.
{ unfold choice_20093. case: (is_zero (Store.acc (20417%num) store)); assumption. }
have H20035 : List.In (choice_20035 store) leaves.
{ unfold choice_20035. case: (is_zero (Store.acc (20071%num) store)); assumption. }
have H19940 : List.In (choice_19940 store) leaves.
{ unfold choice_19940. case: (is_zero (Store.acc (20013%num) store)); assumption. }
have H19035 : List.In (choice_19035 store) leaves.
{ unfold choice_19035. case: (is_zero (Store.acc (19917%num) store)); assumption. }
have H19216 : List.In (choice_19216 store) leaves.
{ unfold choice_19216. case: (is_zero (Store.acc (19515%num) store)); assumption. }
have H19190 : List.In (choice_19190 store) leaves.
{ unfold choice_19190. case: (is_zero (Store.acc (19194%num) store)); assumption. }
have H19132 : List.In (choice_19132 store) leaves.
{ unfold choice_19132. case: (is_zero (Store.acc (19168%num) store)); assumption. }
have H19036 : List.In (choice_19036 store) leaves.
{ unfold choice_19036. case: (is_zero (Store.acc (19110%num) store)); assumption. }
have H18109 : List.In (choice_18109 store) leaves.
{ unfold choice_18109. case: (is_zero (Store.acc (18992%num) store)); assumption. }
have H18290 : List.In (choice_18290 store) leaves.
{ unfold choice_18290. case: (is_zero (Store.acc (18589%num) store)); assumption. }
have H18264 : List.In (choice_18264 store) leaves.
{ unfold choice_18264. case: (is_zero (Store.acc (18268%num) store)); assumption. }
have H18206 : List.In (choice_18206 store) leaves.
{ unfold choice_18206. case: (is_zero (Store.acc (18242%num) store)); assumption. }
have H18110 : List.In (choice_18110 store) leaves.
{ unfold choice_18110. case: (is_zero (Store.acc (18184%num) store)); assumption. }
have H17176 : List.In (choice_17176 store) leaves.
{ unfold choice_17176. case: (is_zero (Store.acc (18066%num) store)); assumption. }
have H17331 : List.In (choice_17331 store) leaves.
{ unfold choice_17331. case: (is_zero (Store.acc (17630%num) store)); assumption. }
have H17273 : List.In (choice_17273 store) leaves.
{ unfold choice_17273. case: (is_zero (Store.acc (17309%num) store)); assumption. }
have H17177 : List.In (choice_17177 store) leaves.
{ unfold choice_17177. case: (is_zero (Store.acc (17251%num) store)); assumption. }
have H16250 : List.In (choice_16250 store) leaves.
{ unfold choice_16250. case: (is_zero (Store.acc (17133%num) store)); assumption. }
have H16431 : List.In (choice_16431 store) leaves.
{ unfold choice_16431. case: (is_zero (Store.acc (16730%num) store)); assumption. }
have H16405 : List.In (choice_16405 store) leaves.
{ unfold choice_16405. case: (is_zero (Store.acc (16409%num) store)); assumption. }
have H16347 : List.In (choice_16347 store) leaves.
{ unfold choice_16347. case: (is_zero (Store.acc (16383%num) store)); assumption. }
have H16251 : List.In (choice_16251 store) leaves.
{ unfold choice_16251. case: (is_zero (Store.acc (16325%num) store)); assumption. }
have H15319 : List.In (choice_15319 store) leaves.
{ unfold choice_15319. case: (is_zero (Store.acc (16207%num) store)); assumption. }
have H15501 : List.In (choice_15501 store) leaves.
{ unfold choice_15501. case: (is_zero (Store.acc (15801%num) store)); assumption. }
have H15475 : List.In (choice_15475 store) leaves.
{ unfold choice_15475. case: (is_zero (Store.acc (15479%num) store)); assumption. }
have H15417 : List.In (choice_15417 store) leaves.
{ unfold choice_15417. case: (is_zero (Store.acc (15453%num) store)); assumption. }
have H15320 : List.In (choice_15320 store) leaves.
{ unfold choice_15320. case: (is_zero (Store.acc (15395%num) store)); assumption. }
have H14661 : List.In (choice_14661 store) leaves.
{ unfold choice_14661. case: (is_zero (Store.acc (15276%num) store)); assumption. }
have H14573 : List.In (choice_14573 store) leaves.
{ unfold choice_14573. case: (is_zero (Store.acc (9772%num) store)); assumption. }
have H10198 : List.In (choice_10198 store) leaves.
{ unfold choice_10198. assumption. }
unfold reference_choice. exact H10198.
Qed.
Definition effect_value (store:Store.t) : bits :=
 if reference_choice store == (15800%num) then Store.acc (15509%num) store else
 if reference_choice store == (16729%num) then Store.acc (16439%num) store else
 if reference_choice store == (17629%num) then Store.acc (17339%num) store else
 if reference_choice store == (18588%num) then Store.acc (18298%num) store else
 if reference_choice store == (19514%num) then Store.acc (19224%num) store else
 if reference_choice store == (20416%num) then Store.acc (20421%num) store else
 Store.acc (14660%num) store.
Theorem actual_effect_value {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9834%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = effect_value (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 rewrite actual_next. have Member := choice_member (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 unfold leaves in Member. unfold effect_value.
destruct Member as [Equal|Member].
{ rewrite -Equal. change (Store.acc (14660%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (14660%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). reflexivity. }
destruct Member as [Equal|Member].
{ rewrite -Equal. change (Store.acc (15800%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (15509%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). exact (NutProof.ReferenceMscratchWritableValues.ReferenceMscratchWritableValues.csrrci_full_mask view). }
destruct Member as [Equal|Member].
{ rewrite -Equal. change (Store.acc (16729%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (16439%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). exact (NutProof.ReferenceMscratchCSRRSIValue.ReferenceMscratchCSRRSIValue.csrrsi_full_mask view). }
destruct Member as [Equal|Member].
{ rewrite -Equal. change (Store.acc (17629%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (17339%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). exact (NutProof.ReferenceMscratchCSRRWIValue.ReferenceMscratchCSRRWIValue.csrrwi_full_mask view). }
destruct Member as [Equal|Member].
{ rewrite -Equal. change (Store.acc (18588%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (18298%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). exact (NutProof.ReferenceMscratchCSRRCValue.ReferenceMscratchCSRRCValue.csrrc_full_mask view). }
destruct Member as [Equal|Member].
{ rewrite -Equal. change (Store.acc (19514%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (19224%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). exact (NutProof.ReferenceMscratchCSRRSValue.ReferenceMscratchCSRRSValue.csrrs_full_mask view). }
destruct Member as [Equal|Member].
{ rewrite -Equal. change (Store.acc (20416%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (20421%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). exact (NutProof.ReferenceMscratchCSRRWValue.ReferenceMscratchCSRRWValue.csrrw_full_mask view). }
destruct Member.
Qed.
Print Assumptions actual_effect_value.
End ReferenceMscratchWriteEffects.
