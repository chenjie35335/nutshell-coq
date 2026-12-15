From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require ReferenceStoreValidView ReferenceLoadValidView.
Module ReferenceMemoryValidActiveRows.


Definition write_guards:seq VarOrder.T:=[::30795%num;30547%num;30298%num;28098%num;27562%num;26844%num;24549%num;23905%num].
Theorem write_selected {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 8774%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists id,List.In id write_guards /\is_zero(Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Valid.
 have[_[Width Norm]]:=ReferenceStoreValidView.ReferenceStoreValidView.field_8774 view.
 have Low:=@low_size(Store.acc 8774%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite Width in Low. rewrite -Low Norm in Valid.
 case E0:(is_zero(Store.acc 30795%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 30795%num. split;first by unfold write_guards;cbn[List.In];tauto. exact E0. }
 case E1:(is_zero(Store.acc 30547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 30547%num. split;first by unfold write_guards;cbn[List.In];tauto. exact E1. }
 case E2:(is_zero(Store.acc 30298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 30298%num. split;first by unfold write_guards;cbn[List.In];tauto. exact E2. }
 case E3:(is_zero(Store.acc 28098%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 28098%num. split;first by unfold write_guards;cbn[List.In];tauto. exact E3. }
 case E4:(is_zero(Store.acc 27562%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 27562%num. split;first by unfold write_guards;cbn[List.In];tauto. exact E4. }
 case E5:(is_zero(Store.acc 26844%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 26844%num. split;first by unfold write_guards;cbn[List.In];tauto. exact E5. }
 case E6:(is_zero(Store.acc 24549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 24549%num. split;first by unfold write_guards;cbn[List.In];tauto. exact E6. }
 case E7:(is_zero(Store.acc 23905%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 23905%num. split;first by unfold write_guards;cbn[List.In];tauto. exact E7. }
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_8774, ReferenceStoreValidView.ReferenceStoreValidView.value_10054, ReferenceStoreValidView.ReferenceStoreValidView.value_10272, ReferenceStoreValidView.ReferenceStoreValidView.value_14544, ReferenceStoreValidView.ReferenceStoreValidView.value_14685, ReferenceStoreValidView.ReferenceStoreValidView.value_23938, ReferenceStoreValidView.ReferenceStoreValidView.value_24581, ReferenceStoreValidView.ReferenceStoreValidView.value_26877, ReferenceStoreValidView.ReferenceStoreValidView.value_27594, ReferenceStoreValidView.ReferenceStoreValidView.value_28132, ReferenceStoreValidView.ReferenceStoreValidView.value_28131, ReferenceStoreValidView.ReferenceStoreValidView.value_30332, ReferenceStoreValidView.ReferenceStoreValidView.value_30331, ReferenceStoreValidView.ReferenceStoreValidView.value_30581, ReferenceStoreValidView.ReferenceStoreValidView.value_30580, ReferenceStoreValidView.ReferenceStoreValidView.value_14684 in Valid.
 rewrite E0 E1 E2 E3 E4 E5 E6 E7 in Valid. case:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Valid;discriminate Valid.
Qed.
Definition read_guards:seq VarOrder.T:=[::32400%num;32041%num;31682%num;31377%num;31021%num;28704%num;28347%num;27790%num;27167%num;24778%num;24204%num].
Theorem read_selected {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists id,List.In id read_guards /\is_zero(Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Valid.
 have[_[Width Norm]]:=ReferenceLoadValidView.ReferenceLoadValidView.field_8781 view.
 have Low:=@low_size(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite Width in Low. rewrite -Low Norm in Valid.
 case E0:(is_zero(Store.acc 32400%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 32400%num. split;first by unfold read_guards;cbn[List.In];tauto. exact E0. }
 case E1:(is_zero(Store.acc 32041%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 32041%num. split;first by unfold read_guards;cbn[List.In];tauto. exact E1. }
 case E2:(is_zero(Store.acc 31682%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 31682%num. split;first by unfold read_guards;cbn[List.In];tauto. exact E2. }
 case E3:(is_zero(Store.acc 31377%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 31377%num. split;first by unfold read_guards;cbn[List.In];tauto. exact E3. }
 case E4:(is_zero(Store.acc 31021%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 31021%num. split;first by unfold read_guards;cbn[List.In];tauto. exact E4. }
 case E5:(is_zero(Store.acc 28704%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 28704%num. split;first by unfold read_guards;cbn[List.In];tauto. exact E5. }
 case E6:(is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 28347%num. split;first by unfold read_guards;cbn[List.In];tauto. exact E6. }
 case E7:(is_zero(Store.acc 27790%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 27790%num. split;first by unfold read_guards;cbn[List.In];tauto. exact E7. }
 case E8:(is_zero(Store.acc 27167%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 27167%num. split;first by unfold read_guards;cbn[List.In];tauto. exact E8. }
 case E9:(is_zero(Store.acc 24778%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 24778%num. split;first by unfold read_guards;cbn[List.In];tauto. exact E9. }
 case E10:(is_zero(Store.acc 24204%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 { exists 24204%num. split;first by unfold read_guards;cbn[List.In];tauto. exact E10. }
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_8781, ReferenceLoadValidView.ReferenceLoadValidView.value_10057, ReferenceLoadValidView.ReferenceLoadValidView.value_10275, ReferenceLoadValidView.ReferenceLoadValidView.value_14546, ReferenceLoadValidView.ReferenceLoadValidView.value_14715, ReferenceLoadValidView.ReferenceLoadValidView.value_24298, ReferenceLoadValidView.ReferenceLoadValidView.value_24872, ReferenceLoadValidView.ReferenceLoadValidView.value_27261, ReferenceLoadValidView.ReferenceLoadValidView.value_27884, ReferenceLoadValidView.ReferenceLoadValidView.value_28443, ReferenceLoadValidView.ReferenceLoadValidView.value_28442, ReferenceLoadValidView.ReferenceLoadValidView.value_28800, ReferenceLoadValidView.ReferenceLoadValidView.value_28799, ReferenceLoadValidView.ReferenceLoadValidView.value_31117, ReferenceLoadValidView.ReferenceLoadValidView.value_31116, ReferenceLoadValidView.ReferenceLoadValidView.value_31469, ReferenceLoadValidView.ReferenceLoadValidView.value_31778, ReferenceLoadValidView.ReferenceLoadValidView.value_31777, ReferenceLoadValidView.ReferenceLoadValidView.value_32137, ReferenceLoadValidView.ReferenceLoadValidView.value_32136, ReferenceLoadValidView.ReferenceLoadValidView.value_32480, ReferenceLoadValidView.ReferenceLoadValidView.value_14714 in Valid.
 rewrite E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 in Valid. case:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Valid;discriminate Valid.
Qed.
End ReferenceMemoryValidActiveRows.
Print Assumptions ReferenceMemoryValidActiveRows.write_selected.
Print Assumptions ReferenceMemoryValidActiveRows.read_selected.
