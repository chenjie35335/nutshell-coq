From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTLSUInnerStatePredicatesBindings DecoderMaskSemantics ActualRegisterLane.
Module DUTLSUInnerStatePredicates.



Ltac member:=apply NutProof.DUTLSUInnerStatePredicatesBindings.DUTLSUInnerStatePredicatesBindings.member_pending;cbn[NutProof.DUTLSUInnerStatePredicatesBindings.DUTLSUInnerStatePredicatesBindings.statements List.In];tauto.
Theorem state_comparisons {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size(Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 ->
 Store.acc 45497%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::from_nat 2 0 == Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)] /\
 Store.acc 45500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::from_nat 2 1 == Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)] /\
 Store.acc 45503%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::from_nat 2 2 == Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)] /\
 Store.acc 45504%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::from_nat 2 3 == Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)].
Proof.
 intros Width.
 have Typ:TE.vtyp 45243%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
 { apply NutProof.DUTLSUInnerStatePredicatesBindings.DUTLSUInnerStatePredicatesBindings.wire_type;cbn[NutProof.DUTLSUInnerStatePredicatesBindings.DUTLSUInnerStatePredicatesBindings.wires List.In];tauto. }
 have E0:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45497%num 45243%num 2 2 [::false;false]
 Logic.eq_refl Logic.eq_refl Width Typ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45497%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (45243%num)))) ltac:(member)).
 have E1:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45500%num 45243%num 2 2 [::true;false]
 Logic.eq_refl Logic.eq_refl Width Typ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45500%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (45243%num)))) ltac:(member)).
 have E2:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45503%num 45243%num 2 2 [::false;true]
 Logic.eq_refl Logic.eq_refl Width Typ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45503%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (45243%num)))) ltac:(member)).
 have E3:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45504%num 45243%num 2 2 [::true;true]
 Logic.eq_refl Logic.eq_refl Width Typ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45504%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (45243%num)))) ltac:(member)).
 exact(conj E0(conj E1(conj E2 E3))).
Qed.
Print Assumptions state_comparisons.
End DUTLSUInnerStatePredicates.
