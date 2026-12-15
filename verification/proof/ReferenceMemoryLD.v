From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require ReferenceMemoryLDImmediate ReferenceMemoryAddressLoadTypes ReferenceMemoryAddressLoadArithmetic ReferenceMemoryAddressPorts ReferenceMemoryAddressStoreDouble ReferenceMemoryValidBoolean ReferenceMemoryForwardValidMask MemoryOrdinaryLoadInstruction.
Module ReferenceMemoryLD.










Theorem actual_ld_address_leaf {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern 3(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28508%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9139%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 28509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view. rewrite Valid in Character.
 have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.ld_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.ld_row by rewrite ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.ld_mask ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.ld_literal.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.ld_row ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.ld_member Match.
 change(Store.acc 28347%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Class.
 have Active:is_zero(Store.acc 28347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Z24204:=ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.excluded_zero view 24204%num Active Logic.eq_refl Logic.eq_refl.
 have Z24778:=ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.excluded_zero view 24778%num Active Logic.eq_refl Logic.eq_refl.
 have Z27167:=ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.excluded_zero view 27167%num Active Logic.eq_refl Logic.eq_refl.
 have Z27790:=ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.excluded_zero view 27790%num Active Logic.eq_refl Logic.eq_refl.
 have Z28704:=ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.excluded_zero view 28704%num Active Logic.eq_refl Logic.eq_refl.
 have Z31021:=ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.excluded_zero view 31021%num Active Logic.eq_refl Logic.eq_refl.
 have Z31377:=ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.excluded_zero view 31377%num Active Logic.eq_refl Logic.eq_refl.
 have Z31682:=ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.excluded_zero view 31682%num Active Logic.eq_refl Logic.eq_refl.
 have Z32041:=ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.excluded_zero view 32041%num Active Logic.eq_refl Logic.eq_refl.
 have Z32400:=ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.excluded_zero view 32400%num Active Logic.eq_refl Logic.eq_refl.
unfold ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_selected, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14715, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24298, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24872, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27261, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27884, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28443, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28442, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28800, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28799, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31117, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31116, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31469, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31778, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31777, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32137, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32136, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32480, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14714 in Selected.
 rewrite Z24204 Z24778 Z27167 Z27790 Z28704 Z31021 Z31377 Z31682 Z32041 Z32400 Active in Selected.
 have Aligned:is_zero(Store.acc 28449%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case E:(is_zero(Store.acc 28449%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Selected;first discriminate Selected. exact E. }
 have E15120:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)15120%num 9772%num 15122%num 15121%num true (ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 15122%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 15121%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))Checker
 (ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1557 15120%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (15122%num)) (@Eref VarOrder.T (15121%num))) Logic.eq_refl Logic.eq_refl).
 have E15122:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)15122%num 24204%num 24271%num 24270%num false (ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 24271%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 24270%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))Z24204
 (ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1556 15122%num (@Emux VarOrder.T (@Eref VarOrder.T (24204%num)) (@Eref VarOrder.T (24271%num)) (@Eref VarOrder.T (24270%num))) Logic.eq_refl Logic.eq_refl).
 have E24270:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)24270%num 24778%num 24845%num 24844%num false (ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 24845%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 24844%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))Z24778
 (ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1553 24270%num (@Emux VarOrder.T (@Eref VarOrder.T (24778%num)) (@Eref VarOrder.T (24845%num)) (@Eref VarOrder.T (24844%num))) Logic.eq_refl Logic.eq_refl).
 have E24844:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)24844%num 27167%num 27234%num 27233%num false (ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 27234%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 27233%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))Z27167
 (ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1550 24844%num (@Emux VarOrder.T (@Eref VarOrder.T (27167%num)) (@Eref VarOrder.T (27234%num)) (@Eref VarOrder.T (27233%num))) Logic.eq_refl Logic.eq_refl).
 have E27233:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)27233%num 27790%num 27857%num 27856%num false (ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 27857%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 27856%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))Z27790
 (ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1547 27233%num (@Emux VarOrder.T (@Eref VarOrder.T (27790%num)) (@Eref VarOrder.T (27857%num)) (@Eref VarOrder.T (27856%num))) Logic.eq_refl Logic.eq_refl).
 have E27856:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)27856%num 28347%num 28415%num 28414%num true (ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 28415%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 28414%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))Active
 (ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1544 27856%num (@Emux VarOrder.T (@Eref VarOrder.T (28347%num)) (@Eref VarOrder.T (28415%num)) (@Eref VarOrder.T (28414%num))) Logic.eq_refl Logic.eq_refl).
 have E28415:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)28415%num 28449%num 28483%num 28482%num true (NutProof.ReferenceMemoryAddressLoadTypes.ReferenceMemoryAddressLoadTypes.node64 view 28483%num ltac:(cbn[NutProof.ReferenceMemoryAddressLoadTypes.ReferenceMemoryAddressLoadTypes.targets64 List.In];tauto))(NutProof.ReferenceMemoryAddressLoadTypes.ReferenceMemoryAddressLoadTypes.node64 view 28482%num ltac:(cbn[NutProof.ReferenceMemoryAddressLoadTypes.ReferenceMemoryAddressLoadTypes.targets64 List.In];tauto))Aligned
 (ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1543 28415%num (@Emux VarOrder.T (@Eref VarOrder.T (28449%num)) (@Eref VarOrder.T (28483%num)) (@Eref VarOrder.T (28482%num))) Logic.eq_refl Logic.eq_refl).
 have E28483:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)28483%num 28508%num 28510%num 28509%num false (NutProof.ReferenceMemoryAddressLoadTypes.ReferenceMemoryAddressLoadTypes.node64 view 28510%num ltac:(cbn[NutProof.ReferenceMemoryAddressLoadTypes.ReferenceMemoryAddressLoadTypes.targets64 List.In];tauto))(NutProof.ReferenceMemoryAddressLoadTypes.ReferenceMemoryAddressLoadTypes.node64 view 28509%num ltac:(cbn[NutProof.ReferenceMemoryAddressLoadTypes.ReferenceMemoryAddressLoadTypes.targets64 List.In];tauto))VMoff
 (ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1539 28483%num (@Emux VarOrder.T (@Eref VarOrder.T (28508%num)) (@Eref VarOrder.T (28510%num)) (@Eref VarOrder.T (28509%num))) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceMemoryAddressPorts.ReferenceMemoryAddressPorts.load_port view) E15120 E15122 E24270 E24844 E27233 E27856 E28415 E28483 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Theorem actual_ld_virtual_address {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern 3(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28508%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9139%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(LoCircuit.LoCircuit.fit(Fuint 64)(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))).
Proof.
 move=>Pattern Valid VMoff.
 by rewrite(actual_ld_address_leaf view Pattern Valid VMoff)(ReferenceMemoryAddressLoadArithmetic.ReferenceMemoryAddressLoadArithmetic.bare_load_sum view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.actual_pattern_ld_immediate view Pattern Valid).
Qed.
Print Assumptions actual_ld_address_leaf.
Print Assumptions actual_ld_virtual_address.
End ReferenceMemoryLD.
