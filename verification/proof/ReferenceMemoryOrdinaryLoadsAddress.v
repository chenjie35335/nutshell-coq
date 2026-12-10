From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoTypedNodeWidth.
From NutProof Require ReferenceMemoryLD ReferenceMemoryLBImmediate ReferenceMemoryLHImmediate ReferenceMemoryLWImmediate ReferenceMemoryLBUImmediate ReferenceMemoryLHUImmediate ReferenceMemoryLWUImmediate ReferenceMemoryOrdinaryLoadsAddressTypes ReferenceMemoryLDImmediate ReferenceMemoryAddressLoadTypes ReferenceMemoryAddressLoadArithmetic ReferenceMemoryAddressPorts ReferenceMemoryAddressStoreDouble ReferenceMemoryValidBoolean ReferenceMemoryForwardValidMask MemoryOrdinaryLoadInstruction.
Module ReferenceMemoryOrdinaryLoadsAddress.
Module I:=ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.
Module A:=ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.
Module T:=ReferenceMemoryAddressLoadTypes.ReferenceMemoryAddressLoadTypes.
Module G:=ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.
Module F:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module N:=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.
Module OT:=ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.
Theorem actual_lb_virtual_address {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern 0(Store.acc 14936%num(L.lane_store view)) ->
 is_zero(Store.acc 8781%num(L.lane_store view))=false ->
 is_zero(Store.acc 32547%num(L.lane_store view))=true ->
 Store.acc 9139%num(L.lane_store view)=C.fit(Fuint 64)(LoFirrtl.addB_ext(C.fit(Fuint 64)(Store.acc 20102%num(L.lane_store view)))(C.fit(Fuint 64)(N.normal_i(Store.acc 14936%num(L.lane_store view))))).
Proof.
 move=>Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view. rewrite Valid in Character.
 have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Match:andB(low 32(Store.acc 14936%num(L.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.lb_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.lb_row by rewrite ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.lb_mask ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.lb_literal.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.lb_row ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.lb_member Match.
 change(Store.acc 32400%num(L.lane_store view)=[::true])in Class.
 have Active:is_zero(Store.acc 32400%num(L.lane_store view))=false by rewrite Class.
 have Z24204:=ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.excluded_zero view 24204%num Active Logic.eq_refl Logic.eq_refl.
 have Z24778:=ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.excluded_zero view 24778%num Active Logic.eq_refl Logic.eq_refl.
 have Z27167:=ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.excluded_zero view 27167%num Active Logic.eq_refl Logic.eq_refl.
 have Z27790:=ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.excluded_zero view 27790%num Active Logic.eq_refl Logic.eq_refl.
 have Z28347:=ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.excluded_zero view 28347%num Active Logic.eq_refl Logic.eq_refl.
 have Z28704:=ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.excluded_zero view 28704%num Active Logic.eq_refl Logic.eq_refl.
 have Z31021:=ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.excluded_zero view 31021%num Active Logic.eq_refl Logic.eq_refl.
 have Z31377:=ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.excluded_zero view 31377%num Active Logic.eq_refl Logic.eq_refl.
 have Z31682:=ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.excluded_zero view 31682%num Active Logic.eq_refl Logic.eq_refl.
 have Z32041:=ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.excluded_zero view 32041%num Active Logic.eq_refl Logic.eq_refl.
unfold ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_selected, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14715, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24298, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24872, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27261, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27884, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28443, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28442, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28800, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28799, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31117, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31116, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31469, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31778, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31777, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32137, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32136, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32480, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14714 in Selected.
 rewrite Z24204 Z24778 Z27167 Z27790 Z28347 Z28704 Z31021 Z31377 Z31682 Z32041 Active in Selected.
 have Aligned:is_zero(Store.acc 32486%num(L.lane_store view))=false.
 { case E:(is_zero(Store.acc 32486%num(L.lane_store view)))in Selected;first discriminate Selected. exact E. }
 have E15120:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)15120%num 9772%num 15122%num 15121%num true (OT.node64 view 15122%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 15121%num ltac:(cbn[OT.targets64 List.In];tauto))Checker
 (G.equation_at view 1557 15120%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (15122%num)) (@Eref VarOrder.T (15121%num))) Logic.eq_refl Logic.eq_refl).
 have E15122:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)15122%num 24204%num 24271%num 24270%num false (OT.node64 view 24271%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 24270%num ltac:(cbn[OT.targets64 List.In];tauto))Z24204
 (G.equation_at view 1556 15122%num (@Emux VarOrder.T (@Eref VarOrder.T (24204%num)) (@Eref VarOrder.T (24271%num)) (@Eref VarOrder.T (24270%num))) Logic.eq_refl Logic.eq_refl).
 have E24270:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)24270%num 24778%num 24845%num 24844%num false (OT.node64 view 24845%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 24844%num ltac:(cbn[OT.targets64 List.In];tauto))Z24778
 (G.equation_at view 1553 24270%num (@Emux VarOrder.T (@Eref VarOrder.T (24778%num)) (@Eref VarOrder.T (24845%num)) (@Eref VarOrder.T (24844%num))) Logic.eq_refl Logic.eq_refl).
 have E24844:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)24844%num 27167%num 27234%num 27233%num false (OT.node64 view 27234%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 27233%num ltac:(cbn[OT.targets64 List.In];tauto))Z27167
 (G.equation_at view 1550 24844%num (@Emux VarOrder.T (@Eref VarOrder.T (27167%num)) (@Eref VarOrder.T (27234%num)) (@Eref VarOrder.T (27233%num))) Logic.eq_refl Logic.eq_refl).
 have E27233:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)27233%num 27790%num 27857%num 27856%num false (OT.node64 view 27857%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 27856%num ltac:(cbn[OT.targets64 List.In];tauto))Z27790
 (G.equation_at view 1547 27233%num (@Emux VarOrder.T (@Eref VarOrder.T (27790%num)) (@Eref VarOrder.T (27857%num)) (@Eref VarOrder.T (27856%num))) Logic.eq_refl Logic.eq_refl).
 have E27856:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)27856%num 28347%num 28415%num 28414%num false (OT.node64 view 28415%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28414%num ltac:(cbn[OT.targets64 List.In];tauto))Z28347
 (G.equation_at view 1544 27856%num (@Emux VarOrder.T (@Eref VarOrder.T (28347%num)) (@Eref VarOrder.T (28415%num)) (@Eref VarOrder.T (28414%num))) Logic.eq_refl Logic.eq_refl).
 have E28414:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)28414%num 28704%num 28772%num 28771%num false (OT.node64 view 28772%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28771%num ltac:(cbn[OT.targets64 List.In];tauto))Z28704
 (G.equation_at view 1537 28414%num (@Emux VarOrder.T (@Eref VarOrder.T (28704%num)) (@Eref VarOrder.T (28772%num)) (@Eref VarOrder.T (28771%num))) Logic.eq_refl Logic.eq_refl).
 have E28771:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)28771%num 31021%num 31089%num 31088%num false (OT.node64 view 31089%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31088%num ltac:(cbn[OT.targets64 List.In];tauto))Z31021
 (G.equation_at view 1530 28771%num (@Emux VarOrder.T (@Eref VarOrder.T (31021%num)) (@Eref VarOrder.T (31089%num)) (@Eref VarOrder.T (31088%num))) Logic.eq_refl Logic.eq_refl).
 have E31088:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31088%num 31377%num 31442%num 31441%num false (OT.node64 view 31442%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31441%num ltac:(cbn[OT.targets64 List.In];tauto))Z31377
 (G.equation_at view 1523 31088%num (@Emux VarOrder.T (@Eref VarOrder.T (31377%num)) (@Eref VarOrder.T (31442%num)) (@Eref VarOrder.T (31441%num))) Logic.eq_refl Logic.eq_refl).
 have E31441:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31441%num 31682%num 31750%num 31749%num false (OT.node64 view 31750%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31749%num ltac:(cbn[OT.targets64 List.In];tauto))Z31682
 (G.equation_at view 1520 31441%num (@Emux VarOrder.T (@Eref VarOrder.T (31682%num)) (@Eref VarOrder.T (31750%num)) (@Eref VarOrder.T (31749%num))) Logic.eq_refl Logic.eq_refl).
 have E31749:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31749%num 32041%num 32109%num 32108%num false (OT.node64 view 32109%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 32108%num ltac:(cbn[OT.targets64 List.In];tauto))Z32041
 (G.equation_at view 1513 31749%num (@Emux VarOrder.T (@Eref VarOrder.T (32041%num)) (@Eref VarOrder.T (32109%num)) (@Eref VarOrder.T (32108%num))) Logic.eq_refl Logic.eq_refl).
 have E32108:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)32108%num 32400%num 32466%num 15121%num true (OT.node64 view 32466%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 15121%num ltac:(cbn[OT.targets64 List.In];tauto))Active
 (G.equation_at view 1506 32108%num (@Emux VarOrder.T (@Eref VarOrder.T (32400%num)) (@Eref VarOrder.T (32466%num)) (@Eref VarOrder.T (15121%num))) Logic.eq_refl Logic.eq_refl).
 have E32466:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)32466%num 32486%num 32520%num 32519%num true (OT.node64 view 32520%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 32519%num ltac:(cbn[OT.targets64 List.In];tauto))Aligned
 (G.equation_at view 1505 32466%num (@Emux VarOrder.T (@Eref VarOrder.T (32486%num)) (@Eref VarOrder.T (32520%num)) (@Eref VarOrder.T (32519%num))) Logic.eq_refl Logic.eq_refl).
 have E32520:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)32520%num 32547%num 32549%num 32548%num false (OT.node64 view 32549%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 32548%num ltac:(cbn[OT.targets64 List.In];tauto))VMoff
 (G.equation_at view 1501 32520%num (@Emux VarOrder.T (@Eref VarOrder.T (32547%num)) (@Eref VarOrder.T (32549%num)) (@Eref VarOrder.T (32548%num))) Logic.eq_refl Logic.eq_refl).
 have N32738:=G.equation_at view 1486 32738%num (@Eref VarOrder.T (20102%num)) Logic.eq_refl Logic.eq_refl.
 have N32737:=G.equation_at view 1487 32737%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (32738%num)) (@Eref VarOrder.T (23896%num))) Logic.eq_refl Logic.eq_refl.
 have N32548:=G.equation_at view 1488 32548%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (32737%num))) Logic.eq_refl Logic.eq_refl.
 have TL:=OT.node64 view 32738%num ltac:(cbn[OT.targets64 List.In];tauto).
 have TR:=OT.node64 view 23896%num ltac:(cbn[OT.targets64 List.In];tauto).
 have SL:=typed_node_value_width choices phase[::](V.view_types view)(L.lane_store view)32738%num _ 64 N32738 TL.
 have SR:=typed_node_value_width choices phase[::](V.view_types view)(L.lane_store view)23896%num _ 64 (G.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) Logic.eq_refl Logic.eq_refl)TR.
 have Left:=F.reference choices phase[::](V.view_types view)(L.lane_store view)32738%num 20102%num (A.node64 view 20102%num ltac:(cbn[A.targets64 List.In];tauto))N32738.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](V.view_types view)(L.lane_store view)32737%num 32548%num 32738%num 23896%num N32737 N32548 TL TR SL SR.
 rewrite(ReferenceMemoryAddressPorts.ReferenceMemoryAddressPorts.load_port view) E15120 E15122 E24270 E24844 E27233 E27856 E28414 E28771 E31088 E31441 E31749 E32108 E32466 E32520 !P.fit_idempotent Sum Left !P.fit_idempotent.
 have ImmWidth:size(N.normal_i(Store.acc 14936%num(L.lane_store view)))= 64.
 { rewrite -N.normal_i_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50211 _). }
 by rewrite(ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.actual_pattern_lb_immediate view Pattern Valid)(P.fit_at_width 64 _ ImmWidth).
Qed.
Theorem actual_lh_virtual_address {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern 1(Store.acc 14936%num(L.lane_store view)) ->
 is_zero(Store.acc 8781%num(L.lane_store view))=false ->
 is_zero(Store.acc 32204%num(L.lane_store view))=true ->
 Store.acc 9139%num(L.lane_store view)=C.fit(Fuint 64)(LoFirrtl.addB_ext(C.fit(Fuint 64)(Store.acc 20102%num(L.lane_store view)))(C.fit(Fuint 64)(N.normal_i(Store.acc 14936%num(L.lane_store view))))).
Proof.
 move=>Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view. rewrite Valid in Character.
 have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Match:andB(low 32(Store.acc 14936%num(L.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_row by rewrite ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_mask ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_literal.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_row ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_member Match.
 change(Store.acc 32041%num(L.lane_store view)=[::true])in Class.
 have Active:is_zero(Store.acc 32041%num(L.lane_store view))=false by rewrite Class.
 have Z24204:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 24204%num Active Logic.eq_refl Logic.eq_refl.
 have Z24778:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 24778%num Active Logic.eq_refl Logic.eq_refl.
 have Z27167:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 27167%num Active Logic.eq_refl Logic.eq_refl.
 have Z27790:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 27790%num Active Logic.eq_refl Logic.eq_refl.
 have Z28347:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 28347%num Active Logic.eq_refl Logic.eq_refl.
 have Z28704:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 28704%num Active Logic.eq_refl Logic.eq_refl.
 have Z31021:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 31021%num Active Logic.eq_refl Logic.eq_refl.
 have Z31377:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 31377%num Active Logic.eq_refl Logic.eq_refl.
 have Z31682:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 31682%num Active Logic.eq_refl Logic.eq_refl.
 have Z32400:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 32400%num Active Logic.eq_refl Logic.eq_refl.
unfold ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_selected, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14715, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24298, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24872, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27261, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27884, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28443, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28442, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28800, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28799, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31117, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31116, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31469, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31778, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31777, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32137, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32136, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32480, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14714 in Selected.
 rewrite Z24204 Z24778 Z27167 Z27790 Z28347 Z28704 Z31021 Z31377 Z31682 Active Z32400 in Selected.
 have Aligned:is_zero(Store.acc 32143%num(L.lane_store view))=false.
 { case E:(is_zero(Store.acc 32143%num(L.lane_store view)))in Selected;first discriminate Selected. exact E. }
 have E15120:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)15120%num 9772%num 15122%num 15121%num true (OT.node64 view 15122%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 15121%num ltac:(cbn[OT.targets64 List.In];tauto))Checker
 (G.equation_at view 1557 15120%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (15122%num)) (@Eref VarOrder.T (15121%num))) Logic.eq_refl Logic.eq_refl).
 have E15122:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)15122%num 24204%num 24271%num 24270%num false (OT.node64 view 24271%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 24270%num ltac:(cbn[OT.targets64 List.In];tauto))Z24204
 (G.equation_at view 1556 15122%num (@Emux VarOrder.T (@Eref VarOrder.T (24204%num)) (@Eref VarOrder.T (24271%num)) (@Eref VarOrder.T (24270%num))) Logic.eq_refl Logic.eq_refl).
 have E24270:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)24270%num 24778%num 24845%num 24844%num false (OT.node64 view 24845%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 24844%num ltac:(cbn[OT.targets64 List.In];tauto))Z24778
 (G.equation_at view 1553 24270%num (@Emux VarOrder.T (@Eref VarOrder.T (24778%num)) (@Eref VarOrder.T (24845%num)) (@Eref VarOrder.T (24844%num))) Logic.eq_refl Logic.eq_refl).
 have E24844:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)24844%num 27167%num 27234%num 27233%num false (OT.node64 view 27234%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 27233%num ltac:(cbn[OT.targets64 List.In];tauto))Z27167
 (G.equation_at view 1550 24844%num (@Emux VarOrder.T (@Eref VarOrder.T (27167%num)) (@Eref VarOrder.T (27234%num)) (@Eref VarOrder.T (27233%num))) Logic.eq_refl Logic.eq_refl).
 have E27233:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)27233%num 27790%num 27857%num 27856%num false (OT.node64 view 27857%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 27856%num ltac:(cbn[OT.targets64 List.In];tauto))Z27790
 (G.equation_at view 1547 27233%num (@Emux VarOrder.T (@Eref VarOrder.T (27790%num)) (@Eref VarOrder.T (27857%num)) (@Eref VarOrder.T (27856%num))) Logic.eq_refl Logic.eq_refl).
 have E27856:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)27856%num 28347%num 28415%num 28414%num false (OT.node64 view 28415%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28414%num ltac:(cbn[OT.targets64 List.In];tauto))Z28347
 (G.equation_at view 1544 27856%num (@Emux VarOrder.T (@Eref VarOrder.T (28347%num)) (@Eref VarOrder.T (28415%num)) (@Eref VarOrder.T (28414%num))) Logic.eq_refl Logic.eq_refl).
 have E28414:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)28414%num 28704%num 28772%num 28771%num false (OT.node64 view 28772%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28771%num ltac:(cbn[OT.targets64 List.In];tauto))Z28704
 (G.equation_at view 1537 28414%num (@Emux VarOrder.T (@Eref VarOrder.T (28704%num)) (@Eref VarOrder.T (28772%num)) (@Eref VarOrder.T (28771%num))) Logic.eq_refl Logic.eq_refl).
 have E28771:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)28771%num 31021%num 31089%num 31088%num false (OT.node64 view 31089%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31088%num ltac:(cbn[OT.targets64 List.In];tauto))Z31021
 (G.equation_at view 1530 28771%num (@Emux VarOrder.T (@Eref VarOrder.T (31021%num)) (@Eref VarOrder.T (31089%num)) (@Eref VarOrder.T (31088%num))) Logic.eq_refl Logic.eq_refl).
 have E31088:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31088%num 31377%num 31442%num 31441%num false (OT.node64 view 31442%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31441%num ltac:(cbn[OT.targets64 List.In];tauto))Z31377
 (G.equation_at view 1523 31088%num (@Emux VarOrder.T (@Eref VarOrder.T (31377%num)) (@Eref VarOrder.T (31442%num)) (@Eref VarOrder.T (31441%num))) Logic.eq_refl Logic.eq_refl).
 have E31441:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31441%num 31682%num 31750%num 31749%num false (OT.node64 view 31750%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31749%num ltac:(cbn[OT.targets64 List.In];tauto))Z31682
 (G.equation_at view 1520 31441%num (@Emux VarOrder.T (@Eref VarOrder.T (31682%num)) (@Eref VarOrder.T (31750%num)) (@Eref VarOrder.T (31749%num))) Logic.eq_refl Logic.eq_refl).
 have E31749:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31749%num 32041%num 32109%num 32108%num true (OT.node64 view 32109%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 32108%num ltac:(cbn[OT.targets64 List.In];tauto))Active
 (G.equation_at view 1513 31749%num (@Emux VarOrder.T (@Eref VarOrder.T (32041%num)) (@Eref VarOrder.T (32109%num)) (@Eref VarOrder.T (32108%num))) Logic.eq_refl Logic.eq_refl).
 have E32109:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)32109%num 32143%num 32177%num 32176%num true (OT.node64 view 32177%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 32176%num ltac:(cbn[OT.targets64 List.In];tauto))Aligned
 (G.equation_at view 1512 32109%num (@Emux VarOrder.T (@Eref VarOrder.T (32143%num)) (@Eref VarOrder.T (32177%num)) (@Eref VarOrder.T (32176%num))) Logic.eq_refl Logic.eq_refl).
 have E32177:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)32177%num 32204%num 32206%num 32205%num false (OT.node64 view 32206%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 32205%num ltac:(cbn[OT.targets64 List.In];tauto))VMoff
 (G.equation_at view 1508 32177%num (@Emux VarOrder.T (@Eref VarOrder.T (32204%num)) (@Eref VarOrder.T (32206%num)) (@Eref VarOrder.T (32205%num))) Logic.eq_refl Logic.eq_refl).
 have N32395:=G.equation_at view 1464 32395%num (@Eref VarOrder.T (20102%num)) Logic.eq_refl Logic.eq_refl.
 have N32394:=G.equation_at view 1465 32394%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (32395%num)) (@Eref VarOrder.T (23896%num))) Logic.eq_refl Logic.eq_refl.
 have N32205:=G.equation_at view 1466 32205%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (32394%num))) Logic.eq_refl Logic.eq_refl.
 have TL:=OT.node64 view 32395%num ltac:(cbn[OT.targets64 List.In];tauto).
 have TR:=OT.node64 view 23896%num ltac:(cbn[OT.targets64 List.In];tauto).
 have SL:=typed_node_value_width choices phase[::](V.view_types view)(L.lane_store view)32395%num _ 64 N32395 TL.
 have SR:=typed_node_value_width choices phase[::](V.view_types view)(L.lane_store view)23896%num _ 64 (G.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) Logic.eq_refl Logic.eq_refl)TR.
 have Left:=F.reference choices phase[::](V.view_types view)(L.lane_store view)32395%num 20102%num (A.node64 view 20102%num ltac:(cbn[A.targets64 List.In];tauto))N32395.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](V.view_types view)(L.lane_store view)32394%num 32205%num 32395%num 23896%num N32394 N32205 TL TR SL SR.
 rewrite(ReferenceMemoryAddressPorts.ReferenceMemoryAddressPorts.load_port view) E15120 E15122 E24270 E24844 E27233 E27856 E28414 E28771 E31088 E31441 E31749 E32109 E32177 !P.fit_idempotent Sum Left !P.fit_idempotent.
 have ImmWidth:size(N.normal_i(Store.acc 14936%num(L.lane_store view)))= 64.
 { rewrite -N.normal_i_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50211 _). }
 by rewrite(ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.actual_pattern_lh_immediate view Pattern Valid)(P.fit_at_width 64 _ ImmWidth).
Qed.
Theorem actual_lw_virtual_address {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern 2(Store.acc 14936%num(L.lane_store view)) ->
 is_zero(Store.acc 8781%num(L.lane_store view))=false ->
 is_zero(Store.acc 31845%num(L.lane_store view))=true ->
 Store.acc 9139%num(L.lane_store view)=C.fit(Fuint 64)(LoFirrtl.addB_ext(C.fit(Fuint 64)(Store.acc 20102%num(L.lane_store view)))(C.fit(Fuint 64)(N.normal_i(Store.acc 14936%num(L.lane_store view))))).
Proof.
 move=>Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view. rewrite Valid in Character.
 have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Match:andB(low 32(Store.acc 14936%num(L.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_row by rewrite ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_mask ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_literal.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_row ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_member Match.
 change(Store.acc 31682%num(L.lane_store view)=[::true])in Class.
 have Active:is_zero(Store.acc 31682%num(L.lane_store view))=false by rewrite Class.
 have Z24204:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 24204%num Active Logic.eq_refl Logic.eq_refl.
 have Z24778:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 24778%num Active Logic.eq_refl Logic.eq_refl.
 have Z27167:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 27167%num Active Logic.eq_refl Logic.eq_refl.
 have Z27790:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 27790%num Active Logic.eq_refl Logic.eq_refl.
 have Z28347:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 28347%num Active Logic.eq_refl Logic.eq_refl.
 have Z28704:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 28704%num Active Logic.eq_refl Logic.eq_refl.
 have Z31021:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 31021%num Active Logic.eq_refl Logic.eq_refl.
 have Z31377:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 31377%num Active Logic.eq_refl Logic.eq_refl.
 have Z32041:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 32041%num Active Logic.eq_refl Logic.eq_refl.
 have Z32400:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 32400%num Active Logic.eq_refl Logic.eq_refl.
unfold ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_selected, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14715, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24298, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24872, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27261, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27884, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28443, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28442, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28800, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28799, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31117, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31116, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31469, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31778, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31777, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32137, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32136, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32480, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14714 in Selected.
 rewrite Z24204 Z24778 Z27167 Z27790 Z28347 Z28704 Z31021 Z31377 Active Z32041 Z32400 in Selected.
 have Aligned:is_zero(Store.acc 31784%num(L.lane_store view))=false.
 { case E:(is_zero(Store.acc 31784%num(L.lane_store view)))in Selected;first discriminate Selected. exact E. }
 have E15120:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)15120%num 9772%num 15122%num 15121%num true (OT.node64 view 15122%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 15121%num ltac:(cbn[OT.targets64 List.In];tauto))Checker
 (G.equation_at view 1557 15120%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (15122%num)) (@Eref VarOrder.T (15121%num))) Logic.eq_refl Logic.eq_refl).
 have E15122:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)15122%num 24204%num 24271%num 24270%num false (OT.node64 view 24271%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 24270%num ltac:(cbn[OT.targets64 List.In];tauto))Z24204
 (G.equation_at view 1556 15122%num (@Emux VarOrder.T (@Eref VarOrder.T (24204%num)) (@Eref VarOrder.T (24271%num)) (@Eref VarOrder.T (24270%num))) Logic.eq_refl Logic.eq_refl).
 have E24270:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)24270%num 24778%num 24845%num 24844%num false (OT.node64 view 24845%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 24844%num ltac:(cbn[OT.targets64 List.In];tauto))Z24778
 (G.equation_at view 1553 24270%num (@Emux VarOrder.T (@Eref VarOrder.T (24778%num)) (@Eref VarOrder.T (24845%num)) (@Eref VarOrder.T (24844%num))) Logic.eq_refl Logic.eq_refl).
 have E24844:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)24844%num 27167%num 27234%num 27233%num false (OT.node64 view 27234%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 27233%num ltac:(cbn[OT.targets64 List.In];tauto))Z27167
 (G.equation_at view 1550 24844%num (@Emux VarOrder.T (@Eref VarOrder.T (27167%num)) (@Eref VarOrder.T (27234%num)) (@Eref VarOrder.T (27233%num))) Logic.eq_refl Logic.eq_refl).
 have E27233:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)27233%num 27790%num 27857%num 27856%num false (OT.node64 view 27857%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 27856%num ltac:(cbn[OT.targets64 List.In];tauto))Z27790
 (G.equation_at view 1547 27233%num (@Emux VarOrder.T (@Eref VarOrder.T (27790%num)) (@Eref VarOrder.T (27857%num)) (@Eref VarOrder.T (27856%num))) Logic.eq_refl Logic.eq_refl).
 have E27856:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)27856%num 28347%num 28415%num 28414%num false (OT.node64 view 28415%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28414%num ltac:(cbn[OT.targets64 List.In];tauto))Z28347
 (G.equation_at view 1544 27856%num (@Emux VarOrder.T (@Eref VarOrder.T (28347%num)) (@Eref VarOrder.T (28415%num)) (@Eref VarOrder.T (28414%num))) Logic.eq_refl Logic.eq_refl).
 have E28414:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)28414%num 28704%num 28772%num 28771%num false (OT.node64 view 28772%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28771%num ltac:(cbn[OT.targets64 List.In];tauto))Z28704
 (G.equation_at view 1537 28414%num (@Emux VarOrder.T (@Eref VarOrder.T (28704%num)) (@Eref VarOrder.T (28772%num)) (@Eref VarOrder.T (28771%num))) Logic.eq_refl Logic.eq_refl).
 have E28771:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)28771%num 31021%num 31089%num 31088%num false (OT.node64 view 31089%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31088%num ltac:(cbn[OT.targets64 List.In];tauto))Z31021
 (G.equation_at view 1530 28771%num (@Emux VarOrder.T (@Eref VarOrder.T (31021%num)) (@Eref VarOrder.T (31089%num)) (@Eref VarOrder.T (31088%num))) Logic.eq_refl Logic.eq_refl).
 have E31088:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31088%num 31377%num 31442%num 31441%num false (OT.node64 view 31442%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31441%num ltac:(cbn[OT.targets64 List.In];tauto))Z31377
 (G.equation_at view 1523 31088%num (@Emux VarOrder.T (@Eref VarOrder.T (31377%num)) (@Eref VarOrder.T (31442%num)) (@Eref VarOrder.T (31441%num))) Logic.eq_refl Logic.eq_refl).
 have E31441:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31441%num 31682%num 31750%num 31749%num true (OT.node64 view 31750%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31749%num ltac:(cbn[OT.targets64 List.In];tauto))Active
 (G.equation_at view 1520 31441%num (@Emux VarOrder.T (@Eref VarOrder.T (31682%num)) (@Eref VarOrder.T (31750%num)) (@Eref VarOrder.T (31749%num))) Logic.eq_refl Logic.eq_refl).
 have E31750:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31750%num 31784%num 31818%num 31817%num true (OT.node64 view 31818%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31817%num ltac:(cbn[OT.targets64 List.In];tauto))Aligned
 (G.equation_at view 1519 31750%num (@Emux VarOrder.T (@Eref VarOrder.T (31784%num)) (@Eref VarOrder.T (31818%num)) (@Eref VarOrder.T (31817%num))) Logic.eq_refl Logic.eq_refl).
 have E31818:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31818%num 31845%num 31847%num 31846%num false (OT.node64 view 31847%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31846%num ltac:(cbn[OT.targets64 List.In];tauto))VMoff
 (G.equation_at view 1515 31818%num (@Emux VarOrder.T (@Eref VarOrder.T (31845%num)) (@Eref VarOrder.T (31847%num)) (@Eref VarOrder.T (31846%num))) Logic.eq_refl Logic.eq_refl).
 have N32036:=G.equation_at view 1442 32036%num (@Eref VarOrder.T (20102%num)) Logic.eq_refl Logic.eq_refl.
 have N32035:=G.equation_at view 1443 32035%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (32036%num)) (@Eref VarOrder.T (23896%num))) Logic.eq_refl Logic.eq_refl.
 have N31846:=G.equation_at view 1444 31846%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (32035%num))) Logic.eq_refl Logic.eq_refl.
 have TL:=OT.node64 view 32036%num ltac:(cbn[OT.targets64 List.In];tauto).
 have TR:=OT.node64 view 23896%num ltac:(cbn[OT.targets64 List.In];tauto).
 have SL:=typed_node_value_width choices phase[::](V.view_types view)(L.lane_store view)32036%num _ 64 N32036 TL.
 have SR:=typed_node_value_width choices phase[::](V.view_types view)(L.lane_store view)23896%num _ 64 (G.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) Logic.eq_refl Logic.eq_refl)TR.
 have Left:=F.reference choices phase[::](V.view_types view)(L.lane_store view)32036%num 20102%num (A.node64 view 20102%num ltac:(cbn[A.targets64 List.In];tauto))N32036.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](V.view_types view)(L.lane_store view)32035%num 31846%num 32036%num 23896%num N32035 N31846 TL TR SL SR.
 rewrite(ReferenceMemoryAddressPorts.ReferenceMemoryAddressPorts.load_port view) E15120 E15122 E24270 E24844 E27233 E27856 E28414 E28771 E31088 E31441 E31750 E31818 !P.fit_idempotent Sum Left !P.fit_idempotent.
 have ImmWidth:size(N.normal_i(Store.acc 14936%num(L.lane_store view)))= 64.
 { rewrite -N.normal_i_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50211 _). }
 by rewrite(ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.actual_pattern_lw_immediate view Pattern Valid)(P.fit_at_width 64 _ ImmWidth).
Qed.
Theorem actual_lbu_virtual_address {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern 4(Store.acc 14936%num(L.lane_store view)) ->
 is_zero(Store.acc 8781%num(L.lane_store view))=false ->
 is_zero(Store.acc 31485%num(L.lane_store view))=true ->
 Store.acc 9139%num(L.lane_store view)=C.fit(Fuint 64)(LoFirrtl.addB_ext(C.fit(Fuint 64)(Store.acc 20102%num(L.lane_store view)))(C.fit(Fuint 64)(N.normal_i(Store.acc 14936%num(L.lane_store view))))).
Proof.
 move=>Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view. rewrite Valid in Character.
 have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Match:andB(low 32(Store.acc 14936%num(L.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.lbu_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.lbu_row by rewrite ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.lbu_mask ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.lbu_literal.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.lbu_row ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.lbu_member Match.
 change(Store.acc 31377%num(L.lane_store view)=[::true])in Class.
 have Active:is_zero(Store.acc 31377%num(L.lane_store view))=false by rewrite Class.
 have Z24204:=ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.excluded_zero view 24204%num Active Logic.eq_refl Logic.eq_refl.
 have Z24778:=ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.excluded_zero view 24778%num Active Logic.eq_refl Logic.eq_refl.
 have Z27167:=ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.excluded_zero view 27167%num Active Logic.eq_refl Logic.eq_refl.
 have Z27790:=ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.excluded_zero view 27790%num Active Logic.eq_refl Logic.eq_refl.
 have Z28347:=ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.excluded_zero view 28347%num Active Logic.eq_refl Logic.eq_refl.
 have Z28704:=ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.excluded_zero view 28704%num Active Logic.eq_refl Logic.eq_refl.
 have Z31021:=ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.excluded_zero view 31021%num Active Logic.eq_refl Logic.eq_refl.
 have Z31682:=ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.excluded_zero view 31682%num Active Logic.eq_refl Logic.eq_refl.
 have Z32041:=ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.excluded_zero view 32041%num Active Logic.eq_refl Logic.eq_refl.
 have Z32400:=ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.excluded_zero view 32400%num Active Logic.eq_refl Logic.eq_refl.
 have E15120:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)15120%num 9772%num 15122%num 15121%num true (OT.node64 view 15122%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 15121%num ltac:(cbn[OT.targets64 List.In];tauto))Checker
 (G.equation_at view 1557 15120%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (15122%num)) (@Eref VarOrder.T (15121%num))) Logic.eq_refl Logic.eq_refl).
 have E15122:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)15122%num 24204%num 24271%num 24270%num false (OT.node64 view 24271%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 24270%num ltac:(cbn[OT.targets64 List.In];tauto))Z24204
 (G.equation_at view 1556 15122%num (@Emux VarOrder.T (@Eref VarOrder.T (24204%num)) (@Eref VarOrder.T (24271%num)) (@Eref VarOrder.T (24270%num))) Logic.eq_refl Logic.eq_refl).
 have E24270:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)24270%num 24778%num 24845%num 24844%num false (OT.node64 view 24845%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 24844%num ltac:(cbn[OT.targets64 List.In];tauto))Z24778
 (G.equation_at view 1553 24270%num (@Emux VarOrder.T (@Eref VarOrder.T (24778%num)) (@Eref VarOrder.T (24845%num)) (@Eref VarOrder.T (24844%num))) Logic.eq_refl Logic.eq_refl).
 have E24844:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)24844%num 27167%num 27234%num 27233%num false (OT.node64 view 27234%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 27233%num ltac:(cbn[OT.targets64 List.In];tauto))Z27167
 (G.equation_at view 1550 24844%num (@Emux VarOrder.T (@Eref VarOrder.T (27167%num)) (@Eref VarOrder.T (27234%num)) (@Eref VarOrder.T (27233%num))) Logic.eq_refl Logic.eq_refl).
 have E27233:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)27233%num 27790%num 27857%num 27856%num false (OT.node64 view 27857%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 27856%num ltac:(cbn[OT.targets64 List.In];tauto))Z27790
 (G.equation_at view 1547 27233%num (@Emux VarOrder.T (@Eref VarOrder.T (27790%num)) (@Eref VarOrder.T (27857%num)) (@Eref VarOrder.T (27856%num))) Logic.eq_refl Logic.eq_refl).
 have E27856:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)27856%num 28347%num 28415%num 28414%num false (OT.node64 view 28415%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28414%num ltac:(cbn[OT.targets64 List.In];tauto))Z28347
 (G.equation_at view 1544 27856%num (@Emux VarOrder.T (@Eref VarOrder.T (28347%num)) (@Eref VarOrder.T (28415%num)) (@Eref VarOrder.T (28414%num))) Logic.eq_refl Logic.eq_refl).
 have E28414:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)28414%num 28704%num 28772%num 28771%num false (OT.node64 view 28772%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28771%num ltac:(cbn[OT.targets64 List.In];tauto))Z28704
 (G.equation_at view 1537 28414%num (@Emux VarOrder.T (@Eref VarOrder.T (28704%num)) (@Eref VarOrder.T (28772%num)) (@Eref VarOrder.T (28771%num))) Logic.eq_refl Logic.eq_refl).
 have E28771:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)28771%num 31021%num 31089%num 31088%num false (OT.node64 view 31089%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31088%num ltac:(cbn[OT.targets64 List.In];tauto))Z31021
 (G.equation_at view 1530 28771%num (@Emux VarOrder.T (@Eref VarOrder.T (31021%num)) (@Eref VarOrder.T (31089%num)) (@Eref VarOrder.T (31088%num))) Logic.eq_refl Logic.eq_refl).
 have E31088:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31088%num 31377%num 31442%num 31441%num true (OT.node64 view 31442%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31441%num ltac:(cbn[OT.targets64 List.In];tauto))Active
 (G.equation_at view 1523 31088%num (@Emux VarOrder.T (@Eref VarOrder.T (31377%num)) (@Eref VarOrder.T (31442%num)) (@Eref VarOrder.T (31441%num))) Logic.eq_refl Logic.eq_refl).
 have E31442:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31442%num 31485%num 31487%num 31486%num false (OT.node64 view 31487%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31486%num ltac:(cbn[OT.targets64 List.In];tauto))VMoff
 (G.equation_at view 1522 31442%num (@Emux VarOrder.T (@Eref VarOrder.T (31485%num)) (@Eref VarOrder.T (31487%num)) (@Eref VarOrder.T (31486%num))) Logic.eq_refl Logic.eq_refl).
 have N31676:=G.equation_at view 1420 31676%num (@Eref VarOrder.T (20102%num)) Logic.eq_refl Logic.eq_refl.
 have N31675:=G.equation_at view 1421 31675%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (31676%num)) (@Eref VarOrder.T (23896%num))) Logic.eq_refl Logic.eq_refl.
 have N31486:=G.equation_at view 1422 31486%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (31675%num))) Logic.eq_refl Logic.eq_refl.
 have TL:=OT.node64 view 31676%num ltac:(cbn[OT.targets64 List.In];tauto).
 have TR:=OT.node64 view 23896%num ltac:(cbn[OT.targets64 List.In];tauto).
 have SL:=typed_node_value_width choices phase[::](V.view_types view)(L.lane_store view)31676%num _ 64 N31676 TL.
 have SR:=typed_node_value_width choices phase[::](V.view_types view)(L.lane_store view)23896%num _ 64 (G.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) Logic.eq_refl Logic.eq_refl)TR.
 have Left:=F.reference choices phase[::](V.view_types view)(L.lane_store view)31676%num 20102%num (A.node64 view 20102%num ltac:(cbn[A.targets64 List.In];tauto))N31676.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](V.view_types view)(L.lane_store view)31675%num 31486%num 31676%num 23896%num N31675 N31486 TL TR SL SR.
 rewrite(ReferenceMemoryAddressPorts.ReferenceMemoryAddressPorts.load_port view) E15120 E15122 E24270 E24844 E27233 E27856 E28414 E28771 E31088 E31442 !P.fit_idempotent Sum Left !P.fit_idempotent.
 have ImmWidth:size(N.normal_i(Store.acc 14936%num(L.lane_store view)))= 64.
 { rewrite -N.normal_i_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50211 _). }
 by rewrite(ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.actual_pattern_lbu_immediate view Pattern Valid)(P.fit_at_width 64 _ ImmWidth).
Qed.
Theorem actual_lhu_virtual_address {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern 5(Store.acc 14936%num(L.lane_store view)) ->
 is_zero(Store.acc 8781%num(L.lane_store view))=false ->
 is_zero(Store.acc 31181%num(L.lane_store view))=true ->
 Store.acc 9139%num(L.lane_store view)=C.fit(Fuint 64)(LoFirrtl.addB_ext(C.fit(Fuint 64)(Store.acc 20102%num(L.lane_store view)))(C.fit(Fuint 64)(N.normal_i(Store.acc 14936%num(L.lane_store view))))).
Proof.
 move=>Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view. rewrite Valid in Character.
 have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Match:andB(low 32(Store.acc 14936%num(L.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_row by rewrite ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_mask ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_literal.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_row ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_member Match.
 change(Store.acc 31021%num(L.lane_store view)=[::true])in Class.
 have Active:is_zero(Store.acc 31021%num(L.lane_store view))=false by rewrite Class.
 have Z24204:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 24204%num Active Logic.eq_refl Logic.eq_refl.
 have Z24778:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 24778%num Active Logic.eq_refl Logic.eq_refl.
 have Z27167:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 27167%num Active Logic.eq_refl Logic.eq_refl.
 have Z27790:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 27790%num Active Logic.eq_refl Logic.eq_refl.
 have Z28347:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 28347%num Active Logic.eq_refl Logic.eq_refl.
 have Z28704:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 28704%num Active Logic.eq_refl Logic.eq_refl.
 have Z31377:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 31377%num Active Logic.eq_refl Logic.eq_refl.
 have Z31682:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 31682%num Active Logic.eq_refl Logic.eq_refl.
 have Z32041:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 32041%num Active Logic.eq_refl Logic.eq_refl.
 have Z32400:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 32400%num Active Logic.eq_refl Logic.eq_refl.
unfold ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_selected, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14715, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24298, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24872, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27261, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27884, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28443, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28442, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28800, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28799, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31117, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31116, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31469, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31778, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31777, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32137, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32136, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32480, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14714 in Selected.
 rewrite Z24204 Z24778 Z27167 Z27790 Z28347 Z28704 Active Z31377 Z31682 Z32041 Z32400 in Selected.
 have Aligned:is_zero(Store.acc 31123%num(L.lane_store view))=false.
 { case E:(is_zero(Store.acc 31123%num(L.lane_store view)))in Selected;first discriminate Selected. exact E. }
 have E15120:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)15120%num 9772%num 15122%num 15121%num true (OT.node64 view 15122%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 15121%num ltac:(cbn[OT.targets64 List.In];tauto))Checker
 (G.equation_at view 1557 15120%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (15122%num)) (@Eref VarOrder.T (15121%num))) Logic.eq_refl Logic.eq_refl).
 have E15122:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)15122%num 24204%num 24271%num 24270%num false (OT.node64 view 24271%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 24270%num ltac:(cbn[OT.targets64 List.In];tauto))Z24204
 (G.equation_at view 1556 15122%num (@Emux VarOrder.T (@Eref VarOrder.T (24204%num)) (@Eref VarOrder.T (24271%num)) (@Eref VarOrder.T (24270%num))) Logic.eq_refl Logic.eq_refl).
 have E24270:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)24270%num 24778%num 24845%num 24844%num false (OT.node64 view 24845%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 24844%num ltac:(cbn[OT.targets64 List.In];tauto))Z24778
 (G.equation_at view 1553 24270%num (@Emux VarOrder.T (@Eref VarOrder.T (24778%num)) (@Eref VarOrder.T (24845%num)) (@Eref VarOrder.T (24844%num))) Logic.eq_refl Logic.eq_refl).
 have E24844:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)24844%num 27167%num 27234%num 27233%num false (OT.node64 view 27234%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 27233%num ltac:(cbn[OT.targets64 List.In];tauto))Z27167
 (G.equation_at view 1550 24844%num (@Emux VarOrder.T (@Eref VarOrder.T (27167%num)) (@Eref VarOrder.T (27234%num)) (@Eref VarOrder.T (27233%num))) Logic.eq_refl Logic.eq_refl).
 have E27233:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)27233%num 27790%num 27857%num 27856%num false (OT.node64 view 27857%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 27856%num ltac:(cbn[OT.targets64 List.In];tauto))Z27790
 (G.equation_at view 1547 27233%num (@Emux VarOrder.T (@Eref VarOrder.T (27790%num)) (@Eref VarOrder.T (27857%num)) (@Eref VarOrder.T (27856%num))) Logic.eq_refl Logic.eq_refl).
 have E27856:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)27856%num 28347%num 28415%num 28414%num false (OT.node64 view 28415%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28414%num ltac:(cbn[OT.targets64 List.In];tauto))Z28347
 (G.equation_at view 1544 27856%num (@Emux VarOrder.T (@Eref VarOrder.T (28347%num)) (@Eref VarOrder.T (28415%num)) (@Eref VarOrder.T (28414%num))) Logic.eq_refl Logic.eq_refl).
 have E28414:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)28414%num 28704%num 28772%num 28771%num false (OT.node64 view 28772%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28771%num ltac:(cbn[OT.targets64 List.In];tauto))Z28704
 (G.equation_at view 1537 28414%num (@Emux VarOrder.T (@Eref VarOrder.T (28704%num)) (@Eref VarOrder.T (28772%num)) (@Eref VarOrder.T (28771%num))) Logic.eq_refl Logic.eq_refl).
 have E28771:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)28771%num 31021%num 31089%num 31088%num true (OT.node64 view 31089%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31088%num ltac:(cbn[OT.targets64 List.In];tauto))Active
 (G.equation_at view 1530 28771%num (@Emux VarOrder.T (@Eref VarOrder.T (31021%num)) (@Eref VarOrder.T (31089%num)) (@Eref VarOrder.T (31088%num))) Logic.eq_refl Logic.eq_refl).
 have E31089:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31089%num 31123%num 31157%num 31156%num true (OT.node64 view 31157%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31156%num ltac:(cbn[OT.targets64 List.In];tauto))Aligned
 (G.equation_at view 1529 31089%num (@Emux VarOrder.T (@Eref VarOrder.T (31123%num)) (@Eref VarOrder.T (31157%num)) (@Eref VarOrder.T (31156%num))) Logic.eq_refl Logic.eq_refl).
 have E31157:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)31157%num 31181%num 31183%num 31182%num false (OT.node64 view 31183%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 31182%num ltac:(cbn[OT.targets64 List.In];tauto))VMoff
 (G.equation_at view 1525 31157%num (@Emux VarOrder.T (@Eref VarOrder.T (31181%num)) (@Eref VarOrder.T (31183%num)) (@Eref VarOrder.T (31182%num))) Logic.eq_refl Logic.eq_refl).
 have N31372:=G.equation_at view 1398 31372%num (@Eref VarOrder.T (20102%num)) Logic.eq_refl Logic.eq_refl.
 have N31371:=G.equation_at view 1399 31371%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (31372%num)) (@Eref VarOrder.T (23896%num))) Logic.eq_refl Logic.eq_refl.
 have N31182:=G.equation_at view 1400 31182%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (31371%num))) Logic.eq_refl Logic.eq_refl.
 have TL:=OT.node64 view 31372%num ltac:(cbn[OT.targets64 List.In];tauto).
 have TR:=OT.node64 view 23896%num ltac:(cbn[OT.targets64 List.In];tauto).
 have SL:=typed_node_value_width choices phase[::](V.view_types view)(L.lane_store view)31372%num _ 64 N31372 TL.
 have SR:=typed_node_value_width choices phase[::](V.view_types view)(L.lane_store view)23896%num _ 64 (G.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) Logic.eq_refl Logic.eq_refl)TR.
 have Left:=F.reference choices phase[::](V.view_types view)(L.lane_store view)31372%num 20102%num (A.node64 view 20102%num ltac:(cbn[A.targets64 List.In];tauto))N31372.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](V.view_types view)(L.lane_store view)31371%num 31182%num 31372%num 23896%num N31371 N31182 TL TR SL SR.
 rewrite(ReferenceMemoryAddressPorts.ReferenceMemoryAddressPorts.load_port view) E15120 E15122 E24270 E24844 E27233 E27856 E28414 E28771 E31089 E31157 !P.fit_idempotent Sum Left !P.fit_idempotent.
 have ImmWidth:size(N.normal_i(Store.acc 14936%num(L.lane_store view)))= 64.
 { rewrite -N.normal_i_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50211 _). }
 by rewrite(ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.actual_pattern_lhu_immediate view Pattern Valid)(P.fit_at_width 64 _ ImmWidth).
Qed.
Theorem actual_lwu_virtual_address {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern 6(Store.acc 14936%num(L.lane_store view)) ->
 is_zero(Store.acc 8781%num(L.lane_store view))=false ->
 is_zero(Store.acc 28864%num(L.lane_store view))=true ->
 Store.acc 9139%num(L.lane_store view)=C.fit(Fuint 64)(LoFirrtl.addB_ext(C.fit(Fuint 64)(Store.acc 20102%num(L.lane_store view)))(C.fit(Fuint 64)(N.normal_i(Store.acc 14936%num(L.lane_store view))))).
Proof.
 move=>Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view. rewrite Valid in Character.
 have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Match:andB(low 32(Store.acc 14936%num(L.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_row by rewrite ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_mask ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_literal.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_row ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_member Match.
 change(Store.acc 28704%num(L.lane_store view)=[::true])in Class.
 have Active:is_zero(Store.acc 28704%num(L.lane_store view))=false by rewrite Class.
 have Z24204:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 24204%num Active Logic.eq_refl Logic.eq_refl.
 have Z24778:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 24778%num Active Logic.eq_refl Logic.eq_refl.
 have Z27167:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 27167%num Active Logic.eq_refl Logic.eq_refl.
 have Z27790:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 27790%num Active Logic.eq_refl Logic.eq_refl.
 have Z28347:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 28347%num Active Logic.eq_refl Logic.eq_refl.
 have Z31021:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 31021%num Active Logic.eq_refl Logic.eq_refl.
 have Z31377:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 31377%num Active Logic.eq_refl Logic.eq_refl.
 have Z31682:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 31682%num Active Logic.eq_refl Logic.eq_refl.
 have Z32041:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 32041%num Active Logic.eq_refl Logic.eq_refl.
 have Z32400:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 32400%num Active Logic.eq_refl Logic.eq_refl.
unfold ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_selected, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14715, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24298, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24872, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27261, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27884, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28443, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28442, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28800, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28799, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31117, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31116, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31469, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31778, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31777, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32137, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32136, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32480, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14714 in Selected.
 rewrite Z24204 Z24778 Z27167 Z27790 Z28347 Active Z31021 Z31377 Z31682 Z32041 Z32400 in Selected.
 have Aligned:is_zero(Store.acc 28806%num(L.lane_store view))=false.
 { case E:(is_zero(Store.acc 28806%num(L.lane_store view)))in Selected;first discriminate Selected. exact E. }
 have E15120:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)15120%num 9772%num 15122%num 15121%num true (OT.node64 view 15122%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 15121%num ltac:(cbn[OT.targets64 List.In];tauto))Checker
 (G.equation_at view 1557 15120%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (15122%num)) (@Eref VarOrder.T (15121%num))) Logic.eq_refl Logic.eq_refl).
 have E15122:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)15122%num 24204%num 24271%num 24270%num false (OT.node64 view 24271%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 24270%num ltac:(cbn[OT.targets64 List.In];tauto))Z24204
 (G.equation_at view 1556 15122%num (@Emux VarOrder.T (@Eref VarOrder.T (24204%num)) (@Eref VarOrder.T (24271%num)) (@Eref VarOrder.T (24270%num))) Logic.eq_refl Logic.eq_refl).
 have E24270:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)24270%num 24778%num 24845%num 24844%num false (OT.node64 view 24845%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 24844%num ltac:(cbn[OT.targets64 List.In];tauto))Z24778
 (G.equation_at view 1553 24270%num (@Emux VarOrder.T (@Eref VarOrder.T (24778%num)) (@Eref VarOrder.T (24845%num)) (@Eref VarOrder.T (24844%num))) Logic.eq_refl Logic.eq_refl).
 have E24844:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)24844%num 27167%num 27234%num 27233%num false (OT.node64 view 27234%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 27233%num ltac:(cbn[OT.targets64 List.In];tauto))Z27167
 (G.equation_at view 1550 24844%num (@Emux VarOrder.T (@Eref VarOrder.T (27167%num)) (@Eref VarOrder.T (27234%num)) (@Eref VarOrder.T (27233%num))) Logic.eq_refl Logic.eq_refl).
 have E27233:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)27233%num 27790%num 27857%num 27856%num false (OT.node64 view 27857%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 27856%num ltac:(cbn[OT.targets64 List.In];tauto))Z27790
 (G.equation_at view 1547 27233%num (@Emux VarOrder.T (@Eref VarOrder.T (27790%num)) (@Eref VarOrder.T (27857%num)) (@Eref VarOrder.T (27856%num))) Logic.eq_refl Logic.eq_refl).
 have E27856:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)27856%num 28347%num 28415%num 28414%num false (OT.node64 view 28415%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28414%num ltac:(cbn[OT.targets64 List.In];tauto))Z28347
 (G.equation_at view 1544 27856%num (@Emux VarOrder.T (@Eref VarOrder.T (28347%num)) (@Eref VarOrder.T (28415%num)) (@Eref VarOrder.T (28414%num))) Logic.eq_refl Logic.eq_refl).
 have E28414:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)28414%num 28704%num 28772%num 28771%num true (OT.node64 view 28772%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28771%num ltac:(cbn[OT.targets64 List.In];tauto))Active
 (G.equation_at view 1537 28414%num (@Emux VarOrder.T (@Eref VarOrder.T (28704%num)) (@Eref VarOrder.T (28772%num)) (@Eref VarOrder.T (28771%num))) Logic.eq_refl Logic.eq_refl).
 have E28772:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)28772%num 28806%num 28840%num 28839%num true (OT.node64 view 28840%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28839%num ltac:(cbn[OT.targets64 List.In];tauto))Aligned
 (G.equation_at view 1536 28772%num (@Emux VarOrder.T (@Eref VarOrder.T (28806%num)) (@Eref VarOrder.T (28840%num)) (@Eref VarOrder.T (28839%num))) Logic.eq_refl Logic.eq_refl).
 have E28840:=F.mux64 choices phase[::](V.view_types view)(L.lane_store view)28840%num 28864%num 28866%num 28865%num false (OT.node64 view 28866%num ltac:(cbn[OT.targets64 List.In];tauto))(OT.node64 view 28865%num ltac:(cbn[OT.targets64 List.In];tauto))VMoff
 (G.equation_at view 1532 28840%num (@Emux VarOrder.T (@Eref VarOrder.T (28864%num)) (@Eref VarOrder.T (28866%num)) (@Eref VarOrder.T (28865%num))) Logic.eq_refl Logic.eq_refl).
 have N29055:=G.equation_at view 1376 29055%num (@Eref VarOrder.T (20102%num)) Logic.eq_refl Logic.eq_refl.
 have N29054:=G.equation_at view 1377 29054%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (29055%num)) (@Eref VarOrder.T (23896%num))) Logic.eq_refl Logic.eq_refl.
 have N28865:=G.equation_at view 1378 28865%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (29054%num))) Logic.eq_refl Logic.eq_refl.
 have TL:=OT.node64 view 29055%num ltac:(cbn[OT.targets64 List.In];tauto).
 have TR:=OT.node64 view 23896%num ltac:(cbn[OT.targets64 List.In];tauto).
 have SL:=typed_node_value_width choices phase[::](V.view_types view)(L.lane_store view)29055%num _ 64 N29055 TL.
 have SR:=typed_node_value_width choices phase[::](V.view_types view)(L.lane_store view)23896%num _ 64 (G.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) Logic.eq_refl Logic.eq_refl)TR.
 have Left:=F.reference choices phase[::](V.view_types view)(L.lane_store view)29055%num 20102%num (A.node64 view 20102%num ltac:(cbn[A.targets64 List.In];tauto))N29055.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](V.view_types view)(L.lane_store view)29054%num 28865%num 29055%num 23896%num N29054 N28865 TL TR SL SR.
 rewrite(ReferenceMemoryAddressPorts.ReferenceMemoryAddressPorts.load_port view) E15120 E15122 E24270 E24844 E27233 E27856 E28414 E28772 E28840 !P.fit_idempotent Sum Left !P.fit_idempotent.
 have ImmWidth:size(N.normal_i(Store.acc 14936%num(L.lane_store view)))= 64.
 { rewrite -N.normal_i_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50211 _). }
 by rewrite(ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.actual_pattern_lwu_immediate view Pattern Valid)(P.fit_at_width 64 _ ImmWidth).
Qed.
Definition vm_gate(fun3:nat):VarOrder.T:=nth 28508%num[::32547%num;32204%num;31845%num;28508%num;31485%num;31181%num;28864%num]fun3.
Theorem actual_ordinary_virtual_address {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)fun3:
 fun3<7 ->MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern fun3(Store.acc 14936%num(L.lane_store view)) ->
 is_zero(Store.acc 8781%num(L.lane_store view))=false ->is_zero(Store.acc(vm_gate fun3)(L.lane_store view))=true ->
 Store.acc 9139%num(L.lane_store view)=C.fit(Fuint 64)(LoFirrtl.addB_ext(C.fit(Fuint 64)(Store.acc 20102%num(L.lane_store view)))(C.fit(Fuint 64)(N.normal_i(Store.acc 14936%num(L.lane_store view))))).
Proof.
 case:fun3=>[|[|[|[|[|[|[|fun3]]]]]]];move=>Bound Pattern Valid VMoff.
 - exact(actual_lb_virtual_address view Pattern Valid VMoff).
 - exact(actual_lh_virtual_address view Pattern Valid VMoff).
 - exact(actual_lw_virtual_address view Pattern Valid VMoff).
 - exact(ReferenceMemoryLD.ReferenceMemoryLD.actual_ld_virtual_address view Pattern Valid VMoff).
 - exact(actual_lbu_virtual_address view Pattern Valid VMoff).
 - exact(actual_lhu_virtual_address view Pattern Valid VMoff).
 - exact(actual_lwu_virtual_address view Pattern Valid VMoff).
 - by rewrite !ltnS ltn0 in Bound.
Qed.
Print Assumptions actual_ordinary_virtual_address.
End ReferenceMemoryOrdinaryLoadsAddress.
