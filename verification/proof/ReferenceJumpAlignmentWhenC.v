From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics.
Module ReferenceJumpAlignmentWhenC.




Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem jalr_when_C:extract 2 2(Store.acc 14662%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true] ->
 extract 0 0(Store.acc 36124%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false] ->Store.acc 32968%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>CBit Aligned.
 have N36133:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,63)36133%num _ Logic.eq_refl Logic.eq_refl.
 have[T36133 V36133]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36133 Logic.eq_refl.
 change(TE.vtyp 36133%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36133.
 change(Store.acc 36133%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 2 2(Store.acc 14662%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V36133.
 rewrite CBit in V36133.
 have N36132:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,64)36132%num _ Logic.eq_refl Logic.eq_refl.
 have[T36132 V36132]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36132 Logic.eq_refl.
 change(TE.vtyp 36132%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36132.
 rewrite value_binary in V36132. cbn[LoFirrtl.type_of_fexpr]in V36132.
 rewrite T36133 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36133 in V36132.
 change(Store.acc 36132%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36132.
 have N36125:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,65)36125%num _ Logic.eq_refl Logic.eq_refl.
 have[T36125 V36125]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36125 Logic.eq_refl.
 change(TE.vtyp 36125%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2)in T36125.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V36125. cbn[LoFirrtl.type_of_fexpr]in V36125.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36132 in V36125.
 change(Store.acc 36125%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;false])in V36125.
 have N36117:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,66)36117%num _ Logic.eq_refl Logic.eq_refl.
 have[T36117 V36117]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36117 Logic.eq_refl.
 change(TE.vtyp 36117%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36117.
 rewrite value_binary in V36117. cbn[LoFirrtl.type_of_fexpr]in V36117.
 rewrite T36125 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36125 in V36117.
 change(Store.acc 36117%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in V36117.
 have N36120:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,74)36120%num _ Logic.eq_refl Logic.eq_refl.
 have[T36120 V36120]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36120 Logic.eq_refl.
 change(TE.vtyp 36120%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36120.
 rewrite value_binary in V36120. cbn[LoFirrtl.type_of_fexpr]in V36120.
 rewrite T36125 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36125 in V36120.
 change(Store.acc 36120%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in V36120.
 have N36122:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,77)36122%num _ Logic.eq_refl Logic.eq_refl.
 have[T36122 V36122]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36122 Logic.eq_refl.
 change(TE.vtyp 36122%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36122.
 rewrite value_binary in V36122. cbn[LoFirrtl.type_of_fexpr]in V36122.
 rewrite T36125 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36125 in V36122.
 change(Store.acc 36122%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36122.
 have N36123:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,78)36123%num _ Logic.eq_refl Logic.eq_refl.
 have[T36123 V36123]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36123 Logic.eq_refl.
 change(TE.vtyp 36123%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36123.
 change(Store.acc 36123%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(Store.acc 36124%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V36123.
 rewrite Aligned in V36123.
 have N36121:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,79)36121%num _ Logic.eq_refl Logic.eq_refl.
 have[T36121 V36121]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36121 Logic.eq_refl.
 change(TE.vtyp 36121%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36121.
 rewrite value_binary in V36121. cbn[LoFirrtl.type_of_fexpr]in V36121.
 rewrite T36123 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36123 in V36121.
 change(Store.acc 36121%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36121.
 have N36118:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,80)36118%num _ Logic.eq_refl Logic.eq_refl.
 have[T36118 V36118]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36118 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T36118. rewrite T36121 in T36118.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V36118. cbn[LoFirrtl.type_of_fexpr]in V36118.
 rewrite T36121 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36122 in V36118.
 change(Store.acc 36118%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(zext 0(Store.acc 36121%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V36118.
 rewrite zext0 V36121 in V36118.
 change(Store.acc 36118%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36118.
 have N36119:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,76)36119%num _ Logic.eq_refl Logic.eq_refl.
 have[T36119 V36119]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36119 Logic.eq_refl.
 change(TE.vtyp 36119%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36119.
 have N36115:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,81)36115%num _ Logic.eq_refl Logic.eq_refl.
 have[T36115 V36115]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36115 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T36115. rewrite T36119 T36118 in T36115.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V36115. cbn[LoFirrtl.type_of_fexpr]in V36115.
 rewrite T36119 T36118 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V36120 V36118 in V36115.
 change(Store.acc 36115%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36115.
 have N36116:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,73)36116%num _ Logic.eq_refl Logic.eq_refl.
 have[T36116 V36116]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36116 Logic.eq_refl.
 change(TE.vtyp 36116%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36116.
 have N32968:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,82)32968%num _ Logic.eq_refl Logic.eq_refl.
 have[T32968 V32968]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N32968 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T32968. rewrite T36116 T36115 in T32968.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V32968. cbn[LoFirrtl.type_of_fexpr]in V32968.
 rewrite T36116 T36115 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V36117 V36115 in V32968.
 change(Store.acc 32968%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V32968.
 exact V32968.
Qed.
Theorem jal_when_C:extract 2 2(Store.acc 14662%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true] ->
 extract 0 0(Store.acc 36108%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false] ->Store.acc 33088%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>CBit Aligned.
 have N36114:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,83)36114%num _ Logic.eq_refl Logic.eq_refl.
 have[T36114 V36114]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36114 Logic.eq_refl.
 change(TE.vtyp 36114%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36114.
 change(Store.acc 36114%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 2 2(Store.acc 14662%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V36114.
 rewrite CBit in V36114.
 have N36113:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,84)36113%num _ Logic.eq_refl Logic.eq_refl.
 have[T36113 V36113]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36113 Logic.eq_refl.
 change(TE.vtyp 36113%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36113.
 rewrite value_binary in V36113. cbn[LoFirrtl.type_of_fexpr]in V36113.
 rewrite T36114 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36114 in V36113.
 change(Store.acc 36113%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36113.
 have N36109:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,85)36109%num _ Logic.eq_refl Logic.eq_refl.
 have[T36109 V36109]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36109 Logic.eq_refl.
 change(TE.vtyp 36109%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2)in T36109.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V36109. cbn[LoFirrtl.type_of_fexpr]in V36109.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36113 in V36109.
 change(Store.acc 36109%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;false])in V36109.
 have N36101:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,86)36101%num _ Logic.eq_refl Logic.eq_refl.
 have[T36101 V36101]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36101 Logic.eq_refl.
 change(TE.vtyp 36101%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36101.
 rewrite value_binary in V36101. cbn[LoFirrtl.type_of_fexpr]in V36101.
 rewrite T36109 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36109 in V36101.
 change(Store.acc 36101%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in V36101.
 have N36104:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,91)36104%num _ Logic.eq_refl Logic.eq_refl.
 have[T36104 V36104]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36104 Logic.eq_refl.
 change(TE.vtyp 36104%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36104.
 rewrite value_binary in V36104. cbn[LoFirrtl.type_of_fexpr]in V36104.
 rewrite T36109 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36109 in V36104.
 change(Store.acc 36104%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in V36104.
 have N36106:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,94)36106%num _ Logic.eq_refl Logic.eq_refl.
 have[T36106 V36106]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36106 Logic.eq_refl.
 change(TE.vtyp 36106%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36106.
 rewrite value_binary in V36106. cbn[LoFirrtl.type_of_fexpr]in V36106.
 rewrite T36109 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36109 in V36106.
 change(Store.acc 36106%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36106.
 have N36107:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,95)36107%num _ Logic.eq_refl Logic.eq_refl.
 have[T36107 V36107]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36107 Logic.eq_refl.
 change(TE.vtyp 36107%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36107.
 change(Store.acc 36107%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(Store.acc 36108%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V36107.
 rewrite Aligned in V36107.
 have N36105:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,96)36105%num _ Logic.eq_refl Logic.eq_refl.
 have[T36105 V36105]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36105 Logic.eq_refl.
 change(TE.vtyp 36105%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36105.
 rewrite value_binary in V36105. cbn[LoFirrtl.type_of_fexpr]in V36105.
 rewrite T36107 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36107 in V36105.
 change(Store.acc 36105%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36105.
 have N36102:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,97)36102%num _ Logic.eq_refl Logic.eq_refl.
 have[T36102 V36102]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36102 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T36102. rewrite T36105 in T36102.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V36102. cbn[LoFirrtl.type_of_fexpr]in V36102.
 rewrite T36105 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V36106 in V36102.
 change(Store.acc 36102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(zext 0(Store.acc 36105%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V36102.
 rewrite zext0 V36105 in V36102.
 change(Store.acc 36102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36102.
 have N36103:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,93)36103%num _ Logic.eq_refl Logic.eq_refl.
 have[T36103 V36103]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36103 Logic.eq_refl.
 change(TE.vtyp 36103%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36103.
 have N36099:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,98)36099%num _ Logic.eq_refl Logic.eq_refl.
 have[T36099 V36099]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36099 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T36099. rewrite T36103 T36102 in T36099.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V36099. cbn[LoFirrtl.type_of_fexpr]in V36099.
 rewrite T36103 T36102 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V36104 V36102 in V36099.
 change(Store.acc 36099%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36099.
 have N36100:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,90)36100%num _ Logic.eq_refl Logic.eq_refl.
 have[T36100 V36100]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N36100 Logic.eq_refl.
 change(TE.vtyp 36100%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T36100.
 have N33088:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,99)33088%num _ Logic.eq_refl Logic.eq_refl.
 have[T33088 V33088]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N33088 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T33088. rewrite T36100 T36099 in T33088.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V33088. cbn[LoFirrtl.type_of_fexpr]in V33088.
 rewrite T36100 T36099 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V36101 V36099 in V33088.
 change(Store.acc 33088%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V33088.
 exact V33088.
Qed.
End Actual.
Print Assumptions jalr_when_C.
End ReferenceJumpAlignmentWhenC.
