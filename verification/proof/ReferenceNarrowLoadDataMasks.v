From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require ReferenceNarrowLoadDataShape ReferenceNarrowLoadDataTypes ReferenceNarrowLoadDataBindings DecoderMaskProjection.
Module ReferenceNarrowLoadDataMasks.
Module D:=ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.
Module T:=ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.
Module B:=ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.
Module G:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module N:=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.
Module LD:=ReferenceLDDataShape.ReferenceLDDataShape.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Let store:=A.lane_store view.
Theorem actual_mask k:Store.acc(D.maskid k)store=ones(D.width k)++zeros(64-D.width k).
Proof.
 destruct k.
 - have NN32735:=D.equation view 32735%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32735]:=P.node_legacy choices phase[::]_ _ _ _ NN32735 erefl.
   change(Store.acc 32735%num store=[::true])in V32735.
   have NN32733:=D.equation view 32733%num (@Emux VarOrder.T (@Eref VarOrder.T (32735%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32733]:=P.node_legacy choices phase[::]_ _ _ _ NN32733 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V32733. cbn[LoFirrtl.type_of_fexpr]in V32733.
   rewrite ?V32735 in V32733.
   change(Store.acc 32733%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32733.
   have NN32734:=D.equation view 32734%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32734]:=P.node_legacy choices phase[::]_ _ _ _ NN32734 erefl.
   change(Store.acc 32734%num store=[::false])in V32734.
   have NN32731:=D.equation view 32731%num (@Emux VarOrder.T (@Eref VarOrder.T (32734%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (32733%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32731]:=P.node_legacy choices phase[::]_ _ _ _ NN32731 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V32731. cbn[LoFirrtl.type_of_fexpr]in V32731.
   rewrite(T.node64 view 32733%num ltac:(cbn[T.targets64 List.In];tauto))in V32731.
   rewrite ?V32734 in V32731.
   rewrite ?V32733 in V32731.
   change(Store.acc 32731%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32731.
   have NN32732:=D.equation view 32732%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32732]:=P.node_legacy choices phase[::]_ _ _ _ NN32732 erefl.
   change(Store.acc 32732%num store=[::false])in V32732.
   have NN32729:=D.equation view 32729%num (@Emux VarOrder.T (@Eref VarOrder.T (32732%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (32731%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32729]:=P.node_legacy choices phase[::]_ _ _ _ NN32729 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V32729. cbn[LoFirrtl.type_of_fexpr]in V32729.
   rewrite(T.node64 view 32731%num ltac:(cbn[T.targets64 List.In];tauto))in V32729.
   rewrite ?V32732 in V32729.
   rewrite ?V32731 in V32729.
   change(Store.acc 32729%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32729.
   have NN32730:=D.equation view 32730%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32730]:=P.node_legacy choices phase[::]_ _ _ _ NN32730 erefl.
   change(Store.acc 32730%num store=[::false])in V32730.
   have NN32543:=D.equation view 32543%num (@Emux VarOrder.T (@Eref VarOrder.T (32730%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (32729%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32543]:=P.node_legacy choices phase[::]_ _ _ _ NN32543 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V32543. cbn[LoFirrtl.type_of_fexpr]in V32543.
   rewrite(T.node64 view 32729%num ltac:(cbn[T.targets64 List.In];tauto))in V32543.
   rewrite ?V32730 in V32543.
   rewrite ?V32729 in V32543.
   change(Store.acc 32543%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32543.
   exact V32543.
 - have NN32392:=D.equation view 32392%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32392]:=P.node_legacy choices phase[::]_ _ _ _ NN32392 erefl.
   change(Store.acc 32392%num store=[::false])in V32392.
   have NN32390:=D.equation view 32390%num (@Emux VarOrder.T (@Eref VarOrder.T (32392%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32390]:=P.node_legacy choices phase[::]_ _ _ _ NN32390 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V32390. cbn[LoFirrtl.type_of_fexpr]in V32390.
   rewrite ?V32392 in V32390.
   change(Store.acc 32390%num store=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32390.
   have NN32391:=D.equation view 32391%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32391]:=P.node_legacy choices phase[::]_ _ _ _ NN32391 erefl.
   change(Store.acc 32391%num store=[::true])in V32391.
   have NN32388:=D.equation view 32388%num (@Emux VarOrder.T (@Eref VarOrder.T (32391%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (32390%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32388]:=P.node_legacy choices phase[::]_ _ _ _ NN32388 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V32388. cbn[LoFirrtl.type_of_fexpr]in V32388.
   rewrite(T.node64 view 32390%num ltac:(cbn[T.targets64 List.In];tauto))in V32388.
   rewrite ?V32391 in V32388.
   rewrite ?V32390 in V32388.
   change(Store.acc 32388%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32388.
   have NN32389:=D.equation view 32389%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32389]:=P.node_legacy choices phase[::]_ _ _ _ NN32389 erefl.
   change(Store.acc 32389%num store=[::false])in V32389.
   have NN32386:=D.equation view 32386%num (@Emux VarOrder.T (@Eref VarOrder.T (32389%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (32388%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32386]:=P.node_legacy choices phase[::]_ _ _ _ NN32386 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V32386. cbn[LoFirrtl.type_of_fexpr]in V32386.
   rewrite(T.node64 view 32388%num ltac:(cbn[T.targets64 List.In];tauto))in V32386.
   rewrite ?V32389 in V32386.
   rewrite ?V32388 in V32386.
   change(Store.acc 32386%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32386.
   have NN32387:=D.equation view 32387%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32387]:=P.node_legacy choices phase[::]_ _ _ _ NN32387 erefl.
   change(Store.acc 32387%num store=[::false])in V32387.
   have NN32200:=D.equation view 32200%num (@Emux VarOrder.T (@Eref VarOrder.T (32387%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (32386%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32200]:=P.node_legacy choices phase[::]_ _ _ _ NN32200 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V32200. cbn[LoFirrtl.type_of_fexpr]in V32200.
   rewrite(T.node64 view 32386%num ltac:(cbn[T.targets64 List.In];tauto))in V32200.
   rewrite ?V32387 in V32200.
   rewrite ?V32386 in V32200.
   change(Store.acc 32200%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32200.
   exact V32200.
 - have NN32033:=D.equation view 32033%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32033]:=P.node_legacy choices phase[::]_ _ _ _ NN32033 erefl.
   change(Store.acc 32033%num store=[::false])in V32033.
   have NN32031:=D.equation view 32031%num (@Emux VarOrder.T (@Eref VarOrder.T (32033%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32031]:=P.node_legacy choices phase[::]_ _ _ _ NN32031 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V32031. cbn[LoFirrtl.type_of_fexpr]in V32031.
   rewrite ?V32033 in V32031.
   change(Store.acc 32031%num store=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32031.
   have NN32032:=D.equation view 32032%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32032]:=P.node_legacy choices phase[::]_ _ _ _ NN32032 erefl.
   change(Store.acc 32032%num store=[::false])in V32032.
   have NN32029:=D.equation view 32029%num (@Emux VarOrder.T (@Eref VarOrder.T (32032%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (32031%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32029]:=P.node_legacy choices phase[::]_ _ _ _ NN32029 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V32029. cbn[LoFirrtl.type_of_fexpr]in V32029.
   rewrite(T.node64 view 32031%num ltac:(cbn[T.targets64 List.In];tauto))in V32029.
   rewrite ?V32032 in V32029.
   rewrite ?V32031 in V32029.
   change(Store.acc 32029%num store=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32029.
   have NN32030:=D.equation view 32030%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32030]:=P.node_legacy choices phase[::]_ _ _ _ NN32030 erefl.
   change(Store.acc 32030%num store=[::true])in V32030.
   have NN32027:=D.equation view 32027%num (@Emux VarOrder.T (@Eref VarOrder.T (32030%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (32029%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32027]:=P.node_legacy choices phase[::]_ _ _ _ NN32027 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V32027. cbn[LoFirrtl.type_of_fexpr]in V32027.
   rewrite(T.node64 view 32029%num ltac:(cbn[T.targets64 List.In];tauto))in V32027.
   rewrite ?V32030 in V32027.
   rewrite ?V32029 in V32027.
   change(Store.acc 32027%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32027.
   have NN32028:=D.equation view 32028%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V32028]:=P.node_legacy choices phase[::]_ _ _ _ NN32028 erefl.
   change(Store.acc 32028%num store=[::false])in V32028.
   have NN31841:=D.equation view 31841%num (@Emux VarOrder.T (@Eref VarOrder.T (32028%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (32027%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31841]:=P.node_legacy choices phase[::]_ _ _ _ NN31841 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V31841. cbn[LoFirrtl.type_of_fexpr]in V31841.
   rewrite(T.node64 view 32027%num ltac:(cbn[T.targets64 List.In];tauto))in V31841.
   rewrite ?V32028 in V31841.
   rewrite ?V32027 in V31841.
   change(Store.acc 31841%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31841.
   exact V31841.
 - have NN31673:=D.equation view 31673%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31673]:=P.node_legacy choices phase[::]_ _ _ _ NN31673 erefl.
   change(Store.acc 31673%num store=[::true])in V31673.
   have NN31671:=D.equation view 31671%num (@Emux VarOrder.T (@Eref VarOrder.T (31673%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31671]:=P.node_legacy choices phase[::]_ _ _ _ NN31671 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V31671. cbn[LoFirrtl.type_of_fexpr]in V31671.
   rewrite ?V31673 in V31671.
   change(Store.acc 31671%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31671.
   have NN31672:=D.equation view 31672%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31672]:=P.node_legacy choices phase[::]_ _ _ _ NN31672 erefl.
   change(Store.acc 31672%num store=[::false])in V31672.
   have NN31669:=D.equation view 31669%num (@Emux VarOrder.T (@Eref VarOrder.T (31672%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (31671%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31669]:=P.node_legacy choices phase[::]_ _ _ _ NN31669 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V31669. cbn[LoFirrtl.type_of_fexpr]in V31669.
   rewrite(T.node64 view 31671%num ltac:(cbn[T.targets64 List.In];tauto))in V31669.
   rewrite ?V31672 in V31669.
   rewrite ?V31671 in V31669.
   change(Store.acc 31669%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31669.
   have NN31670:=D.equation view 31670%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31670]:=P.node_legacy choices phase[::]_ _ _ _ NN31670 erefl.
   change(Store.acc 31670%num store=[::false])in V31670.
   have NN31667:=D.equation view 31667%num (@Emux VarOrder.T (@Eref VarOrder.T (31670%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (31669%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31667]:=P.node_legacy choices phase[::]_ _ _ _ NN31667 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V31667. cbn[LoFirrtl.type_of_fexpr]in V31667.
   rewrite(T.node64 view 31669%num ltac:(cbn[T.targets64 List.In];tauto))in V31667.
   rewrite ?V31670 in V31667.
   rewrite ?V31669 in V31667.
   change(Store.acc 31667%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31667.
   have NN31668:=D.equation view 31668%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31668]:=P.node_legacy choices phase[::]_ _ _ _ NN31668 erefl.
   change(Store.acc 31668%num store=[::false])in V31668.
   have NN31480:=D.equation view 31480%num (@Emux VarOrder.T (@Eref VarOrder.T (31668%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (31667%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31480]:=P.node_legacy choices phase[::]_ _ _ _ NN31480 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V31480. cbn[LoFirrtl.type_of_fexpr]in V31480.
   rewrite(T.node64 view 31667%num ltac:(cbn[T.targets64 List.In];tauto))in V31480.
   rewrite ?V31668 in V31480.
   rewrite ?V31667 in V31480.
   change(Store.acc 31480%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31480.
   exact V31480.
 - have NN31369:=D.equation view 31369%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31369]:=P.node_legacy choices phase[::]_ _ _ _ NN31369 erefl.
   change(Store.acc 31369%num store=[::false])in V31369.
   have NN31367:=D.equation view 31367%num (@Emux VarOrder.T (@Eref VarOrder.T (31369%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31367]:=P.node_legacy choices phase[::]_ _ _ _ NN31367 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V31367. cbn[LoFirrtl.type_of_fexpr]in V31367.
   rewrite ?V31369 in V31367.
   change(Store.acc 31367%num store=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31367.
   have NN31368:=D.equation view 31368%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31368]:=P.node_legacy choices phase[::]_ _ _ _ NN31368 erefl.
   change(Store.acc 31368%num store=[::true])in V31368.
   have NN31365:=D.equation view 31365%num (@Emux VarOrder.T (@Eref VarOrder.T (31368%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (31367%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31365]:=P.node_legacy choices phase[::]_ _ _ _ NN31365 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V31365. cbn[LoFirrtl.type_of_fexpr]in V31365.
   rewrite(T.node64 view 31367%num ltac:(cbn[T.targets64 List.In];tauto))in V31365.
   rewrite ?V31368 in V31365.
   rewrite ?V31367 in V31365.
   change(Store.acc 31365%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31365.
   have NN31366:=D.equation view 31366%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31366]:=P.node_legacy choices phase[::]_ _ _ _ NN31366 erefl.
   change(Store.acc 31366%num store=[::false])in V31366.
   have NN31363:=D.equation view 31363%num (@Emux VarOrder.T (@Eref VarOrder.T (31366%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (31365%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31363]:=P.node_legacy choices phase[::]_ _ _ _ NN31363 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V31363. cbn[LoFirrtl.type_of_fexpr]in V31363.
   rewrite(T.node64 view 31365%num ltac:(cbn[T.targets64 List.In];tauto))in V31363.
   rewrite ?V31366 in V31363.
   rewrite ?V31365 in V31363.
   change(Store.acc 31363%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31363.
   have NN31364:=D.equation view 31364%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31364]:=P.node_legacy choices phase[::]_ _ _ _ NN31364 erefl.
   change(Store.acc 31364%num store=[::false])in V31364.
   have NN31177:=D.equation view 31177%num (@Emux VarOrder.T (@Eref VarOrder.T (31364%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (31363%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V31177]:=P.node_legacy choices phase[::]_ _ _ _ NN31177 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V31177. cbn[LoFirrtl.type_of_fexpr]in V31177.
   rewrite(T.node64 view 31363%num ltac:(cbn[T.targets64 List.In];tauto))in V31177.
   rewrite ?V31364 in V31177.
   rewrite ?V31363 in V31177.
   change(Store.acc 31177%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31177.
   exact V31177.
 - have NN29052:=D.equation view 29052%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V29052]:=P.node_legacy choices phase[::]_ _ _ _ NN29052 erefl.
   change(Store.acc 29052%num store=[::false])in V29052.
   have NN29050:=D.equation view 29050%num (@Emux VarOrder.T (@Eref VarOrder.T (29052%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V29050]:=P.node_legacy choices phase[::]_ _ _ _ NN29050 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V29050. cbn[LoFirrtl.type_of_fexpr]in V29050.
   rewrite ?V29052 in V29050.
   change(Store.acc 29050%num store=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V29050.
   have NN29051:=D.equation view 29051%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V29051]:=P.node_legacy choices phase[::]_ _ _ _ NN29051 erefl.
   change(Store.acc 29051%num store=[::false])in V29051.
   have NN29048:=D.equation view 29048%num (@Emux VarOrder.T (@Eref VarOrder.T (29051%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (29050%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V29048]:=P.node_legacy choices phase[::]_ _ _ _ NN29048 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V29048. cbn[LoFirrtl.type_of_fexpr]in V29048.
   rewrite(T.node64 view 29050%num ltac:(cbn[T.targets64 List.In];tauto))in V29048.
   rewrite ?V29051 in V29048.
   rewrite ?V29050 in V29048.
   change(Store.acc 29048%num store=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V29048.
   have NN29049:=D.equation view 29049%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V29049]:=P.node_legacy choices phase[::]_ _ _ _ NN29049 erefl.
   change(Store.acc 29049%num store=[::true])in V29049.
   have NN29046:=D.equation view 29046%num (@Emux VarOrder.T (@Eref VarOrder.T (29049%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (29048%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V29046]:=P.node_legacy choices phase[::]_ _ _ _ NN29046 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V29046. cbn[LoFirrtl.type_of_fexpr]in V29046.
   rewrite(T.node64 view 29048%num ltac:(cbn[T.targets64 List.In];tauto))in V29046.
   rewrite ?V29049 in V29046.
   rewrite ?V29048 in V29046.
   change(Store.acc 29046%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V29046.
   have NN29047:=D.equation view 29047%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[B.statements List.In];tauto).
   have[_ V29047]:=P.node_legacy choices phase[::]_ _ _ _ NN29047 erefl.
   change(Store.acc 29047%num store=[::false])in V29047.
   have NN28860:=D.equation view 28860%num (@Emux VarOrder.T (@Eref VarOrder.T (29047%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (29046%num))) ltac:(cbn[B.statements List.In];tauto).
   have[_ V28860]:=P.node_legacy choices phase[::]_ _ _ _ NN28860 erefl.
   rewrite P.value_mux !P.value_ref !P.value_literal in V28860. cbn[LoFirrtl.type_of_fexpr]in V28860.
   rewrite(T.node64 view 29046%num ltac:(cbn[T.targets64 List.In];tauto))in V28860.
   rewrite ?V29047 in V28860.
   rewrite ?V29046 in V28860.
   change(Store.acc 28860%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V28860.
   exact V28860.
Qed.
Lemma calculate_mask k word:
 N.calculate k(andB word(ones(D.width k)++zeros(64-D.width k)))=N.calculate k word.
Proof.
 destruct k;unfold N.calculate,D.width.
 - rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   change(sext 56(andB(low 8 word)(ones 8))=sext 56(low 8 word)).
   have Keep:=andB1(low 8 word). rewrite size_low in Keep. by rewrite Keep.
 - rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   change(sext 48(andB(low 16 word)(ones 16))=sext 48(low 16 word)).
   have Keep:=andB1(low 16 word). rewrite size_low in Keep. by rewrite Keep.
 - rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   change(sext 32(andB(low 32 word)(ones 32))=sext 32(low 32 word)).
   have Keep:=andB1(low 32 word). rewrite size_low in Keep. by rewrite Keep.
 - rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   change(zext 56(andB(low 8 word)(ones 8))=zext 56(low 8 word)).
   have Keep:=andB1(low 8 word). rewrite size_low in Keep. by rewrite Keep.
 - rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   change(zext 48(andB(low 16 word)(ones 16))=zext 48(low 16 word)).
   have Keep:=andB1(low 16 word). rewrite size_low in Keep. by rewrite Keep.
 - rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   change(zext 32(andB(low 32 word)(ones 32))=zext 32(low 32 word)).
   have Keep:=andB1(low 32 word). rewrite size_low in Keep. by rewrite Keep.
Qed.
Theorem actual_response_leaf k:
 Store.acc(D.leaf k)store=N.calculate k(LD.read_shift(Store.acc(D.address k)store)(Store.acc 24316%num store)).
Proof. by rewrite(D.actual_masked_response_leaf view k)(actual_mask k)calculate_mask. Qed.
End Actual.
Print Assumptions actual_response_leaf.
End ReferenceNarrowLoadDataMasks.
