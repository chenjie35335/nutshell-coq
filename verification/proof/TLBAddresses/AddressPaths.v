From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutProof Require ActualRegisterLane.
From NutProof Require IMReferenceMemoryVMZero.
From NutTLBAddresses Require AddressBindings AddressGates AddressCone.
Module AddressPaths.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending Store.acc TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation st := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation nodes := (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view).
Lemma path0: Store.acc 14638%num st=zeros 64 ->
 is_zero(Store.acc 14701%num st)=true.
Proof.
 move=>Root.
 have First:=AddressGates.AddressGates.actual_all_vm_off view Root.
 have Last:=IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.actual_all_vm_off view Root.
 have[_ V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ (nodes 14700%num (@Econst VarOrder.T (Fuint 1) [:: false]) (AddressBindings.AddressBindings.statement_by_index 4 Logic.eq_refl)) Logic.eq_refl.
 have Z14700:is_zero(Store.acc 14700%num st)=true by rewrite V;reflexivity.
 have Z32527:is_zero(Store.acc 32527%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32527%num 32547%num 32556%num 14700%num _ (nodes 32527%num (@Emux VarOrder.T (@Eref VarOrder.T (32547%num)) (@Eref VarOrder.T (32556%num)) (@Eref VarOrder.T (14700%num))) (AddressBindings.AddressBindings.statement_by_index 51 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 32547%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z14700. }
 have Z32473:is_zero(Store.acc 32473%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32473%num 32486%num 32527%num 14700%num _ (nodes 32473%num (@Emux VarOrder.T (@Eref VarOrder.T (32486%num)) (@Eref VarOrder.T (32527%num)) (@Eref VarOrder.T (14700%num))) (AddressBindings.AddressBindings.statement_by_index 50 Logic.eq_refl))).
   case:(is_zero(Store.acc 32486%num st));[exact Z14700|exact Z32527]. }
 have Z32122:is_zero(Store.acc 32122%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32122%num 32400%num 32473%num 14700%num _ (nodes 32122%num (@Emux VarOrder.T (@Eref VarOrder.T (32400%num)) (@Eref VarOrder.T (32473%num)) (@Eref VarOrder.T (14700%num))) (AddressBindings.AddressBindings.statement_by_index 49 Logic.eq_refl))).
   case:(is_zero(Store.acc 32400%num st));[exact Z14700|exact Z32473]. }
 have Z32184:is_zero(Store.acc 32184%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32184%num 32204%num 32213%num 32122%num _ (nodes 32184%num (@Emux VarOrder.T (@Eref VarOrder.T (32204%num)) (@Eref VarOrder.T (32213%num)) (@Eref VarOrder.T (32122%num))) (AddressBindings.AddressBindings.statement_by_index 48 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 32204%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z32122. }
 have Z32123:is_zero(Store.acc 32123%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32123%num 32143%num 32184%num 32122%num _ (nodes 32123%num (@Emux VarOrder.T (@Eref VarOrder.T (32143%num)) (@Eref VarOrder.T (32184%num)) (@Eref VarOrder.T (32122%num))) (AddressBindings.AddressBindings.statement_by_index 47 Logic.eq_refl))).
   case:(is_zero(Store.acc 32143%num st));[exact Z32122|exact Z32184]. }
 have Z31763:is_zero(Store.acc 31763%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31763%num 32041%num 32123%num 32122%num _ (nodes 31763%num (@Emux VarOrder.T (@Eref VarOrder.T (32041%num)) (@Eref VarOrder.T (32123%num)) (@Eref VarOrder.T (32122%num))) (AddressBindings.AddressBindings.statement_by_index 46 Logic.eq_refl))).
   case:(is_zero(Store.acc 32041%num st));[exact Z32122|exact Z32123]. }
 have Z31825:is_zero(Store.acc 31825%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31825%num 31845%num 31854%num 31763%num _ (nodes 31825%num (@Emux VarOrder.T (@Eref VarOrder.T (31845%num)) (@Eref VarOrder.T (31854%num)) (@Eref VarOrder.T (31763%num))) (AddressBindings.AddressBindings.statement_by_index 45 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 31845%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z31763. }
 have Z31764:is_zero(Store.acc 31764%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31764%num 31784%num 31825%num 31763%num _ (nodes 31764%num (@Emux VarOrder.T (@Eref VarOrder.T (31784%num)) (@Eref VarOrder.T (31825%num)) (@Eref VarOrder.T (31763%num))) (AddressBindings.AddressBindings.statement_by_index 44 Logic.eq_refl))).
   case:(is_zero(Store.acc 31784%num st));[exact Z31763|exact Z31825]. }
 have Z31455:is_zero(Store.acc 31455%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31455%num 31682%num 31764%num 31763%num _ (nodes 31455%num (@Emux VarOrder.T (@Eref VarOrder.T (31682%num)) (@Eref VarOrder.T (31764%num)) (@Eref VarOrder.T (31763%num))) (AddressBindings.AddressBindings.statement_by_index 43 Logic.eq_refl))).
   case:(is_zero(Store.acc 31682%num st));[exact Z31763|exact Z31764]. }
 have Z31456:is_zero(Store.acc 31456%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31456%num 31485%num 31494%num 31455%num _ (nodes 31456%num (@Emux VarOrder.T (@Eref VarOrder.T (31485%num)) (@Eref VarOrder.T (31494%num)) (@Eref VarOrder.T (31455%num))) (AddressBindings.AddressBindings.statement_by_index 42 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 31485%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z31455. }
 have Z31102:is_zero(Store.acc 31102%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31102%num 31377%num 31456%num 31455%num _ (nodes 31102%num (@Emux VarOrder.T (@Eref VarOrder.T (31377%num)) (@Eref VarOrder.T (31456%num)) (@Eref VarOrder.T (31455%num))) (AddressBindings.AddressBindings.statement_by_index 41 Logic.eq_refl))).
   case:(is_zero(Store.acc 31377%num st));[exact Z31455|exact Z31456]. }
 have Z31164:is_zero(Store.acc 31164%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31164%num 31181%num 31190%num 31102%num _ (nodes 31164%num (@Emux VarOrder.T (@Eref VarOrder.T (31181%num)) (@Eref VarOrder.T (31190%num)) (@Eref VarOrder.T (31102%num))) (AddressBindings.AddressBindings.statement_by_index 40 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 31181%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z31102. }
 have Z31103:is_zero(Store.acc 31103%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31103%num 31123%num 31164%num 31102%num _ (nodes 31103%num (@Emux VarOrder.T (@Eref VarOrder.T (31123%num)) (@Eref VarOrder.T (31164%num)) (@Eref VarOrder.T (31102%num))) (AddressBindings.AddressBindings.statement_by_index 39 Logic.eq_refl))).
   case:(is_zero(Store.acc 31123%num st));[exact Z31102|exact Z31164]. }
 have Z30809:is_zero(Store.acc 30809%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30809%num 31021%num 31103%num 31102%num _ (nodes 30809%num (@Emux VarOrder.T (@Eref VarOrder.T (31021%num)) (@Eref VarOrder.T (31103%num)) (@Eref VarOrder.T (31102%num))) (AddressBindings.AddressBindings.statement_by_index 38 Logic.eq_refl))).
   case:(is_zero(Store.acc 31021%num st));[exact Z31102|exact Z31103]. }
 have Z30810:is_zero(Store.acc 30810%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30810%num 30831%num 30840%num 30809%num _ (nodes 30810%num (@Emux VarOrder.T (@Eref VarOrder.T (30831%num)) (@Eref VarOrder.T (30840%num)) (@Eref VarOrder.T (30809%num))) (AddressBindings.AddressBindings.statement_by_index 37 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 30831%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z30809. }
 have Z30566:is_zero(Store.acc 30566%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30566%num 30795%num 30810%num 30809%num _ (nodes 30566%num (@Emux VarOrder.T (@Eref VarOrder.T (30795%num)) (@Eref VarOrder.T (30810%num)) (@Eref VarOrder.T (30809%num))) (AddressBindings.AddressBindings.statement_by_index 36 Logic.eq_refl))).
   case:(is_zero(Store.acc 30795%num st));[exact Z30809|exact Z30810]. }
 have Z30597:is_zero(Store.acc 30597%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30597%num 30607%num 30616%num 30566%num _ (nodes 30597%num (@Emux VarOrder.T (@Eref VarOrder.T (30607%num)) (@Eref VarOrder.T (30616%num)) (@Eref VarOrder.T (30566%num))) (AddressBindings.AddressBindings.statement_by_index 35 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 30607%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z30566. }
 have Z30567:is_zero(Store.acc 30567%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30567%num 30587%num 30597%num 30566%num _ (nodes 30567%num (@Emux VarOrder.T (@Eref VarOrder.T (30587%num)) (@Eref VarOrder.T (30597%num)) (@Eref VarOrder.T (30566%num))) (AddressBindings.AddressBindings.statement_by_index 34 Logic.eq_refl))).
   case:(is_zero(Store.acc 30587%num st));[exact Z30566|exact Z30597]. }
 have Z30317:is_zero(Store.acc 30317%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30317%num 30547%num 30567%num 30566%num _ (nodes 30317%num (@Emux VarOrder.T (@Eref VarOrder.T (30547%num)) (@Eref VarOrder.T (30567%num)) (@Eref VarOrder.T (30566%num))) (AddressBindings.AddressBindings.statement_by_index 33 Logic.eq_refl))).
   case:(is_zero(Store.acc 30547%num st));[exact Z30566|exact Z30567]. }
 have Z30348:is_zero(Store.acc 30348%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30348%num 30358%num 30367%num 30317%num _ (nodes 30348%num (@Emux VarOrder.T (@Eref VarOrder.T (30358%num)) (@Eref VarOrder.T (30367%num)) (@Eref VarOrder.T (30317%num))) (AddressBindings.AddressBindings.statement_by_index 32 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 30358%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z30317. }
 have Z30318:is_zero(Store.acc 30318%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30318%num 30338%num 30348%num 30317%num _ (nodes 30318%num (@Emux VarOrder.T (@Eref VarOrder.T (30338%num)) (@Eref VarOrder.T (30348%num)) (@Eref VarOrder.T (30317%num))) (AddressBindings.AddressBindings.statement_by_index 31 Logic.eq_refl))).
   case:(is_zero(Store.acc 30338%num st));[exact Z30317|exact Z30348]. }
 have Z28785:is_zero(Store.acc 28785%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28785%num 30298%num 30318%num 30317%num _ (nodes 28785%num (@Emux VarOrder.T (@Eref VarOrder.T (30298%num)) (@Eref VarOrder.T (30318%num)) (@Eref VarOrder.T (30317%num))) (AddressBindings.AddressBindings.statement_by_index 30 Logic.eq_refl))).
   case:(is_zero(Store.acc 30298%num st));[exact Z30317|exact Z30318]. }
 have Z28847:is_zero(Store.acc 28847%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28847%num 28864%num 28873%num 28785%num _ (nodes 28847%num (@Emux VarOrder.T (@Eref VarOrder.T (28864%num)) (@Eref VarOrder.T (28873%num)) (@Eref VarOrder.T (28785%num))) (AddressBindings.AddressBindings.statement_by_index 29 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 28864%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z28785. }
 have Z28786:is_zero(Store.acc 28786%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28786%num 28806%num 28847%num 28785%num _ (nodes 28786%num (@Emux VarOrder.T (@Eref VarOrder.T (28806%num)) (@Eref VarOrder.T (28847%num)) (@Eref VarOrder.T (28785%num))) (AddressBindings.AddressBindings.statement_by_index 28 Logic.eq_refl))).
   case:(is_zero(Store.acc 28806%num st));[exact Z28785|exact Z28847]. }
 have Z28428:is_zero(Store.acc 28428%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28428%num 28704%num 28786%num 28785%num _ (nodes 28428%num (@Emux VarOrder.T (@Eref VarOrder.T (28704%num)) (@Eref VarOrder.T (28786%num)) (@Eref VarOrder.T (28785%num))) (AddressBindings.AddressBindings.statement_by_index 27 Logic.eq_refl))).
   case:(is_zero(Store.acc 28704%num st));[exact Z28785|exact Z28786]. }
 have Z28490:is_zero(Store.acc 28490%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28490%num 28508%num 28517%num 28428%num _ (nodes 28490%num (@Emux VarOrder.T (@Eref VarOrder.T (28508%num)) (@Eref VarOrder.T (28517%num)) (@Eref VarOrder.T (28428%num))) (AddressBindings.AddressBindings.statement_by_index 26 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 28508%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z28428. }
 have Z28429:is_zero(Store.acc 28429%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28429%num 28449%num 28490%num 28428%num _ (nodes 28429%num (@Emux VarOrder.T (@Eref VarOrder.T (28449%num)) (@Eref VarOrder.T (28490%num)) (@Eref VarOrder.T (28428%num))) (AddressBindings.AddressBindings.statement_by_index 25 Logic.eq_refl))).
   case:(is_zero(Store.acc 28449%num st));[exact Z28428|exact Z28490]. }
 have Z28117:is_zero(Store.acc 28117%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28117%num 28347%num 28429%num 28428%num _ (nodes 28117%num (@Emux VarOrder.T (@Eref VarOrder.T (28347%num)) (@Eref VarOrder.T (28429%num)) (@Eref VarOrder.T (28428%num))) (AddressBindings.AddressBindings.statement_by_index 24 Logic.eq_refl))).
   case:(is_zero(Store.acc 28347%num st));[exact Z28428|exact Z28429]. }
 have Z28148:is_zero(Store.acc 28148%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28148%num 28158%num 28167%num 28117%num _ (nodes 28148%num (@Emux VarOrder.T (@Eref VarOrder.T (28158%num)) (@Eref VarOrder.T (28167%num)) (@Eref VarOrder.T (28117%num))) (AddressBindings.AddressBindings.statement_by_index 23 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 28158%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z28117. }
 have Z28118:is_zero(Store.acc 28118%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28118%num 28138%num 28148%num 28117%num _ (nodes 28118%num (@Emux VarOrder.T (@Eref VarOrder.T (28138%num)) (@Eref VarOrder.T (28148%num)) (@Eref VarOrder.T (28117%num))) (AddressBindings.AddressBindings.statement_by_index 22 Logic.eq_refl))).
   case:(is_zero(Store.acc 28138%num st));[exact Z28117|exact Z28148]. }
 have Z27870:is_zero(Store.acc 27870%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27870%num 28098%num 28118%num 28117%num _ (nodes 27870%num (@Emux VarOrder.T (@Eref VarOrder.T (28098%num)) (@Eref VarOrder.T (28118%num)) (@Eref VarOrder.T (28117%num))) (AddressBindings.AddressBindings.statement_by_index 21 Logic.eq_refl))).
   case:(is_zero(Store.acc 28098%num st));[exact Z28117|exact Z28118]. }
 have Z27871:is_zero(Store.acc 27871%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27871%num 27901%num 27910%num 27870%num _ (nodes 27871%num (@Emux VarOrder.T (@Eref VarOrder.T (27901%num)) (@Eref VarOrder.T (27910%num)) (@Eref VarOrder.T (27870%num))) (AddressBindings.AddressBindings.statement_by_index 20 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 27901%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z27870. }
 have Z27580:is_zero(Store.acc 27580%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27580%num 27790%num 27871%num 27870%num _ (nodes 27580%num (@Emux VarOrder.T (@Eref VarOrder.T (27790%num)) (@Eref VarOrder.T (27871%num)) (@Eref VarOrder.T (27870%num))) (AddressBindings.AddressBindings.statement_by_index 19 Logic.eq_refl))).
   case:(is_zero(Store.acc 27790%num st));[exact Z27870|exact Z27871]. }
 have Z27581:is_zero(Store.acc 27581%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27581%num 27601%num 27610%num 27580%num _ (nodes 27581%num (@Emux VarOrder.T (@Eref VarOrder.T (27601%num)) (@Eref VarOrder.T (27610%num)) (@Eref VarOrder.T (27580%num))) (AddressBindings.AddressBindings.statement_by_index 18 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 27601%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z27580. }
 have Z27247:is_zero(Store.acc 27247%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27247%num 27562%num 27581%num 27580%num _ (nodes 27247%num (@Emux VarOrder.T (@Eref VarOrder.T (27562%num)) (@Eref VarOrder.T (27581%num)) (@Eref VarOrder.T (27580%num))) (AddressBindings.AddressBindings.statement_by_index 17 Logic.eq_refl))).
   case:(is_zero(Store.acc 27562%num st));[exact Z27580|exact Z27581]. }
 have Z27248:is_zero(Store.acc 27248%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27248%num 27280%num 27289%num 27247%num _ (nodes 27248%num (@Emux VarOrder.T (@Eref VarOrder.T (27280%num)) (@Eref VarOrder.T (27289%num)) (@Eref VarOrder.T (27247%num))) (AddressBindings.AddressBindings.statement_by_index 16 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 27280%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z27247. }
 have Z26863:is_zero(Store.acc 26863%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 26863%num 27167%num 27248%num 27247%num _ (nodes 26863%num (@Emux VarOrder.T (@Eref VarOrder.T (27167%num)) (@Eref VarOrder.T (27248%num)) (@Eref VarOrder.T (27247%num))) (AddressBindings.AddressBindings.statement_by_index 15 Logic.eq_refl))).
   case:(is_zero(Store.acc 27167%num st));[exact Z27247|exact Z27248]. }
 have Z26864:is_zero(Store.acc 26864%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 26864%num 26919%num 26928%num 26863%num _ (nodes 26864%num (@Emux VarOrder.T (@Eref VarOrder.T (26919%num)) (@Eref VarOrder.T (26928%num)) (@Eref VarOrder.T (26863%num))) (AddressBindings.AddressBindings.statement_by_index 14 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 26919%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z26863. }
 have Z24858:is_zero(Store.acc 24858%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24858%num 26844%num 26864%num 26863%num _ (nodes 24858%num (@Emux VarOrder.T (@Eref VarOrder.T (26844%num)) (@Eref VarOrder.T (26864%num)) (@Eref VarOrder.T (26863%num))) (AddressBindings.AddressBindings.statement_by_index 13 Logic.eq_refl))).
   case:(is_zero(Store.acc 26844%num st));[exact Z26863|exact Z26864]. }
 have Z24859:is_zero(Store.acc 24859%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24859%num 24890%num 24899%num 24858%num _ (nodes 24859%num (@Emux VarOrder.T (@Eref VarOrder.T (24890%num)) (@Eref VarOrder.T (24899%num)) (@Eref VarOrder.T (24858%num))) (AddressBindings.AddressBindings.statement_by_index 12 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 24890%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z24858. }
 have Z24567:is_zero(Store.acc 24567%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24567%num 24778%num 24859%num 24858%num _ (nodes 24567%num (@Emux VarOrder.T (@Eref VarOrder.T (24778%num)) (@Eref VarOrder.T (24859%num)) (@Eref VarOrder.T (24858%num))) (AddressBindings.AddressBindings.statement_by_index 11 Logic.eq_refl))).
   case:(is_zero(Store.acc 24778%num st));[exact Z24858|exact Z24859]. }
 have Z24568:is_zero(Store.acc 24568%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24568%num 24589%num 24598%num 24567%num _ (nodes 24568%num (@Emux VarOrder.T (@Eref VarOrder.T (24589%num)) (@Eref VarOrder.T (24598%num)) (@Eref VarOrder.T (24567%num))) (AddressBindings.AddressBindings.statement_by_index 10 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 24589%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z24567. }
 have Z24284:is_zero(Store.acc 24284%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24284%num 24549%num 24568%num 24567%num _ (nodes 24284%num (@Emux VarOrder.T (@Eref VarOrder.T (24549%num)) (@Eref VarOrder.T (24568%num)) (@Eref VarOrder.T (24567%num))) (AddressBindings.AddressBindings.statement_by_index 9 Logic.eq_refl))).
   case:(is_zero(Store.acc 24549%num st));[exact Z24567|exact Z24568]. }
 have Z24285:is_zero(Store.acc 24285%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24285%num 24318%num 24327%num 24284%num _ (nodes 24285%num (@Emux VarOrder.T (@Eref VarOrder.T (24318%num)) (@Eref VarOrder.T (24327%num)) (@Eref VarOrder.T (24284%num))) (AddressBindings.AddressBindings.statement_by_index 8 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 24318%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z24284. }
 have Z23924:is_zero(Store.acc 23924%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 23924%num 24204%num 24285%num 24284%num _ (nodes 23924%num (@Emux VarOrder.T (@Eref VarOrder.T (24204%num)) (@Eref VarOrder.T (24285%num)) (@Eref VarOrder.T (24284%num))) (AddressBindings.AddressBindings.statement_by_index 7 Logic.eq_refl))).
   case:(is_zero(Store.acc 24204%num st));[exact Z24284|exact Z24285]. }
 have Z23925:is_zero(Store.acc 23925%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 23925%num 23980%num 23989%num 23924%num _ (nodes 23925%num (@Emux VarOrder.T (@Eref VarOrder.T (23980%num)) (@Eref VarOrder.T (23989%num)) (@Eref VarOrder.T (23924%num))) (AddressBindings.AddressBindings.statement_by_index 6 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 23980%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z23924. }
 have Z14701:is_zero(Store.acc 14701%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 14701%num 23905%num 23925%num 23924%num _ (nodes 14701%num (@Emux VarOrder.T (@Eref VarOrder.T (23905%num)) (@Eref VarOrder.T (23925%num)) (@Eref VarOrder.T (23924%num))) (AddressBindings.AddressBindings.statement_by_index 5 Logic.eq_refl))).
   case:(is_zero(Store.acc 23905%num st));[exact Z23924|exact Z23925]. }
 exact Z14701.
Qed.
Lemma path1: Store.acc 14638%num st=zeros 64 ->
 is_zero(Store.acc 14707%num st)=true.
Proof.
 move=>Root.
 have First:=AddressGates.AddressGates.actual_all_vm_off view Root.
 have Last:=IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.actual_all_vm_off view Root.
 have[_ V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ (nodes 14706%num (@Econst VarOrder.T (Fuint 1) [:: false]) (AddressBindings.AddressBindings.statement_by_index 56 Logic.eq_refl)) Logic.eq_refl.
 have Z14706:is_zero(Store.acc 14706%num st)=true by rewrite V;reflexivity.
 have Z32530:is_zero(Store.acc 32530%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32530%num 32547%num 32559%num 14706%num _ (nodes 32530%num (@Emux VarOrder.T (@Eref VarOrder.T (32547%num)) (@Eref VarOrder.T (32559%num)) (@Eref VarOrder.T (14706%num))) (AddressBindings.AddressBindings.statement_by_index 103 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 32547%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z14706. }
 have Z32476:is_zero(Store.acc 32476%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32476%num 32486%num 32530%num 14706%num _ (nodes 32476%num (@Emux VarOrder.T (@Eref VarOrder.T (32486%num)) (@Eref VarOrder.T (32530%num)) (@Eref VarOrder.T (14706%num))) (AddressBindings.AddressBindings.statement_by_index 102 Logic.eq_refl))).
   case:(is_zero(Store.acc 32486%num st));[exact Z14706|exact Z32530]. }
 have Z32128:is_zero(Store.acc 32128%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32128%num 32400%num 32476%num 14706%num _ (nodes 32128%num (@Emux VarOrder.T (@Eref VarOrder.T (32400%num)) (@Eref VarOrder.T (32476%num)) (@Eref VarOrder.T (14706%num))) (AddressBindings.AddressBindings.statement_by_index 101 Logic.eq_refl))).
   case:(is_zero(Store.acc 32400%num st));[exact Z14706|exact Z32476]. }
 have Z32187:is_zero(Store.acc 32187%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32187%num 32204%num 32216%num 32128%num _ (nodes 32187%num (@Emux VarOrder.T (@Eref VarOrder.T (32204%num)) (@Eref VarOrder.T (32216%num)) (@Eref VarOrder.T (32128%num))) (AddressBindings.AddressBindings.statement_by_index 100 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 32204%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z32128. }
 have Z32129:is_zero(Store.acc 32129%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32129%num 32143%num 32187%num 32128%num _ (nodes 32129%num (@Emux VarOrder.T (@Eref VarOrder.T (32143%num)) (@Eref VarOrder.T (32187%num)) (@Eref VarOrder.T (32128%num))) (AddressBindings.AddressBindings.statement_by_index 99 Logic.eq_refl))).
   case:(is_zero(Store.acc 32143%num st));[exact Z32128|exact Z32187]. }
 have Z31769:is_zero(Store.acc 31769%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31769%num 32041%num 32129%num 32128%num _ (nodes 31769%num (@Emux VarOrder.T (@Eref VarOrder.T (32041%num)) (@Eref VarOrder.T (32129%num)) (@Eref VarOrder.T (32128%num))) (AddressBindings.AddressBindings.statement_by_index 98 Logic.eq_refl))).
   case:(is_zero(Store.acc 32041%num st));[exact Z32128|exact Z32129]. }
 have Z31828:is_zero(Store.acc 31828%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31828%num 31845%num 31857%num 31769%num _ (nodes 31828%num (@Emux VarOrder.T (@Eref VarOrder.T (31845%num)) (@Eref VarOrder.T (31857%num)) (@Eref VarOrder.T (31769%num))) (AddressBindings.AddressBindings.statement_by_index 97 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 31845%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z31769. }
 have Z31770:is_zero(Store.acc 31770%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31770%num 31784%num 31828%num 31769%num _ (nodes 31770%num (@Emux VarOrder.T (@Eref VarOrder.T (31784%num)) (@Eref VarOrder.T (31828%num)) (@Eref VarOrder.T (31769%num))) (AddressBindings.AddressBindings.statement_by_index 96 Logic.eq_refl))).
   case:(is_zero(Store.acc 31784%num st));[exact Z31769|exact Z31828]. }
 have Z31461:is_zero(Store.acc 31461%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31461%num 31682%num 31770%num 31769%num _ (nodes 31461%num (@Emux VarOrder.T (@Eref VarOrder.T (31682%num)) (@Eref VarOrder.T (31770%num)) (@Eref VarOrder.T (31769%num))) (AddressBindings.AddressBindings.statement_by_index 95 Logic.eq_refl))).
   case:(is_zero(Store.acc 31682%num st));[exact Z31769|exact Z31770]. }
 have Z31462:is_zero(Store.acc 31462%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31462%num 31485%num 31497%num 31461%num _ (nodes 31462%num (@Emux VarOrder.T (@Eref VarOrder.T (31485%num)) (@Eref VarOrder.T (31497%num)) (@Eref VarOrder.T (31461%num))) (AddressBindings.AddressBindings.statement_by_index 94 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 31485%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z31461. }
 have Z31108:is_zero(Store.acc 31108%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31108%num 31377%num 31462%num 31461%num _ (nodes 31108%num (@Emux VarOrder.T (@Eref VarOrder.T (31377%num)) (@Eref VarOrder.T (31462%num)) (@Eref VarOrder.T (31461%num))) (AddressBindings.AddressBindings.statement_by_index 93 Logic.eq_refl))).
   case:(is_zero(Store.acc 31377%num st));[exact Z31461|exact Z31462]. }
 have Z31167:is_zero(Store.acc 31167%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31167%num 31181%num 31193%num 31108%num _ (nodes 31167%num (@Emux VarOrder.T (@Eref VarOrder.T (31181%num)) (@Eref VarOrder.T (31193%num)) (@Eref VarOrder.T (31108%num))) (AddressBindings.AddressBindings.statement_by_index 92 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 31181%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z31108. }
 have Z31109:is_zero(Store.acc 31109%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31109%num 31123%num 31167%num 31108%num _ (nodes 31109%num (@Emux VarOrder.T (@Eref VarOrder.T (31123%num)) (@Eref VarOrder.T (31167%num)) (@Eref VarOrder.T (31108%num))) (AddressBindings.AddressBindings.statement_by_index 91 Logic.eq_refl))).
   case:(is_zero(Store.acc 31123%num st));[exact Z31108|exact Z31167]. }
 have Z30815:is_zero(Store.acc 30815%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30815%num 31021%num 31109%num 31108%num _ (nodes 30815%num (@Emux VarOrder.T (@Eref VarOrder.T (31021%num)) (@Eref VarOrder.T (31109%num)) (@Eref VarOrder.T (31108%num))) (AddressBindings.AddressBindings.statement_by_index 90 Logic.eq_refl))).
   case:(is_zero(Store.acc 31021%num st));[exact Z31108|exact Z31109]. }
 have Z30816:is_zero(Store.acc 30816%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30816%num 30831%num 30843%num 30815%num _ (nodes 30816%num (@Emux VarOrder.T (@Eref VarOrder.T (30831%num)) (@Eref VarOrder.T (30843%num)) (@Eref VarOrder.T (30815%num))) (AddressBindings.AddressBindings.statement_by_index 89 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 30831%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z30815. }
 have Z30572:is_zero(Store.acc 30572%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30572%num 30795%num 30816%num 30815%num _ (nodes 30572%num (@Emux VarOrder.T (@Eref VarOrder.T (30795%num)) (@Eref VarOrder.T (30816%num)) (@Eref VarOrder.T (30815%num))) (AddressBindings.AddressBindings.statement_by_index 88 Logic.eq_refl))).
   case:(is_zero(Store.acc 30795%num st));[exact Z30815|exact Z30816]. }
 have Z30600:is_zero(Store.acc 30600%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30600%num 30607%num 30619%num 30572%num _ (nodes 30600%num (@Emux VarOrder.T (@Eref VarOrder.T (30607%num)) (@Eref VarOrder.T (30619%num)) (@Eref VarOrder.T (30572%num))) (AddressBindings.AddressBindings.statement_by_index 87 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 30607%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z30572. }
 have Z30573:is_zero(Store.acc 30573%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30573%num 30587%num 30600%num 30572%num _ (nodes 30573%num (@Emux VarOrder.T (@Eref VarOrder.T (30587%num)) (@Eref VarOrder.T (30600%num)) (@Eref VarOrder.T (30572%num))) (AddressBindings.AddressBindings.statement_by_index 86 Logic.eq_refl))).
   case:(is_zero(Store.acc 30587%num st));[exact Z30572|exact Z30600]. }
 have Z30323:is_zero(Store.acc 30323%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30323%num 30547%num 30573%num 30572%num _ (nodes 30323%num (@Emux VarOrder.T (@Eref VarOrder.T (30547%num)) (@Eref VarOrder.T (30573%num)) (@Eref VarOrder.T (30572%num))) (AddressBindings.AddressBindings.statement_by_index 85 Logic.eq_refl))).
   case:(is_zero(Store.acc 30547%num st));[exact Z30572|exact Z30573]. }
 have Z30351:is_zero(Store.acc 30351%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30351%num 30358%num 30370%num 30323%num _ (nodes 30351%num (@Emux VarOrder.T (@Eref VarOrder.T (30358%num)) (@Eref VarOrder.T (30370%num)) (@Eref VarOrder.T (30323%num))) (AddressBindings.AddressBindings.statement_by_index 84 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 30358%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z30323. }
 have Z30324:is_zero(Store.acc 30324%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30324%num 30338%num 30351%num 30323%num _ (nodes 30324%num (@Emux VarOrder.T (@Eref VarOrder.T (30338%num)) (@Eref VarOrder.T (30351%num)) (@Eref VarOrder.T (30323%num))) (AddressBindings.AddressBindings.statement_by_index 83 Logic.eq_refl))).
   case:(is_zero(Store.acc 30338%num st));[exact Z30323|exact Z30351]. }
 have Z28791:is_zero(Store.acc 28791%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28791%num 30298%num 30324%num 30323%num _ (nodes 28791%num (@Emux VarOrder.T (@Eref VarOrder.T (30298%num)) (@Eref VarOrder.T (30324%num)) (@Eref VarOrder.T (30323%num))) (AddressBindings.AddressBindings.statement_by_index 82 Logic.eq_refl))).
   case:(is_zero(Store.acc 30298%num st));[exact Z30323|exact Z30324]. }
 have Z28850:is_zero(Store.acc 28850%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28850%num 28864%num 28876%num 28791%num _ (nodes 28850%num (@Emux VarOrder.T (@Eref VarOrder.T (28864%num)) (@Eref VarOrder.T (28876%num)) (@Eref VarOrder.T (28791%num))) (AddressBindings.AddressBindings.statement_by_index 81 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 28864%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z28791. }
 have Z28792:is_zero(Store.acc 28792%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28792%num 28806%num 28850%num 28791%num _ (nodes 28792%num (@Emux VarOrder.T (@Eref VarOrder.T (28806%num)) (@Eref VarOrder.T (28850%num)) (@Eref VarOrder.T (28791%num))) (AddressBindings.AddressBindings.statement_by_index 80 Logic.eq_refl))).
   case:(is_zero(Store.acc 28806%num st));[exact Z28791|exact Z28850]. }
 have Z28434:is_zero(Store.acc 28434%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28434%num 28704%num 28792%num 28791%num _ (nodes 28434%num (@Emux VarOrder.T (@Eref VarOrder.T (28704%num)) (@Eref VarOrder.T (28792%num)) (@Eref VarOrder.T (28791%num))) (AddressBindings.AddressBindings.statement_by_index 79 Logic.eq_refl))).
   case:(is_zero(Store.acc 28704%num st));[exact Z28791|exact Z28792]. }
 have Z28493:is_zero(Store.acc 28493%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28493%num 28508%num 28520%num 28434%num _ (nodes 28493%num (@Emux VarOrder.T (@Eref VarOrder.T (28508%num)) (@Eref VarOrder.T (28520%num)) (@Eref VarOrder.T (28434%num))) (AddressBindings.AddressBindings.statement_by_index 78 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 28508%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z28434. }
 have Z28435:is_zero(Store.acc 28435%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28435%num 28449%num 28493%num 28434%num _ (nodes 28435%num (@Emux VarOrder.T (@Eref VarOrder.T (28449%num)) (@Eref VarOrder.T (28493%num)) (@Eref VarOrder.T (28434%num))) (AddressBindings.AddressBindings.statement_by_index 77 Logic.eq_refl))).
   case:(is_zero(Store.acc 28449%num st));[exact Z28434|exact Z28493]. }
 have Z28123:is_zero(Store.acc 28123%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28123%num 28347%num 28435%num 28434%num _ (nodes 28123%num (@Emux VarOrder.T (@Eref VarOrder.T (28347%num)) (@Eref VarOrder.T (28435%num)) (@Eref VarOrder.T (28434%num))) (AddressBindings.AddressBindings.statement_by_index 76 Logic.eq_refl))).
   case:(is_zero(Store.acc 28347%num st));[exact Z28434|exact Z28435]. }
 have Z28151:is_zero(Store.acc 28151%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28151%num 28158%num 28170%num 28123%num _ (nodes 28151%num (@Emux VarOrder.T (@Eref VarOrder.T (28158%num)) (@Eref VarOrder.T (28170%num)) (@Eref VarOrder.T (28123%num))) (AddressBindings.AddressBindings.statement_by_index 75 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 28158%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z28123. }
 have Z28124:is_zero(Store.acc 28124%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28124%num 28138%num 28151%num 28123%num _ (nodes 28124%num (@Emux VarOrder.T (@Eref VarOrder.T (28138%num)) (@Eref VarOrder.T (28151%num)) (@Eref VarOrder.T (28123%num))) (AddressBindings.AddressBindings.statement_by_index 74 Logic.eq_refl))).
   case:(is_zero(Store.acc 28138%num st));[exact Z28123|exact Z28151]. }
 have Z27876:is_zero(Store.acc 27876%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27876%num 28098%num 28124%num 28123%num _ (nodes 27876%num (@Emux VarOrder.T (@Eref VarOrder.T (28098%num)) (@Eref VarOrder.T (28124%num)) (@Eref VarOrder.T (28123%num))) (AddressBindings.AddressBindings.statement_by_index 73 Logic.eq_refl))).
   case:(is_zero(Store.acc 28098%num st));[exact Z28123|exact Z28124]. }
 have Z27877:is_zero(Store.acc 27877%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27877%num 27901%num 27913%num 27876%num _ (nodes 27877%num (@Emux VarOrder.T (@Eref VarOrder.T (27901%num)) (@Eref VarOrder.T (27913%num)) (@Eref VarOrder.T (27876%num))) (AddressBindings.AddressBindings.statement_by_index 72 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 27901%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z27876. }
 have Z27586:is_zero(Store.acc 27586%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27586%num 27790%num 27877%num 27876%num _ (nodes 27586%num (@Emux VarOrder.T (@Eref VarOrder.T (27790%num)) (@Eref VarOrder.T (27877%num)) (@Eref VarOrder.T (27876%num))) (AddressBindings.AddressBindings.statement_by_index 71 Logic.eq_refl))).
   case:(is_zero(Store.acc 27790%num st));[exact Z27876|exact Z27877]. }
 have Z27587:is_zero(Store.acc 27587%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27587%num 27601%num 27613%num 27586%num _ (nodes 27587%num (@Emux VarOrder.T (@Eref VarOrder.T (27601%num)) (@Eref VarOrder.T (27613%num)) (@Eref VarOrder.T (27586%num))) (AddressBindings.AddressBindings.statement_by_index 70 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 27601%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z27586. }
 have Z27253:is_zero(Store.acc 27253%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27253%num 27562%num 27587%num 27586%num _ (nodes 27253%num (@Emux VarOrder.T (@Eref VarOrder.T (27562%num)) (@Eref VarOrder.T (27587%num)) (@Eref VarOrder.T (27586%num))) (AddressBindings.AddressBindings.statement_by_index 69 Logic.eq_refl))).
   case:(is_zero(Store.acc 27562%num st));[exact Z27586|exact Z27587]. }
 have Z27254:is_zero(Store.acc 27254%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27254%num 27280%num 27292%num 27253%num _ (nodes 27254%num (@Emux VarOrder.T (@Eref VarOrder.T (27280%num)) (@Eref VarOrder.T (27292%num)) (@Eref VarOrder.T (27253%num))) (AddressBindings.AddressBindings.statement_by_index 68 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 27280%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z27253. }
 have Z26869:is_zero(Store.acc 26869%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 26869%num 27167%num 27254%num 27253%num _ (nodes 26869%num (@Emux VarOrder.T (@Eref VarOrder.T (27167%num)) (@Eref VarOrder.T (27254%num)) (@Eref VarOrder.T (27253%num))) (AddressBindings.AddressBindings.statement_by_index 67 Logic.eq_refl))).
   case:(is_zero(Store.acc 27167%num st));[exact Z27253|exact Z27254]. }
 have Z26870:is_zero(Store.acc 26870%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 26870%num 26919%num 26931%num 26869%num _ (nodes 26870%num (@Emux VarOrder.T (@Eref VarOrder.T (26919%num)) (@Eref VarOrder.T (26931%num)) (@Eref VarOrder.T (26869%num))) (AddressBindings.AddressBindings.statement_by_index 66 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 26919%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z26869. }
 have Z24864:is_zero(Store.acc 24864%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24864%num 26844%num 26870%num 26869%num _ (nodes 24864%num (@Emux VarOrder.T (@Eref VarOrder.T (26844%num)) (@Eref VarOrder.T (26870%num)) (@Eref VarOrder.T (26869%num))) (AddressBindings.AddressBindings.statement_by_index 65 Logic.eq_refl))).
   case:(is_zero(Store.acc 26844%num st));[exact Z26869|exact Z26870]. }
 have Z24865:is_zero(Store.acc 24865%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24865%num 24890%num 24902%num 24864%num _ (nodes 24865%num (@Emux VarOrder.T (@Eref VarOrder.T (24890%num)) (@Eref VarOrder.T (24902%num)) (@Eref VarOrder.T (24864%num))) (AddressBindings.AddressBindings.statement_by_index 64 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 24890%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z24864. }
 have Z24573:is_zero(Store.acc 24573%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24573%num 24778%num 24865%num 24864%num _ (nodes 24573%num (@Emux VarOrder.T (@Eref VarOrder.T (24778%num)) (@Eref VarOrder.T (24865%num)) (@Eref VarOrder.T (24864%num))) (AddressBindings.AddressBindings.statement_by_index 63 Logic.eq_refl))).
   case:(is_zero(Store.acc 24778%num st));[exact Z24864|exact Z24865]. }
 have Z24574:is_zero(Store.acc 24574%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24574%num 24589%num 24601%num 24573%num _ (nodes 24574%num (@Emux VarOrder.T (@Eref VarOrder.T (24589%num)) (@Eref VarOrder.T (24601%num)) (@Eref VarOrder.T (24573%num))) (AddressBindings.AddressBindings.statement_by_index 62 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 24589%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z24573. }
 have Z24290:is_zero(Store.acc 24290%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24290%num 24549%num 24574%num 24573%num _ (nodes 24290%num (@Emux VarOrder.T (@Eref VarOrder.T (24549%num)) (@Eref VarOrder.T (24574%num)) (@Eref VarOrder.T (24573%num))) (AddressBindings.AddressBindings.statement_by_index 61 Logic.eq_refl))).
   case:(is_zero(Store.acc 24549%num st));[exact Z24573|exact Z24574]. }
 have Z24291:is_zero(Store.acc 24291%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24291%num 24318%num 24330%num 24290%num _ (nodes 24291%num (@Emux VarOrder.T (@Eref VarOrder.T (24318%num)) (@Eref VarOrder.T (24330%num)) (@Eref VarOrder.T (24290%num))) (AddressBindings.AddressBindings.statement_by_index 60 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 24318%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z24290. }
 have Z23930:is_zero(Store.acc 23930%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 23930%num 24204%num 24291%num 24290%num _ (nodes 23930%num (@Emux VarOrder.T (@Eref VarOrder.T (24204%num)) (@Eref VarOrder.T (24291%num)) (@Eref VarOrder.T (24290%num))) (AddressBindings.AddressBindings.statement_by_index 59 Logic.eq_refl))).
   case:(is_zero(Store.acc 24204%num st));[exact Z24290|exact Z24291]. }
 have Z23931:is_zero(Store.acc 23931%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 23931%num 23980%num 23992%num 23930%num _ (nodes 23931%num (@Emux VarOrder.T (@Eref VarOrder.T (23980%num)) (@Eref VarOrder.T (23992%num)) (@Eref VarOrder.T (23930%num))) (AddressBindings.AddressBindings.statement_by_index 58 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 23980%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z23930. }
 have Z14707:is_zero(Store.acc 14707%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 14707%num 23905%num 23931%num 23930%num _ (nodes 14707%num (@Emux VarOrder.T (@Eref VarOrder.T (23905%num)) (@Eref VarOrder.T (23931%num)) (@Eref VarOrder.T (23930%num))) (AddressBindings.AddressBindings.statement_by_index 57 Logic.eq_refl))).
   case:(is_zero(Store.acc 23905%num st));[exact Z23930|exact Z23931]. }
 exact Z14707.
Qed.
Lemma path2: Store.acc 14638%num st=zeros 64 ->
 is_zero(Store.acc 14713%num st)=true.
Proof.
 move=>Root.
 have First:=AddressGates.AddressGates.actual_all_vm_off view Root.
 have Last:=IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.actual_all_vm_off view Root.
 have[_ V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ (nodes 14712%num (@Econst VarOrder.T (Fuint 1) [:: false]) (AddressBindings.AddressBindings.statement_by_index 108 Logic.eq_refl)) Logic.eq_refl.
 have Z14712:is_zero(Store.acc 14712%num st)=true by rewrite V;reflexivity.
 have Z32533:is_zero(Store.acc 32533%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32533%num 32547%num 32562%num 14712%num _ (nodes 32533%num (@Emux VarOrder.T (@Eref VarOrder.T (32547%num)) (@Eref VarOrder.T (32562%num)) (@Eref VarOrder.T (14712%num))) (AddressBindings.AddressBindings.statement_by_index 155 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 32547%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z14712. }
 have Z32479:is_zero(Store.acc 32479%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32479%num 32486%num 32533%num 14712%num _ (nodes 32479%num (@Emux VarOrder.T (@Eref VarOrder.T (32486%num)) (@Eref VarOrder.T (32533%num)) (@Eref VarOrder.T (14712%num))) (AddressBindings.AddressBindings.statement_by_index 154 Logic.eq_refl))).
   case:(is_zero(Store.acc 32486%num st));[exact Z14712|exact Z32533]. }
 have Z32134:is_zero(Store.acc 32134%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32134%num 32400%num 32479%num 14712%num _ (nodes 32134%num (@Emux VarOrder.T (@Eref VarOrder.T (32400%num)) (@Eref VarOrder.T (32479%num)) (@Eref VarOrder.T (14712%num))) (AddressBindings.AddressBindings.statement_by_index 153 Logic.eq_refl))).
   case:(is_zero(Store.acc 32400%num st));[exact Z14712|exact Z32479]. }
 have Z32190:is_zero(Store.acc 32190%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32190%num 32204%num 32219%num 32134%num _ (nodes 32190%num (@Emux VarOrder.T (@Eref VarOrder.T (32204%num)) (@Eref VarOrder.T (32219%num)) (@Eref VarOrder.T (32134%num))) (AddressBindings.AddressBindings.statement_by_index 152 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 32204%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z32134. }
 have Z32135:is_zero(Store.acc 32135%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 32135%num 32143%num 32190%num 32134%num _ (nodes 32135%num (@Emux VarOrder.T (@Eref VarOrder.T (32143%num)) (@Eref VarOrder.T (32190%num)) (@Eref VarOrder.T (32134%num))) (AddressBindings.AddressBindings.statement_by_index 151 Logic.eq_refl))).
   case:(is_zero(Store.acc 32143%num st));[exact Z32134|exact Z32190]. }
 have Z31775:is_zero(Store.acc 31775%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31775%num 32041%num 32135%num 32134%num _ (nodes 31775%num (@Emux VarOrder.T (@Eref VarOrder.T (32041%num)) (@Eref VarOrder.T (32135%num)) (@Eref VarOrder.T (32134%num))) (AddressBindings.AddressBindings.statement_by_index 150 Logic.eq_refl))).
   case:(is_zero(Store.acc 32041%num st));[exact Z32134|exact Z32135]. }
 have Z31831:is_zero(Store.acc 31831%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31831%num 31845%num 31860%num 31775%num _ (nodes 31831%num (@Emux VarOrder.T (@Eref VarOrder.T (31845%num)) (@Eref VarOrder.T (31860%num)) (@Eref VarOrder.T (31775%num))) (AddressBindings.AddressBindings.statement_by_index 149 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 31845%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z31775. }
 have Z31776:is_zero(Store.acc 31776%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31776%num 31784%num 31831%num 31775%num _ (nodes 31776%num (@Emux VarOrder.T (@Eref VarOrder.T (31784%num)) (@Eref VarOrder.T (31831%num)) (@Eref VarOrder.T (31775%num))) (AddressBindings.AddressBindings.statement_by_index 148 Logic.eq_refl))).
   case:(is_zero(Store.acc 31784%num st));[exact Z31775|exact Z31831]. }
 have Z31467:is_zero(Store.acc 31467%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31467%num 31682%num 31776%num 31775%num _ (nodes 31467%num (@Emux VarOrder.T (@Eref VarOrder.T (31682%num)) (@Eref VarOrder.T (31776%num)) (@Eref VarOrder.T (31775%num))) (AddressBindings.AddressBindings.statement_by_index 147 Logic.eq_refl))).
   case:(is_zero(Store.acc 31682%num st));[exact Z31775|exact Z31776]. }
 have Z31468:is_zero(Store.acc 31468%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31468%num 31485%num 31500%num 31467%num _ (nodes 31468%num (@Emux VarOrder.T (@Eref VarOrder.T (31485%num)) (@Eref VarOrder.T (31500%num)) (@Eref VarOrder.T (31467%num))) (AddressBindings.AddressBindings.statement_by_index 146 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 31485%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z31467. }
 have Z31114:is_zero(Store.acc 31114%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31114%num 31377%num 31468%num 31467%num _ (nodes 31114%num (@Emux VarOrder.T (@Eref VarOrder.T (31377%num)) (@Eref VarOrder.T (31468%num)) (@Eref VarOrder.T (31467%num))) (AddressBindings.AddressBindings.statement_by_index 145 Logic.eq_refl))).
   case:(is_zero(Store.acc 31377%num st));[exact Z31467|exact Z31468]. }
 have Z31170:is_zero(Store.acc 31170%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31170%num 31181%num 31196%num 31114%num _ (nodes 31170%num (@Emux VarOrder.T (@Eref VarOrder.T (31181%num)) (@Eref VarOrder.T (31196%num)) (@Eref VarOrder.T (31114%num))) (AddressBindings.AddressBindings.statement_by_index 144 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 31181%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z31114. }
 have Z31115:is_zero(Store.acc 31115%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 31115%num 31123%num 31170%num 31114%num _ (nodes 31115%num (@Emux VarOrder.T (@Eref VarOrder.T (31123%num)) (@Eref VarOrder.T (31170%num)) (@Eref VarOrder.T (31114%num))) (AddressBindings.AddressBindings.statement_by_index 143 Logic.eq_refl))).
   case:(is_zero(Store.acc 31123%num st));[exact Z31114|exact Z31170]. }
 have Z30821:is_zero(Store.acc 30821%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30821%num 31021%num 31115%num 31114%num _ (nodes 30821%num (@Emux VarOrder.T (@Eref VarOrder.T (31021%num)) (@Eref VarOrder.T (31115%num)) (@Eref VarOrder.T (31114%num))) (AddressBindings.AddressBindings.statement_by_index 142 Logic.eq_refl))).
   case:(is_zero(Store.acc 31021%num st));[exact Z31114|exact Z31115]. }
 have Z30822:is_zero(Store.acc 30822%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30822%num 30831%num 30846%num 30821%num _ (nodes 30822%num (@Emux VarOrder.T (@Eref VarOrder.T (30831%num)) (@Eref VarOrder.T (30846%num)) (@Eref VarOrder.T (30821%num))) (AddressBindings.AddressBindings.statement_by_index 141 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 30831%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z30821. }
 have Z30578:is_zero(Store.acc 30578%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30578%num 30795%num 30822%num 30821%num _ (nodes 30578%num (@Emux VarOrder.T (@Eref VarOrder.T (30795%num)) (@Eref VarOrder.T (30822%num)) (@Eref VarOrder.T (30821%num))) (AddressBindings.AddressBindings.statement_by_index 140 Logic.eq_refl))).
   case:(is_zero(Store.acc 30795%num st));[exact Z30821|exact Z30822]. }
 have Z30603:is_zero(Store.acc 30603%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30603%num 30607%num 30622%num 30578%num _ (nodes 30603%num (@Emux VarOrder.T (@Eref VarOrder.T (30607%num)) (@Eref VarOrder.T (30622%num)) (@Eref VarOrder.T (30578%num))) (AddressBindings.AddressBindings.statement_by_index 139 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 30607%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z30578. }
 have Z30579:is_zero(Store.acc 30579%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30579%num 30587%num 30603%num 30578%num _ (nodes 30579%num (@Emux VarOrder.T (@Eref VarOrder.T (30587%num)) (@Eref VarOrder.T (30603%num)) (@Eref VarOrder.T (30578%num))) (AddressBindings.AddressBindings.statement_by_index 138 Logic.eq_refl))).
   case:(is_zero(Store.acc 30587%num st));[exact Z30578|exact Z30603]. }
 have Z30329:is_zero(Store.acc 30329%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30329%num 30547%num 30579%num 30578%num _ (nodes 30329%num (@Emux VarOrder.T (@Eref VarOrder.T (30547%num)) (@Eref VarOrder.T (30579%num)) (@Eref VarOrder.T (30578%num))) (AddressBindings.AddressBindings.statement_by_index 137 Logic.eq_refl))).
   case:(is_zero(Store.acc 30547%num st));[exact Z30578|exact Z30579]. }
 have Z30354:is_zero(Store.acc 30354%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30354%num 30358%num 30373%num 30329%num _ (nodes 30354%num (@Emux VarOrder.T (@Eref VarOrder.T (30358%num)) (@Eref VarOrder.T (30373%num)) (@Eref VarOrder.T (30329%num))) (AddressBindings.AddressBindings.statement_by_index 136 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 30358%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z30329. }
 have Z30330:is_zero(Store.acc 30330%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 30330%num 30338%num 30354%num 30329%num _ (nodes 30330%num (@Emux VarOrder.T (@Eref VarOrder.T (30338%num)) (@Eref VarOrder.T (30354%num)) (@Eref VarOrder.T (30329%num))) (AddressBindings.AddressBindings.statement_by_index 135 Logic.eq_refl))).
   case:(is_zero(Store.acc 30338%num st));[exact Z30329|exact Z30354]. }
 have Z28797:is_zero(Store.acc 28797%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28797%num 30298%num 30330%num 30329%num _ (nodes 28797%num (@Emux VarOrder.T (@Eref VarOrder.T (30298%num)) (@Eref VarOrder.T (30330%num)) (@Eref VarOrder.T (30329%num))) (AddressBindings.AddressBindings.statement_by_index 134 Logic.eq_refl))).
   case:(is_zero(Store.acc 30298%num st));[exact Z30329|exact Z30330]. }
 have Z28853:is_zero(Store.acc 28853%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28853%num 28864%num 28879%num 28797%num _ (nodes 28853%num (@Emux VarOrder.T (@Eref VarOrder.T (28864%num)) (@Eref VarOrder.T (28879%num)) (@Eref VarOrder.T (28797%num))) (AddressBindings.AddressBindings.statement_by_index 133 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 28864%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z28797. }
 have Z28798:is_zero(Store.acc 28798%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28798%num 28806%num 28853%num 28797%num _ (nodes 28798%num (@Emux VarOrder.T (@Eref VarOrder.T (28806%num)) (@Eref VarOrder.T (28853%num)) (@Eref VarOrder.T (28797%num))) (AddressBindings.AddressBindings.statement_by_index 132 Logic.eq_refl))).
   case:(is_zero(Store.acc 28806%num st));[exact Z28797|exact Z28853]. }
 have Z28440:is_zero(Store.acc 28440%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28440%num 28704%num 28798%num 28797%num _ (nodes 28440%num (@Emux VarOrder.T (@Eref VarOrder.T (28704%num)) (@Eref VarOrder.T (28798%num)) (@Eref VarOrder.T (28797%num))) (AddressBindings.AddressBindings.statement_by_index 131 Logic.eq_refl))).
   case:(is_zero(Store.acc 28704%num st));[exact Z28797|exact Z28798]. }
 have Z28496:is_zero(Store.acc 28496%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28496%num 28508%num 28523%num 28440%num _ (nodes 28496%num (@Emux VarOrder.T (@Eref VarOrder.T (28508%num)) (@Eref VarOrder.T (28523%num)) (@Eref VarOrder.T (28440%num))) (AddressBindings.AddressBindings.statement_by_index 130 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 28508%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z28440. }
 have Z28441:is_zero(Store.acc 28441%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28441%num 28449%num 28496%num 28440%num _ (nodes 28441%num (@Emux VarOrder.T (@Eref VarOrder.T (28449%num)) (@Eref VarOrder.T (28496%num)) (@Eref VarOrder.T (28440%num))) (AddressBindings.AddressBindings.statement_by_index 129 Logic.eq_refl))).
   case:(is_zero(Store.acc 28449%num st));[exact Z28440|exact Z28496]. }
 have Z28129:is_zero(Store.acc 28129%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28129%num 28347%num 28441%num 28440%num _ (nodes 28129%num (@Emux VarOrder.T (@Eref VarOrder.T (28347%num)) (@Eref VarOrder.T (28441%num)) (@Eref VarOrder.T (28440%num))) (AddressBindings.AddressBindings.statement_by_index 128 Logic.eq_refl))).
   case:(is_zero(Store.acc 28347%num st));[exact Z28440|exact Z28441]. }
 have Z28154:is_zero(Store.acc 28154%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28154%num 28158%num 28173%num 28129%num _ (nodes 28154%num (@Emux VarOrder.T (@Eref VarOrder.T (28158%num)) (@Eref VarOrder.T (28173%num)) (@Eref VarOrder.T (28129%num))) (AddressBindings.AddressBindings.statement_by_index 127 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 28158%num Last ltac:(cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto).
   rewrite G. exact Z28129. }
 have Z28130:is_zero(Store.acc 28130%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 28130%num 28138%num 28154%num 28129%num _ (nodes 28130%num (@Emux VarOrder.T (@Eref VarOrder.T (28138%num)) (@Eref VarOrder.T (28154%num)) (@Eref VarOrder.T (28129%num))) (AddressBindings.AddressBindings.statement_by_index 126 Logic.eq_refl))).
   case:(is_zero(Store.acc 28138%num st));[exact Z28129|exact Z28154]. }
 have Z27882:is_zero(Store.acc 27882%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27882%num 28098%num 28130%num 28129%num _ (nodes 27882%num (@Emux VarOrder.T (@Eref VarOrder.T (28098%num)) (@Eref VarOrder.T (28130%num)) (@Eref VarOrder.T (28129%num))) (AddressBindings.AddressBindings.statement_by_index 125 Logic.eq_refl))).
   case:(is_zero(Store.acc 28098%num st));[exact Z28129|exact Z28130]. }
 have Z27883:is_zero(Store.acc 27883%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27883%num 27901%num 27916%num 27882%num _ (nodes 27883%num (@Emux VarOrder.T (@Eref VarOrder.T (27901%num)) (@Eref VarOrder.T (27916%num)) (@Eref VarOrder.T (27882%num))) (AddressBindings.AddressBindings.statement_by_index 124 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 27901%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z27882. }
 have Z27592:is_zero(Store.acc 27592%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27592%num 27790%num 27883%num 27882%num _ (nodes 27592%num (@Emux VarOrder.T (@Eref VarOrder.T (27790%num)) (@Eref VarOrder.T (27883%num)) (@Eref VarOrder.T (27882%num))) (AddressBindings.AddressBindings.statement_by_index 123 Logic.eq_refl))).
   case:(is_zero(Store.acc 27790%num st));[exact Z27882|exact Z27883]. }
 have Z27593:is_zero(Store.acc 27593%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27593%num 27601%num 27616%num 27592%num _ (nodes 27593%num (@Emux VarOrder.T (@Eref VarOrder.T (27601%num)) (@Eref VarOrder.T (27616%num)) (@Eref VarOrder.T (27592%num))) (AddressBindings.AddressBindings.statement_by_index 122 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 27601%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z27592. }
 have Z27259:is_zero(Store.acc 27259%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27259%num 27562%num 27593%num 27592%num _ (nodes 27259%num (@Emux VarOrder.T (@Eref VarOrder.T (27562%num)) (@Eref VarOrder.T (27593%num)) (@Eref VarOrder.T (27592%num))) (AddressBindings.AddressBindings.statement_by_index 121 Logic.eq_refl))).
   case:(is_zero(Store.acc 27562%num st));[exact Z27592|exact Z27593]. }
 have Z27260:is_zero(Store.acc 27260%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 27260%num 27280%num 27295%num 27259%num _ (nodes 27260%num (@Emux VarOrder.T (@Eref VarOrder.T (27280%num)) (@Eref VarOrder.T (27295%num)) (@Eref VarOrder.T (27259%num))) (AddressBindings.AddressBindings.statement_by_index 120 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 27280%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z27259. }
 have Z26875:is_zero(Store.acc 26875%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 26875%num 27167%num 27260%num 27259%num _ (nodes 26875%num (@Emux VarOrder.T (@Eref VarOrder.T (27167%num)) (@Eref VarOrder.T (27260%num)) (@Eref VarOrder.T (27259%num))) (AddressBindings.AddressBindings.statement_by_index 119 Logic.eq_refl))).
   case:(is_zero(Store.acc 27167%num st));[exact Z27259|exact Z27260]. }
 have Z26876:is_zero(Store.acc 26876%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 26876%num 26919%num 26934%num 26875%num _ (nodes 26876%num (@Emux VarOrder.T (@Eref VarOrder.T (26919%num)) (@Eref VarOrder.T (26934%num)) (@Eref VarOrder.T (26875%num))) (AddressBindings.AddressBindings.statement_by_index 118 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 26919%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z26875. }
 have Z24870:is_zero(Store.acc 24870%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24870%num 26844%num 26876%num 26875%num _ (nodes 24870%num (@Emux VarOrder.T (@Eref VarOrder.T (26844%num)) (@Eref VarOrder.T (26876%num)) (@Eref VarOrder.T (26875%num))) (AddressBindings.AddressBindings.statement_by_index 117 Logic.eq_refl))).
   case:(is_zero(Store.acc 26844%num st));[exact Z26875|exact Z26876]. }
 have Z24871:is_zero(Store.acc 24871%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24871%num 24890%num 24905%num 24870%num _ (nodes 24871%num (@Emux VarOrder.T (@Eref VarOrder.T (24890%num)) (@Eref VarOrder.T (24905%num)) (@Eref VarOrder.T (24870%num))) (AddressBindings.AddressBindings.statement_by_index 116 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 24890%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z24870. }
 have Z24579:is_zero(Store.acc 24579%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24579%num 24778%num 24871%num 24870%num _ (nodes 24579%num (@Emux VarOrder.T (@Eref VarOrder.T (24778%num)) (@Eref VarOrder.T (24871%num)) (@Eref VarOrder.T (24870%num))) (AddressBindings.AddressBindings.statement_by_index 115 Logic.eq_refl))).
   case:(is_zero(Store.acc 24778%num st));[exact Z24870|exact Z24871]. }
 have Z24580:is_zero(Store.acc 24580%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24580%num 24589%num 24604%num 24579%num _ (nodes 24580%num (@Emux VarOrder.T (@Eref VarOrder.T (24589%num)) (@Eref VarOrder.T (24604%num)) (@Eref VarOrder.T (24579%num))) (AddressBindings.AddressBindings.statement_by_index 114 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 24589%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z24579. }
 have Z24296:is_zero(Store.acc 24296%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24296%num 24549%num 24580%num 24579%num _ (nodes 24296%num (@Emux VarOrder.T (@Eref VarOrder.T (24549%num)) (@Eref VarOrder.T (24580%num)) (@Eref VarOrder.T (24579%num))) (AddressBindings.AddressBindings.statement_by_index 113 Logic.eq_refl))).
   case:(is_zero(Store.acc 24549%num st));[exact Z24579|exact Z24580]. }
 have Z24297:is_zero(Store.acc 24297%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 24297%num 24318%num 24333%num 24296%num _ (nodes 24297%num (@Emux VarOrder.T (@Eref VarOrder.T (24318%num)) (@Eref VarOrder.T (24333%num)) (@Eref VarOrder.T (24296%num))) (AddressBindings.AddressBindings.statement_by_index 112 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 24318%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z24296. }
 have Z23936:is_zero(Store.acc 23936%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 23936%num 24204%num 24297%num 24296%num _ (nodes 23936%num (@Emux VarOrder.T (@Eref VarOrder.T (24204%num)) (@Eref VarOrder.T (24297%num)) (@Eref VarOrder.T (24296%num))) (AddressBindings.AddressBindings.statement_by_index 111 Logic.eq_refl))).
   case:(is_zero(Store.acc 24204%num st));[exact Z24296|exact Z24297]. }
 have Z23937:is_zero(Store.acc 23937%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 23937%num 23980%num 23995%num 23936%num _ (nodes 23937%num (@Emux VarOrder.T (@Eref VarOrder.T (23980%num)) (@Eref VarOrder.T (23995%num)) (@Eref VarOrder.T (23936%num))) (AddressBindings.AddressBindings.statement_by_index 110 Logic.eq_refl))).
   have G:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ 23980%num First ltac:(cbn[AddressGates.AddressGates.gates List.In];tauto).
   rewrite G. exact Z23936. }
 have Z14713:is_zero(Store.acc 14713%num st)=true.
 { refine(AddressCone.AddressCone.mux_zero 14713%num 23905%num 23937%num 23936%num _ (nodes 14713%num (@Emux VarOrder.T (@Eref VarOrder.T (23905%num)) (@Eref VarOrder.T (23937%num)) (@Eref VarOrder.T (23936%num))) (AddressBindings.AddressBindings.statement_by_index 109 Logic.eq_refl))).
   case:(is_zero(Store.acc 23905%num st));[exact Z23936|exact Z23937]. }
 exact Z14713.
Qed.
End Actual.
End AddressPaths.
