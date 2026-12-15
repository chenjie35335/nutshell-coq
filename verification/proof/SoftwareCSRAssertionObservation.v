From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances FastLoSegments NutCoreSegmentCertificates.
From NutProof Require DUTSoftwareCSRBindings ReferenceSoftwareCSRBindings DUTFrontendOpcodeBindings ReferenceMemoryZeroWriteValues MscratchWriteOwnerZero UIntNodeEquality GPRPhaseOriginalBindings GPRPhaseOriginalInitial.
Module SoftwareCSRAssertionObservation.








Inductive row:=Satp19|SScratch20|MIE22|MIE34|STVec26|SCounterEn28|MIDeleg29|MEDeleg30|MCounterEn36|MTVec37|MScratch38.
Definition owner(k:row):NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.kind:=match k with
|Satp19=>NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp
|SScratch20=>NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SScratch
|MIE22=>NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIE
|MIE34=>NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIE
|STVec26=>NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.STVec
|SCounterEn28=>NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SCounterEn
|MIDeleg29=>NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIDeleg
|MEDeleg30=>NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg
|MCounterEn36=>NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MCounterEn
|MTVec37=>NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MTVec
|MScratch38=>NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MScratch end.
Definition number(k:row):nat:=match k with
|Satp19=>19
|SScratch20=>20
|MIE22=>22
|MIE34=>34
|STVec26=>26
|SCounterEn28=>28
|MIDeleg29=>29
|MEDeleg30=>30
|MCounterEn36=>36
|MTVec37=>37
|MScratch38=>38 end.
Definition dut(k:row):VarOrder.T:=match k with
|Satp19=>8487%num
|SScratch20=>8489%num
|MIE22=>8509%num
|MIE34=>8509%num
|STVec26=>8495%num
|SCounterEn28=>8499%num
|MIDeleg29=>8513%num
|MEDeleg30=>8515%num
|MCounterEn36=>8517%num
|MTVec37=>8519%num
|MScratch38=>8521%num end.
Definition predicate(k:row):VarOrder.T:=match k with
|Satp19=>8654%num
|SScratch20=>8656%num
|MIE22=>8660%num
|MIE34=>8684%num
|STVec26=>8668%num
|SCounterEn28=>8672%num
|MIDeleg29=>8674%num
|MEDeleg30=>8676%num
|MCounterEn36=>8688%num
|MTVec37=>8690%num
|MScratch38=>8692%num end.
Definition guard(k:row):VarOrder.T:=match k with
|Satp19=>8655%num
|SScratch20=>8657%num
|MIE22=>8661%num
|MIE34=>8685%num
|STVec26=>8669%num
|SCounterEn28=>8673%num
|MIDeleg29=>8675%num
|MEDeleg30=>8677%num
|MCounterEn36=>8689%num
|MTVec37=>8691%num
|MScratch38=>8693%num end.
Definition enable(k:row):fexpr VarOrder.T:=match k with
|Satp19=>lo_assert_19_enable
|SScratch20=>lo_assert_20_enable
|MIE22=>lo_assert_22_enable
|MIE34=>lo_assert_34_enable
|STVec26=>lo_assert_26_enable
|SCounterEn28=>lo_assert_28_enable
|MIDeleg29=>lo_assert_29_enable
|MEDeleg30=>lo_assert_30_enable
|MCounterEn36=>lo_assert_36_enable
|MTVec37=>lo_assert_37_enable
|MScratch38=>lo_assert_38_enable end.
Definition original(k:row)choices phase states:Prop:=match k with
|Satp19=>lo_assert_backend_wbu_checker_assert_78_19 choices phase states
|SScratch20=>lo_assert_backend_wbu_checker_assert_77_20 choices phase states
|MIE22=>lo_assert_backend_wbu_checker_assert_75_22 choices phase states
|MIE34=>lo_assert_backend_wbu_checker_assert_63_34 choices phase states
|STVec26=>lo_assert_backend_wbu_checker_assert_71_26 choices phase states
|SCounterEn28=>lo_assert_backend_wbu_checker_assert_69_28 choices phase states
|MIDeleg29=>lo_assert_backend_wbu_checker_assert_68_29 choices phase states
|MEDeleg30=>lo_assert_backend_wbu_checker_assert_67_30 choices phase states
|MCounterEn36=>lo_assert_backend_wbu_checker_assert_61_36 choices phase states
|MTVec37=>lo_assert_backend_wbu_checker_assert_60_37 choices phase states
|MScratch38=>lo_assert_backend_wbu_checker_assert_59_38 choices phase states end.
Definition positions:seq nat:=[::21355;21356;21357;21358;21359;21361;21366;21368;21371;21372;21418;21419;21420;21421;21422;21424;21429;21431;21434;21435;21864;21865;21866;21867;21868;21870;21875;21877;21880;21881;55542;55546;55550;55558;55574;55578;55582;55590;55606;55614;55618;55829;55830;55831;55832;55833;55835;55840;55842;55845;55846;55918;55919;55920;55921;55922;55924;55929;55931;55934;55935;56247;56248;56249;56250;56251;56253;56258;56260;56263;56264;56686;56687;56688;56689;56690;56692;56697;56699;56702;56703].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_21355;lo_module_0_stmt_21356;lo_module_0_stmt_21357;lo_module_0_stmt_21358;lo_module_0_stmt_21359;lo_module_0_stmt_21361;lo_module_0_stmt_21366;lo_module_0_stmt_21368;lo_module_0_stmt_21371;lo_module_0_stmt_21372;lo_module_0_stmt_21418;lo_module_0_stmt_21419;lo_module_0_stmt_21420;lo_module_0_stmt_21421;lo_module_0_stmt_21422;lo_module_0_stmt_21424;lo_module_0_stmt_21429;lo_module_0_stmt_21431;lo_module_0_stmt_21434;lo_module_0_stmt_21435;lo_module_0_stmt_21864;lo_module_0_stmt_21865;lo_module_0_stmt_21866;lo_module_0_stmt_21867;lo_module_0_stmt_21868;lo_module_0_stmt_21870;lo_module_0_stmt_21875;lo_module_0_stmt_21877;lo_module_0_stmt_21880;lo_module_0_stmt_21881;lo_module_0_stmt_55542;lo_module_0_stmt_55546;lo_module_0_stmt_55550;lo_module_0_stmt_55558;lo_module_0_stmt_55574;lo_module_0_stmt_55578;lo_module_0_stmt_55582;lo_module_0_stmt_55590;lo_module_0_stmt_55606;lo_module_0_stmt_55614;lo_module_0_stmt_55618;lo_module_0_stmt_55829;lo_module_0_stmt_55830;lo_module_0_stmt_55831;lo_module_0_stmt_55832;lo_module_0_stmt_55833;lo_module_0_stmt_55835;lo_module_0_stmt_55840;lo_module_0_stmt_55842;lo_module_0_stmt_55845;lo_module_0_stmt_55846;lo_module_0_stmt_55918;lo_module_0_stmt_55919;lo_module_0_stmt_55920;lo_module_0_stmt_55921;lo_module_0_stmt_55922;lo_module_0_stmt_55924;lo_module_0_stmt_55929;lo_module_0_stmt_55931;lo_module_0_stmt_55934;lo_module_0_stmt_55935;lo_module_0_stmt_56247;lo_module_0_stmt_56248;lo_module_0_stmt_56249;lo_module_0_stmt_56250;lo_module_0_stmt_56251;lo_module_0_stmt_56253;lo_module_0_stmt_56258;lo_module_0_stmt_56260;lo_module_0_stmt_56263;lo_module_0_stmt_56264;lo_module_0_stmt_56686;lo_module_0_stmt_56687;lo_module_0_stmt_56688;lo_module_0_stmt_56689;lo_module_0_stmt_56690;lo_module_0_stmt_56692;lo_module_0_stmt_56697;lo_module_0_stmt_56699;lo_module_0_stmt_56702;lo_module_0_stmt_56703].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition wires:seq(VarOrder.T*fgtyp):=[::(8487%num,Fuint 64);(8489%num,Fuint 64);(8509%num,Fuint 64);(8509%num,Fuint 64);(8495%num,Fuint 64);(8499%num,Fuint 64);(8513%num,Fuint 64);(8515%num,Fuint 64);(8517%num,Fuint 64);(8519%num,Fuint 64);(8521%num,Fuint 64);(8945%num,Fuint 64);(8948%num,Fuint 64);(8954%num,Fuint 64);(8954%num,Fuint 64);(8966%num,Fuint 64);(8972%num,Fuint 64);(8975%num,Fuint 64);(8978%num,Fuint 64);(8994%num,Fuint 64);(8997%num,Fuint 64);(9000%num,Fuint 64)].
Lemma initial_wires:all(fun f=>TE.vtyp f.1(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)==f.2)wires=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frame_wires:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)wires=true.
Proof. vm_compute;reflexivity. Qed.
Lemma canonical_predicates k:GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_field(predicate k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma canonical_guards k:GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_field(guard k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma original_shape k choices phase states:original k choices phase states=
 LoFormalVerification.LoFormalVerification.all_instances generated_lo_circuit 0%num(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states.
Proof. destruct k;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pending st:List.In st statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Ltac member:=apply pending;cbn[statements List.In];tauto.
Lemma wire_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)wires ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>In. apply(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   move/eqP:(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_wires In)=>Found. exact Found.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frame_wires In).
Qed.
Theorem delayed_observed_zero {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target(owner k)true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Current. have Zero:is_zero(Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target(owner k)true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Current;exact(zeros_is_zero 64).
 have Out:is_zero(Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { destruct k;cbn[owner NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.reg dut]in Zero|-*.
 - have Z42007:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42007%num 41868%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42007%num (@Eref VarOrder.T (41868%num)) ltac:(member)).
   have Z41636:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41636%num 42007%num Z42007(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41636%num (@Eref VarOrder.T (42007%num)) ltac:(member)).
   have Z8229:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8229%num 41636%num Z41636(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8229%num (@Eref VarOrder.T (41636%num)) ltac:(member)).
   have Z7711:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7711%num 8229%num Z8229(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7711%num (@Eref VarOrder.T (8229%num)) ltac:(member)).
   have Z7712:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7712%num 7711%num Z7711(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7712%num (@Eref VarOrder.T (7711%num)) ltac:(member)).
   have Z8486:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8486%num 7712%num Z7712(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8486%num (@Eref VarOrder.T (7712%num)) ltac:(member)).
   have Z8487:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8487%num 8486%num Z8486(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8487%num (@Eref VarOrder.T (8486%num)) ltac:(member)).
   exact Z8487.
 - have Z42008:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42008%num 41870%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42008%num (@Eref VarOrder.T (41870%num)) ltac:(member)).
   have Z41637:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41637%num 42008%num Z42008(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41637%num (@Eref VarOrder.T (42008%num)) ltac:(member)).
   have Z8230:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8230%num 41637%num Z41637(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8230%num (@Eref VarOrder.T (41637%num)) ltac:(member)).
   have Z7713:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7713%num 8230%num Z8230(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7713%num (@Eref VarOrder.T (8230%num)) ltac:(member)).
   have Z7714:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7714%num 7713%num Z7713(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7714%num (@Eref VarOrder.T (7713%num)) ltac:(member)).
   have Z8488:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8488%num 7714%num Z7714(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8488%num (@Eref VarOrder.T (7714%num)) ltac:(member)).
   have Z8489:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8489%num 8488%num Z8488(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8489%num (@Eref VarOrder.T (8488%num)) ltac:(member)).
   exact Z8489.
 - have Z42018:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42018%num 41888%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42018%num (@Eref VarOrder.T (41888%num)) ltac:(member)).
   have Z41647:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41647%num 42018%num Z42018(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41647%num (@Eref VarOrder.T (42018%num)) ltac:(member)).
   have Z8240:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8240%num 41647%num Z41647(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8240%num (@Eref VarOrder.T (41647%num)) ltac:(member)).
   have Z7733:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7733%num 8240%num Z8240(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7733%num (@Eref VarOrder.T (8240%num)) ltac:(member)).
   have Z7734:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7734%num 7733%num Z7733(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7734%num (@Eref VarOrder.T (7733%num)) ltac:(member)).
   have Z8508:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8508%num 7734%num Z7734(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8508%num (@Eref VarOrder.T (7734%num)) ltac:(member)).
   have Z8509:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8509%num 8508%num Z8508(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8509%num (@Eref VarOrder.T (8508%num)) ltac:(member)).
   exact Z8509.
 - have Z42018:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42018%num 41888%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42018%num (@Eref VarOrder.T (41888%num)) ltac:(member)).
   have Z41647:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41647%num 42018%num Z42018(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41647%num (@Eref VarOrder.T (42018%num)) ltac:(member)).
   have Z8240:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8240%num 41647%num Z41647(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8240%num (@Eref VarOrder.T (41647%num)) ltac:(member)).
   have Z7733:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7733%num 8240%num Z8240(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7733%num (@Eref VarOrder.T (8240%num)) ltac:(member)).
   have Z7734:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7734%num 7733%num Z7733(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7734%num (@Eref VarOrder.T (7733%num)) ltac:(member)).
   have Z8508:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8508%num 7734%num Z7734(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8508%num (@Eref VarOrder.T (7734%num)) ltac:(member)).
   have Z8509:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8509%num 8508%num Z8508(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8509%num (@Eref VarOrder.T (8508%num)) ltac:(member)).
   exact Z8509.
 - have Z42011:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42011%num 41876%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42011%num (@Eref VarOrder.T (41876%num)) ltac:(member)).
   have Z41640:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41640%num 42011%num Z42011(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41640%num (@Eref VarOrder.T (42011%num)) ltac:(member)).
   have Z8233:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8233%num 41640%num Z41640(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8233%num (@Eref VarOrder.T (41640%num)) ltac:(member)).
   have Z7719:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7719%num 8233%num Z8233(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7719%num (@Eref VarOrder.T (8233%num)) ltac:(member)).
   have Z7720:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7720%num 7719%num Z7719(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7720%num (@Eref VarOrder.T (7719%num)) ltac:(member)).
   have Z8494:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8494%num 7720%num Z7720(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8494%num (@Eref VarOrder.T (7720%num)) ltac:(member)).
   have Z8495:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8495%num 8494%num Z8494(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8495%num (@Eref VarOrder.T (8494%num)) ltac:(member)).
   exact Z8495.
 - have Z42013:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42013%num 41880%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42013%num (@Eref VarOrder.T (41880%num)) ltac:(member)).
   have Z41642:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41642%num 42013%num Z42013(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41642%num (@Eref VarOrder.T (42013%num)) ltac:(member)).
   have Z8235:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8235%num 41642%num Z41642(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8235%num (@Eref VarOrder.T (41642%num)) ltac:(member)).
   have Z7723:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7723%num 8235%num Z8235(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7723%num (@Eref VarOrder.T (8235%num)) ltac:(member)).
   have Z7724:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7724%num 7723%num Z7723(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7724%num (@Eref VarOrder.T (7723%num)) ltac:(member)).
   have Z8498:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8498%num 7724%num Z7724(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8498%num (@Eref VarOrder.T (7724%num)) ltac:(member)).
   have Z8499:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8499%num 8498%num Z8498(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8499%num (@Eref VarOrder.T (8498%num)) ltac:(member)).
   exact Z8499.
 - have Z42020:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42020%num 41892%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42020%num (@Eref VarOrder.T (41892%num)) ltac:(member)).
   have Z41649:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41649%num 42020%num Z42020(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41649%num (@Eref VarOrder.T (42020%num)) ltac:(member)).
   have Z8242:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8242%num 41649%num Z41649(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8242%num (@Eref VarOrder.T (41649%num)) ltac:(member)).
   have Z7737:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7737%num 8242%num Z8242(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7737%num (@Eref VarOrder.T (8242%num)) ltac:(member)).
   have Z7738:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7738%num 7737%num Z7737(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7738%num (@Eref VarOrder.T (7737%num)) ltac:(member)).
   have Z8512:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8512%num 7738%num Z7738(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8512%num (@Eref VarOrder.T (7738%num)) ltac:(member)).
   have Z8513:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8513%num 8512%num Z8512(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8513%num (@Eref VarOrder.T (8512%num)) ltac:(member)).
   exact Z8513.
 - have Z42021:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42021%num 41894%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42021%num (@Eref VarOrder.T (41894%num)) ltac:(member)).
   have Z41650:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41650%num 42021%num Z42021(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41650%num (@Eref VarOrder.T (42021%num)) ltac:(member)).
   have Z8243:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8243%num 41650%num Z41650(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8243%num (@Eref VarOrder.T (41650%num)) ltac:(member)).
   have Z7739:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7739%num 8243%num Z8243(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7739%num (@Eref VarOrder.T (8243%num)) ltac:(member)).
   have Z7740:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7740%num 7739%num Z7739(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7740%num (@Eref VarOrder.T (7739%num)) ltac:(member)).
   have Z8514:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8514%num 7740%num Z7740(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8514%num (@Eref VarOrder.T (7740%num)) ltac:(member)).
   have Z8515:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8515%num 8514%num Z8514(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8515%num (@Eref VarOrder.T (8514%num)) ltac:(member)).
   exact Z8515.
 - have Z42022:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42022%num 41896%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42022%num (@Eref VarOrder.T (41896%num)) ltac:(member)).
   have Z41651:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41651%num 42022%num Z42022(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41651%num (@Eref VarOrder.T (42022%num)) ltac:(member)).
   have Z8244:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8244%num 41651%num Z41651(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8244%num (@Eref VarOrder.T (41651%num)) ltac:(member)).
   have Z7741:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7741%num 8244%num Z8244(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7741%num (@Eref VarOrder.T (8244%num)) ltac:(member)).
   have Z7742:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7742%num 7741%num Z7741(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7742%num (@Eref VarOrder.T (7741%num)) ltac:(member)).
   have Z8516:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8516%num 7742%num Z7742(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8516%num (@Eref VarOrder.T (7742%num)) ltac:(member)).
   have Z8517:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8517%num 8516%num Z8516(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8517%num (@Eref VarOrder.T (8516%num)) ltac:(member)).
   exact Z8517.
 - have Z42023:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42023%num 41898%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42023%num (@Eref VarOrder.T (41898%num)) ltac:(member)).
   have Z41652:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41652%num 42023%num Z42023(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41652%num (@Eref VarOrder.T (42023%num)) ltac:(member)).
   have Z8245:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8245%num 41652%num Z41652(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8245%num (@Eref VarOrder.T (41652%num)) ltac:(member)).
   have Z7743:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7743%num 8245%num Z8245(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7743%num (@Eref VarOrder.T (8245%num)) ltac:(member)).
   have Z7744:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7744%num 7743%num Z7743(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7744%num (@Eref VarOrder.T (7743%num)) ltac:(member)).
   have Z8518:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8518%num 7744%num Z7744(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8518%num (@Eref VarOrder.T (7744%num)) ltac:(member)).
   have Z8519:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8519%num 8518%num Z8518(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8519%num (@Eref VarOrder.T (8518%num)) ltac:(member)).
   exact Z8519.
 - have Z42024:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42024%num 41900%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42024%num (@Eref VarOrder.T (41900%num)) ltac:(member)).
   have Z41653:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41653%num 42024%num Z42024(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41653%num (@Eref VarOrder.T (42024%num)) ltac:(member)).
   have Z8246:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8246%num 41653%num Z41653(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8246%num (@Eref VarOrder.T (41653%num)) ltac:(member)).
   have Z7745:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7745%num 8246%num Z8246(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7745%num (@Eref VarOrder.T (8246%num)) ltac:(member)).
   have Z7746:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7746%num 7745%num Z7745(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7746%num (@Eref VarOrder.T (7745%num)) ltac:(member)).
   have Z8520:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8520%num 7746%num Z7746(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8520%num (@Eref VarOrder.T (7746%num)) ltac:(member)).
   have Z8521:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8521%num 8520%num Z8520(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8521%num (@Eref VarOrder.T (8520%num)) ltac:(member)).
   exact Z8521.
 }
 have WireType:=wire_type view(dut k)(Fuint 64)ltac:(destruct k;cbn[dut wires List.In];tauto).
 have Shape:size(Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
 { destruct k;cbn[dut]in WireType|-*.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8487%num 8486%num 64 ltac:(member)WireType.
   by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8489%num 8488%num 64 ltac:(member)WireType.
   by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8509%num 8508%num 64 ltac:(member)WireType.
   by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8509%num 8508%num 64 ltac:(member)WireType.
   by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8495%num 8494%num 64 ltac:(member)WireType.
   by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8499%num 8498%num 64 ltac:(member)WireType.
   by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8513%num 8512%num 64 ltac:(member)WireType.
   by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8515%num 8514%num 64 ltac:(member)WireType.
   by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8517%num 8516%num 64 ltac:(member)WireType.
   by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8519%num 8518%num 64 ltac:(member)WireType.
   by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8521%num 8520%num 64 ltac:(member)WireType.
   by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have Word:=is_zero_zeros Out. by rewrite Shape in Word.
Qed.
Theorem original_from_zero {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target(owner k)true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->Store.acc(NutProof.ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.output(owner k))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->original k choices phase states.
Proof.
 move=>DUT Ref. have DZero:=delayed_observed_zero view k DUT.
 have DT:=wire_type view(dut k)(Fuint 64)ltac:(destruct k;cbn[dut wires List.In];tauto).
 have RT:=wire_type view(NutProof.ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.output(owner k))(Fuint 64)ltac:(destruct k;cbn[owner NutProof.ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.output wires List.In];tauto).
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(predicate k)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T(dut k))(@Eref VarOrder.T(NutProof.ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.output(owner k))))ltac:(apply pending;destruct k;cbn[predicate dut owner NutProof.ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.output statements List.In];tauto).
 have Equal:Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(NutProof.ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.output(owner k))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)by rewrite DZero Ref.
 have Predicate:=UIntNodeEquality.UIntNodeEquality.equal_node choices phase[::]_ _(predicate k)(dut k)(NutProof.ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.output(owner k))64 DT RT Equal Node.
 rewrite original_shape. apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states x0_top_lookup x0_instance_free)).
 rewrite(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view). move=>_. split.
 - exact(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type _(canonical_predicates k)).
 - change(Some(Store.acc(predicate k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Some[::true]). by rewrite Predicate.
Qed.
End SoftwareCSRAssertionObservation.
Print Assumptions SoftwareCSRAssertionObservation.original_from_zero.
