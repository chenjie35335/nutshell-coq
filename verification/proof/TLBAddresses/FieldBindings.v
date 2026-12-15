From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic NutCoreSegmentCertificates OriginalX0Assertion LoRFRegisterFacts TLBRegisterProjection ActualFlatEdgeView ActualRegisterLane DUTFrontendOpcodeBindings.
From NutProof Require Import FastLoSegments.
Module FieldBindings.

Inductive kind:=F86|F87|F88|F89|F90|F91|F92|F93|F95|F96|F97.
Definition reg k:VarOrder.T:=match k with
| F86=>8842%num
| F87=>8844%num
| F88=>8846%num
| F89=>8848%num
| F90=>8850%num
| F91=>8852%num
| F92=>8854%num
| F93=>8856%num
| F95=>8860%num
| F96=>8862%num
| F97=>8864%num end.
Definition next_node k:VarOrder.T:=match k with
| F86=>8841%num
| F87=>8843%num
| F88=>8845%num
| F89=>8847%num
| F90=>8849%num
| F91=>8851%num
| F92=>8853%num
| F93=>8855%num
| F95=>8859%num
| F96=>8861%num
| F97=>8863%num end.
Definition width k:nat:=match k with
| F86=>7
| F87=>64
| F88=>64
| F89=>1
| F90=>7
| F91=>64
| F92=>64
| F93=>1
| F95=>64
| F96=>64
| F97=>1 end.
Definition decl_index k:nat:=match k with
| F86=>55290
| F87=>55285
| F88=>55280
| F89=>55275
| F90=>55270
| F91=>55265
| F92=>55260
| F93=>55255
| F95=>55245
| F96=>55240
| F97=>55235 end.
Definition drive_index k:nat:=match k with
| F86=>55718
| F87=>55717
| F88=>55716
| F89=>55715
| F90=>55714
| F91=>55713
| F92=>55712
| F93=>55711
| F95=>55709
| F96=>55708
| F97=>55707 end.
Definition reset (k:kind):=8604%num.
Definition clock (k:kind):=8605%num.
Definition driver k:fexpr VarOrder.T:=@Emux VarOrder.T(@Eref VarOrder.T(reset k))(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T(next_node k)).
Definition decl_prefix k:=take(decl_index k)lo_module_0_stmts.
Definition decl_suffix k:=drop(decl_index k).+1 lo_module_0_stmts.
Definition drive_prefix k:=take(drive_index k)lo_module_0_stmts.
Definition drive_suffix k:=drop(drive_index k).+1 lo_module_0_stmts.
Definition positions:seq nat:=[::55961;55798;56618;64684;63937;61527;60742;60580;60120;59704;60051;55705;55330;55317;55704;55329;55315;55703;55328;55313;55702;55327;55698;55326;55309;55697;55325;55307;55696;55324;55305;55695;55323;55690;55321;55299;55689;55320;55297;55688;55319].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_55961;lo_module_0_stmt_55798;lo_module_0_stmt_56618;lo_module_0_stmt_64684;lo_module_0_stmt_63937;lo_module_0_stmt_61527;lo_module_0_stmt_60742;lo_module_0_stmt_60580;lo_module_0_stmt_60120;lo_module_0_stmt_59704;lo_module_0_stmt_60051;lo_module_0_stmt_55705;lo_module_0_stmt_55330;lo_module_0_stmt_55317;lo_module_0_stmt_55704;lo_module_0_stmt_55329;lo_module_0_stmt_55315;lo_module_0_stmt_55703;lo_module_0_stmt_55328;lo_module_0_stmt_55313;lo_module_0_stmt_55702;lo_module_0_stmt_55327;lo_module_0_stmt_55698;lo_module_0_stmt_55326;lo_module_0_stmt_55309;lo_module_0_stmt_55697;lo_module_0_stmt_55325;lo_module_0_stmt_55307;lo_module_0_stmt_55696;lo_module_0_stmt_55324;lo_module_0_stmt_55305;lo_module_0_stmt_55695;lo_module_0_stmt_55323;lo_module_0_stmt_55690;lo_module_0_stmt_55321;lo_module_0_stmt_55299;lo_module_0_stmt_55689;lo_module_0_stmt_55320;lo_module_0_stmt_55297;lo_module_0_stmt_55688;lo_module_0_stmt_55319].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition fields:seq(VarOrder.T*fgtyp):=[::(4298%num,Fuint 3)].
Lemma initial_types:all(fun f=>TE.vtyp f.1(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)==f.2)fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma type_frames:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma decl_nth k:nth(@Sskip VarOrder.T)lo_module_0_stmts(decl_index k)=@Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(reg k)(width k)(clock k)).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma drive_nth k:nth(@Sskip VarOrder.T)lo_module_0_stmts(drive_index k)=@Sfcnct VarOrder.T(reg k)(driver k).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma decl_bound k:decl_index k<size lo_module_0_stmts.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma drive_bound k:drive_index k<size lo_module_0_stmts.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma is_reg k:reg k\in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma decl_before k:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside(reg k))(decl_prefix k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma decl_after k:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside(reg k))(decl_suffix k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma drive_after k:all(register_outside(reg k))(drive_suffix k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma initial_known k:reg k\in nut_initial_known.
Proof. destruct k;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp nut_pending nut_initial_known.
Lemma decl_split k:lo_module_0_stmts=decl_prefix k++(@Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(reg k)(width k)(clock k)))::decl_suffix k.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _(@Sskip VarOrder.T)_ _(decl_bound k))(decl_nth k). reflexivity. Qed.
Lemma drive_split k:lo_module_0_stmts=drive_prefix k++(@Sfcnct VarOrder.T(reg k)(driver k))::drive_suffix k.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _(@Sskip VarOrder.T)_ _(drive_bound k))(drive_nth k). reflexivity. Qed.
Lemma pending_frame k:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(reg k))nut_pending.
Proof. apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member. exact(nut_pending_targets_disjoint_initial_known(reg k)Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known k))). Qed.
Lemma pending st:List.In st statements->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -slice in Member. apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions);last exact Member. move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds In).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Lemma field_type{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof. move=>Member. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter NutCoreSegmentCertificates.nut_segment_declarations_correct. move/eqP:(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member)=>Initial. exact Initial.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member).
Qed.
End FieldBindings.
