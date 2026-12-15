From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel NutCoreStatic OriginalX0Assertion LoRFRegisterFacts TLBRegisterProjection.
From NutProof Require DUTFrontendOpcodeBindings DUTPMPHoldBindings MscratchHistoryFrames.
Module ReferencePMPBindings.


Definition reg(k:NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.kind):VarOrder.T:=match k with
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr3=>9633%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr2=>9635%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr1=>9637%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr0=>9639%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg3=>9641%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg2=>9643%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg1=>9645%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg0=>9647%num end.
Definition root(k:NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.kind):VarOrder.T:=match k with
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr3=>14552%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr2=>14553%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr1=>14554%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr0=>14555%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg3=>14556%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg2=>14557%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg1=>14558%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg0=>14559%num end.
Definition old(k:NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.kind):VarOrder.T:=match k with
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr3=>14622%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr2=>14624%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr1=>14626%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr0=>14628%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg3=>14630%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg2=>14632%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg1=>14634%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg0=>14636%num end.
Definition seed(k:NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.kind):VarOrder.T:=match k with
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr3=>9785%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr2=>9787%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr1=>9789%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr0=>9791%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg3=>9793%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg2=>9795%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg1=>9797%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg0=>9799%num end.
Definition alias(k:NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.kind):VarOrder.T:=match k with
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr3=>9784%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr2=>9786%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr1=>9788%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr0=>9790%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg3=>9792%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg2=>9794%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg1=>9796%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg0=>9798%num end.
Definition output(k:NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.kind):VarOrder.T:=match k with
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr3=>8921%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr2=>8924%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr1=>8927%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr0=>8930%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg3=>8933%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg2=>8936%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg1=>8939%num
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg0=>8942%num end.
Definition positions:seq nat:=[::44234;44236;44238;44240;44242;44244;44246;44248;46516;46517;46518;46519;46520;46521;46522;46523;47435;47436;47437;47438;47439;47440;47441;47442;48354;48355;48356;48357;48358;48359;48360;48361;49281;49282;49283;49284;49285;49286;49287;49288;50200;50201;50202;50203;50204;50205;50206;50207;51119;51120;51121;51122;51123;51124;51125;51126;51702;51703;51704;51705;51706;51707;51708;51709;51771;51772;51773;51774;51775;51776;51777;51778;54085;54086;54087;54088;54089;54090;54091;54092;54296;54297;54298;54299;54300;54301;54302;54303;54304;54305;54306;54307;54308;54309;54310;54311;54512;54513;54514;54515;54516;54517;54518;54519;54668;54669;54670;54671;54672;54673;54674;54675].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_44234;lo_module_0_stmt_44236;lo_module_0_stmt_44238;lo_module_0_stmt_44240;lo_module_0_stmt_44242;lo_module_0_stmt_44244;lo_module_0_stmt_44246;lo_module_0_stmt_44248;lo_module_0_stmt_46516;lo_module_0_stmt_46517;lo_module_0_stmt_46518;lo_module_0_stmt_46519;lo_module_0_stmt_46520;lo_module_0_stmt_46521;lo_module_0_stmt_46522;lo_module_0_stmt_46523;lo_module_0_stmt_47435;lo_module_0_stmt_47436;lo_module_0_stmt_47437;lo_module_0_stmt_47438;lo_module_0_stmt_47439;lo_module_0_stmt_47440;lo_module_0_stmt_47441;lo_module_0_stmt_47442;lo_module_0_stmt_48354;lo_module_0_stmt_48355;lo_module_0_stmt_48356;lo_module_0_stmt_48357;lo_module_0_stmt_48358;lo_module_0_stmt_48359;lo_module_0_stmt_48360;lo_module_0_stmt_48361;lo_module_0_stmt_49281;lo_module_0_stmt_49282;lo_module_0_stmt_49283;lo_module_0_stmt_49284;lo_module_0_stmt_49285;lo_module_0_stmt_49286;lo_module_0_stmt_49287;lo_module_0_stmt_49288;lo_module_0_stmt_50200;lo_module_0_stmt_50201;lo_module_0_stmt_50202;lo_module_0_stmt_50203;lo_module_0_stmt_50204;lo_module_0_stmt_50205;lo_module_0_stmt_50206;lo_module_0_stmt_50207;lo_module_0_stmt_51119;lo_module_0_stmt_51120;lo_module_0_stmt_51121;lo_module_0_stmt_51122;lo_module_0_stmt_51123;lo_module_0_stmt_51124;lo_module_0_stmt_51125;lo_module_0_stmt_51126;lo_module_0_stmt_51702;lo_module_0_stmt_51703;lo_module_0_stmt_51704;lo_module_0_stmt_51705;lo_module_0_stmt_51706;lo_module_0_stmt_51707;lo_module_0_stmt_51708;lo_module_0_stmt_51709;lo_module_0_stmt_51771;lo_module_0_stmt_51772;lo_module_0_stmt_51773;lo_module_0_stmt_51774;lo_module_0_stmt_51775;lo_module_0_stmt_51776;lo_module_0_stmt_51777;lo_module_0_stmt_51778;lo_module_0_stmt_54085;lo_module_0_stmt_54086;lo_module_0_stmt_54087;lo_module_0_stmt_54088;lo_module_0_stmt_54089;lo_module_0_stmt_54090;lo_module_0_stmt_54091;lo_module_0_stmt_54092;lo_module_0_stmt_54296;lo_module_0_stmt_54297;lo_module_0_stmt_54298;lo_module_0_stmt_54299;lo_module_0_stmt_54300;lo_module_0_stmt_54301;lo_module_0_stmt_54302;lo_module_0_stmt_54303;lo_module_0_stmt_54304;lo_module_0_stmt_54305;lo_module_0_stmt_54306;lo_module_0_stmt_54307;lo_module_0_stmt_54308;lo_module_0_stmt_54309;lo_module_0_stmt_54310;lo_module_0_stmt_54311;lo_module_0_stmt_54512;lo_module_0_stmt_54513;lo_module_0_stmt_54514;lo_module_0_stmt_54515;lo_module_0_stmt_54516;lo_module_0_stmt_54517;lo_module_0_stmt_54518;lo_module_0_stmt_54519;lo_module_0_stmt_54668;lo_module_0_stmt_54669;lo_module_0_stmt_54670;lo_module_0_stmt_54671;lo_module_0_stmt_54672;lo_module_0_stmt_54673;lo_module_0_stmt_54674;lo_module_0_stmt_54675].
Lemma selected_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_filter:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition decl_index(k:NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.kind):nat:=match k with
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr3=>54209
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr2=>54208
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr1=>54207
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr0=>54206
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg3=>54205
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg2=>54204
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg1=>54203
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg0=>54202 end.
Definition drive_index(k:NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.kind):nat:=match k with
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr3=>54594
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr2=>54593
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr1=>54592
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Addr0=>54591
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg3=>54590
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg2=>54589
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg1=>54588
|NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.Cfg0=>54587 end.
Definition driver k:fexpr VarOrder.T:=@Emux VarOrder.T(@Eref VarOrder.T 8902%num)(@Eref VarOrder.T(seed k))(@Eref VarOrder.T(alias k)).
Definition decl_prefix k:=take(decl_index k)lo_module_0_stmts.
Definition decl_suffix k:=drop(decl_index k).+1 lo_module_0_stmts.
Definition drive_prefix k:=take(drive_index k)lo_module_0_stmts.
Definition drive_suffix k:=drop(drive_index k).+1 lo_module_0_stmts.
Lemma decl_nth k:nth(@Sskip VarOrder.T)lo_module_0_stmts(decl_index k)=@Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(reg k)64 8903%num).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma drive_nth k:nth(@Sskip VarOrder.T)lo_module_0_stmts(drive_index k)=@Sfcnct VarOrder.T(reg k)(driver k).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma decl_bound k:decl_index k<size lo_module_0_stmts.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma drive_bound k:drive_index k<size lo_module_0_stmts.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma is_reg k:reg k \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma initial_known k:reg k \in nut_initial_known.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma decl_before k:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside(reg k))(decl_prefix k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma decl_after k:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside(reg k))(decl_suffix k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma drive_after k:all(register_outside(reg k))(drive_suffix k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma initial_output k:TE.vtyp(output k)(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 64.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma frame_output k:all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside(output k))lo_module_0_stmts=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma decl_split k:lo_module_0_stmts=decl_prefix k++(@Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(reg k)64 8903%num))::decl_suffix k.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _(@Sskip VarOrder.T)_ _(decl_bound k))(decl_nth k). reflexivity. Qed.
Lemma drive_split k:lo_module_0_stmts=drive_prefix k++(@Sfcnct VarOrder.T(reg k)(driver k))::drive_suffix k.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _(@Sskip VarOrder.T)_ _(drive_bound k))(drive_nth k). reflexivity. Qed.
Lemma pending_frame k:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(reg k))nut_pending.
Proof. exact(MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _(initial_known k)). Qed.
Lemma pending st:List.In st statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -selected_slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
End ReferencePMPBindings.
