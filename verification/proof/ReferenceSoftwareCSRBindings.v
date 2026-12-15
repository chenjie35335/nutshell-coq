From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel NutCoreStatic OriginalX0Assertion LoRFRegisterFacts TLBRegisterProjection.
From NutProof Require DUTFrontendOpcodeBindings DUTSoftwareCSRBindings MscratchHistoryFrames.
Module ReferenceSoftwareCSRBindings.


Definition reg(k:NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.kind):VarOrder.T:=match k with
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp=>9649%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SScratch=>9651%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIE=>9671%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.STVec=>9657%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SCounterEn=>9661%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIDeleg=>9675%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg=>9677%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MCounterEn=>9679%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MTVec=>9681%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MScratch=>9683%num end.
Definition root(k:NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.kind):VarOrder.T:=match k with
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp=>14560%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SScratch=>14561%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIE=>14567%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.STVec=>14563%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SCounterEn=>14564%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIDeleg=>14569%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg=>14570%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MCounterEn=>14571%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MTVec=>14572%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MScratch=>14573%num end.
Definition old(k:NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.kind):VarOrder.T:=match k with
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp=>14638%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SScratch=>14640%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIE=>14652%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.STVec=>14644%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SCounterEn=>14646%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIDeleg=>14648%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg=>14650%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MCounterEn=>14656%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MTVec=>14658%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MScratch=>14660%num end.
Definition seed(k:NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.kind):VarOrder.T:=match k with
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp=>9801%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SScratch=>9803%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIE=>9823%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.STVec=>9809%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SCounterEn=>9813%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIDeleg=>9827%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg=>9829%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MCounterEn=>9831%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MTVec=>9833%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MScratch=>9835%num end.
Definition alias(k:NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.kind):VarOrder.T:=match k with
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp=>9800%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SScratch=>9802%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIE=>9822%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.STVec=>9808%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SCounterEn=>9812%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIDeleg=>9826%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg=>9828%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MCounterEn=>9830%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MTVec=>9832%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MScratch=>9834%num end.
Definition output(k:NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.kind):VarOrder.T:=match k with
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp=>8945%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SScratch=>8948%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIE=>8954%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.STVec=>8966%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SCounterEn=>8972%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIDeleg=>8975%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg=>8978%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MCounterEn=>8994%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MTVec=>8997%num
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MScratch=>9000%num end.
Definition positions:seq nat:=[::22791;44143;44251;44255;44261;44265;44267;44276;44278;44280;46501;46502;46503;46505;46508;46509;46510;46512;46514;46515;47420;47421;47422;47424;47427;47428;47429;47431;47433;47434;48339;48340;48341;48343;48346;48347;48348;48350;48352;48353;49266;49267;49268;49270;49273;49274;49275;49277;49279;49280;50185;50186;50187;50189;50192;50193;50194;50196;50198;50199;51104;51105;51106;51108;51111;51112;51113;51115;51117;51118;51690;51691;51692;51694;51695;51696;51697;51698;51700;51701;51757;51758;51759;51760;51761;51763;51766;51767;51769;51770;54067;54068;54069;54070;54071;54073;54078;54080;54083;54084;54260;54261;54262;54263;54264;54265;54266;54267;54268;54269;54272;54273;54282;54283;54286;54287;54292;54293;54294;54295;54494;54495;54496;54497;54498;54500;54505;54507;54510;54511;54650;54651;54652;54653;54654;54656;54661;54663;54666;54667].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_22791;lo_module_0_stmt_44143;lo_module_0_stmt_44251;lo_module_0_stmt_44255;lo_module_0_stmt_44261;lo_module_0_stmt_44265;lo_module_0_stmt_44267;lo_module_0_stmt_44276;lo_module_0_stmt_44278;lo_module_0_stmt_44280;lo_module_0_stmt_46501;lo_module_0_stmt_46502;lo_module_0_stmt_46503;lo_module_0_stmt_46505;lo_module_0_stmt_46508;lo_module_0_stmt_46509;lo_module_0_stmt_46510;lo_module_0_stmt_46512;lo_module_0_stmt_46514;lo_module_0_stmt_46515;lo_module_0_stmt_47420;lo_module_0_stmt_47421;lo_module_0_stmt_47422;lo_module_0_stmt_47424;lo_module_0_stmt_47427;lo_module_0_stmt_47428;lo_module_0_stmt_47429;lo_module_0_stmt_47431;lo_module_0_stmt_47433;lo_module_0_stmt_47434;lo_module_0_stmt_48339;lo_module_0_stmt_48340;lo_module_0_stmt_48341;lo_module_0_stmt_48343;lo_module_0_stmt_48346;lo_module_0_stmt_48347;lo_module_0_stmt_48348;lo_module_0_stmt_48350;lo_module_0_stmt_48352;lo_module_0_stmt_48353;lo_module_0_stmt_49266;lo_module_0_stmt_49267;lo_module_0_stmt_49268;lo_module_0_stmt_49270;lo_module_0_stmt_49273;lo_module_0_stmt_49274;lo_module_0_stmt_49275;lo_module_0_stmt_49277;lo_module_0_stmt_49279;lo_module_0_stmt_49280;lo_module_0_stmt_50185;lo_module_0_stmt_50186;lo_module_0_stmt_50187;lo_module_0_stmt_50189;lo_module_0_stmt_50192;lo_module_0_stmt_50193;lo_module_0_stmt_50194;lo_module_0_stmt_50196;lo_module_0_stmt_50198;lo_module_0_stmt_50199;lo_module_0_stmt_51104;lo_module_0_stmt_51105;lo_module_0_stmt_51106;lo_module_0_stmt_51108;lo_module_0_stmt_51111;lo_module_0_stmt_51112;lo_module_0_stmt_51113;lo_module_0_stmt_51115;lo_module_0_stmt_51117;lo_module_0_stmt_51118;lo_module_0_stmt_51690;lo_module_0_stmt_51691;lo_module_0_stmt_51692;lo_module_0_stmt_51694;lo_module_0_stmt_51695;lo_module_0_stmt_51696;lo_module_0_stmt_51697;lo_module_0_stmt_51698;lo_module_0_stmt_51700;lo_module_0_stmt_51701;lo_module_0_stmt_51757;lo_module_0_stmt_51758;lo_module_0_stmt_51759;lo_module_0_stmt_51760;lo_module_0_stmt_51761;lo_module_0_stmt_51763;lo_module_0_stmt_51766;lo_module_0_stmt_51767;lo_module_0_stmt_51769;lo_module_0_stmt_51770;lo_module_0_stmt_54067;lo_module_0_stmt_54068;lo_module_0_stmt_54069;lo_module_0_stmt_54070;lo_module_0_stmt_54071;lo_module_0_stmt_54073;lo_module_0_stmt_54078;lo_module_0_stmt_54080;lo_module_0_stmt_54083;lo_module_0_stmt_54084;lo_module_0_stmt_54260;lo_module_0_stmt_54261;lo_module_0_stmt_54262;lo_module_0_stmt_54263;lo_module_0_stmt_54264;lo_module_0_stmt_54265;lo_module_0_stmt_54266;lo_module_0_stmt_54267;lo_module_0_stmt_54268;lo_module_0_stmt_54269;lo_module_0_stmt_54272;lo_module_0_stmt_54273;lo_module_0_stmt_54282;lo_module_0_stmt_54283;lo_module_0_stmt_54286;lo_module_0_stmt_54287;lo_module_0_stmt_54292;lo_module_0_stmt_54293;lo_module_0_stmt_54294;lo_module_0_stmt_54295;lo_module_0_stmt_54494;lo_module_0_stmt_54495;lo_module_0_stmt_54496;lo_module_0_stmt_54497;lo_module_0_stmt_54498;lo_module_0_stmt_54500;lo_module_0_stmt_54505;lo_module_0_stmt_54507;lo_module_0_stmt_54510;lo_module_0_stmt_54511;lo_module_0_stmt_54650;lo_module_0_stmt_54651;lo_module_0_stmt_54652;lo_module_0_stmt_54653;lo_module_0_stmt_54654;lo_module_0_stmt_54656;lo_module_0_stmt_54661;lo_module_0_stmt_54663;lo_module_0_stmt_54666;lo_module_0_stmt_54667].
Lemma selected_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_filter:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition decl_index(k:NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.kind):nat:=match k with
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp=>54201
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SScratch=>54200
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIE=>54190
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.STVec=>54197
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SCounterEn=>54195
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIDeleg=>54188
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg=>54187
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MCounterEn=>54186
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MTVec=>54185
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MScratch=>54184 end.
Definition drive_index(k:NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.kind):nat:=match k with
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp=>54586
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SScratch=>54585
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIE=>54575
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.STVec=>54582
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.SCounterEn=>54580
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIDeleg=>54573
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg=>54572
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MCounterEn=>54571
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MTVec=>54570
|NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MScratch=>54569 end.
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
End ReferenceSoftwareCSRBindings.
