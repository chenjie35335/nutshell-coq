From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import TLBRegisterProjection FastLoSegments NutCoreSegmentCertificates NutCoreModel OriginalX0Assertion LoRFRegisterFacts X0ConnectionEquations.
From NutProof Require DUTFrontendOpcodeBindings NutCoreValidIfTypeTable TypeFlowCertificates NutCoreSegmentCertificates FastLoSegments ActualSelectedNodeEquations.
Module DUTPMPHoldBindings.

Inductive kind:=Addr3|Addr2|Addr1|Addr0|Cfg3|Cfg2|Cfg1|Cfg0.
Definition reg(k:kind):VarOrder.T:=match k with
|Addr3=>41851%num
|Addr2=>41853%num
|Addr1=>41855%num
|Addr0=>41857%num
|Cfg3=>41859%num
|Cfg2=>41861%num
|Cfg1=>41863%num
|Cfg0=>41865%num end.
Definition update(k:kind):VarOrder.T:=match k with
|Addr3=>41973%num
|Addr2=>41974%num
|Addr1=>41975%num
|Addr0=>41976%num
|Cfg3=>41977%num
|Cfg2=>41978%num
|Cfg1=>41979%num
|Cfg0=>41980%num end.
Definition guard(k:kind):VarOrder.T:=match k with
|Addr3=>43917%num
|Addr2=>43848%num
|Addr1=>44013%num
|Addr0=>43875%num
|Cfg3=>43861%num
|Cfg2=>44006%num
|Cfg1=>43841%num
|Cfg0=>43806%num end.
Definition data(k:kind):VarOrder.T:=match k with
|Addr3=>43916%num
|Addr2=>43847%num
|Addr1=>44012%num
|Addr0=>43874%num
|Cfg3=>43860%num
|Cfg2=>44005%num
|Cfg1=>43840%num
|Cfg0=>43805%num end.
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19339;lo_module_0_stmt_19344;lo_module_0_stmt_19346;lo_module_0_stmt_19351;lo_module_0_stmt_19460;lo_module_0_stmt_19465;lo_module_0_stmt_19525;lo_module_0_stmt_19530;lo_module_0_stmt_19539;lo_module_0_stmt_19544;lo_module_0_stmt_19553;lo_module_0_stmt_19558;lo_module_0_stmt_19560;lo_module_0_stmt_19565;lo_module_0_stmt_19595;lo_module_0_stmt_19600].
Definition positions:seq nat:=[::19339;19344;19346;19351;19460;19465;19525;19530;19539;19544;19553;19558;19560;19565;19595;19600].
Lemma selected_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_filter:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition fields:seq(VarOrder.T*fgtyp):=[::(41851%num,Fuint 64);(41853%num,Fuint 64);(41855%num,Fuint 64);(41857%num,Fuint 64);(41859%num,Fuint 64);(41861%num,Fuint 64);(41863%num,Fuint 64);(41865%num,Fuint 64);(41973%num,Fuint 64);(41974%num,Fuint 64);(41975%num,Fuint 64);(41976%num,Fuint 64);(41977%num,Fuint 64);(41978%num,Fuint 64);(41979%num,Fuint 64);(41980%num,Fuint 64);(43916%num,Fuint 64);(43847%num,Fuint 64);(44012%num,Fuint 64);(43874%num,Fuint 64);(43860%num,Fuint 64);(44005%num,Fuint 64);(43840%num,Fuint 64);(43805%num,Fuint 64)].
Definition type_positions:seq nat:=[::19284;19070;19124;19125;19068;19127;19128;19129;19115;19131;19132;19133;19109;19135;19136;19137;19037;19139;19140;19141;19076;19143;19144;19145;19033;19147;19148;19149;19039;19151;19152;19153;19089;19155;19156;19157;19083;19159;19160;19161;19069;19163;19164;19165;19167;19168;19169;18940;19060;18939;19061;19062;18938;19063;19064;18937;19055;18936;19056;19057;18935;19058;19059;19065;18934;19049;18933;19050;19051;18932;19052;19053;18931;19044;18930;19045;19046;18929;19047;19048;19054;19066;19171;19172;19173;18997;19175;19176;19177;19081;19179;19180;19181;19079;19183;19184;19185;19020;19187;19188;19189;19119;19191;19192;19193;19043;19195;19196;19197;19075;19199;19200;19201;19073;19203;19204;19205;19018;19207;19208;19209;19113;19211;19212;19213;19099;19100;19097;19098;19101;19094;19095;19092;19093;19096;19102;19103;19215;19216;19217;19022;19219;19220;19221;19111;19223;19224;19225;19077;19227;19228;19229;19117;19231;19232;19233;19071;19235;19236;19237;19107;19239;19240;19241;19085;19243;19244;19245;19072;19247;19248;19249;19087;19251;19252;19253;19091;19255;19256;19257;19035;19259;19260;19261;19105;19263;19264;19265;19041;19267;19268;19269;19270;19271;19272;19285;19290;19273;19274;19286;19291;19121;19122;19287;19292;19275;19288;19293;19276;19277;19289;19294;19295;19118;19461;19462;19463;19464;19116;19554;19555;19556;19557;19114;19340;19341;19342;19343;19112;19526;19527;19528;19529;19110;19540;19541;19542;19543;19108;19347;19348;19349;19350;19106;19561;19562;19563;19564;19104;19596;19597;19598;19599;19465;19558;19344;19530;19544;19351;19565;19600].
Definition type_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19284;lo_module_0_stmt_19070;lo_module_0_stmt_19124;lo_module_0_stmt_19125;lo_module_0_stmt_19068;lo_module_0_stmt_19127;lo_module_0_stmt_19128;lo_module_0_stmt_19129;lo_module_0_stmt_19115;lo_module_0_stmt_19131;lo_module_0_stmt_19132;lo_module_0_stmt_19133;lo_module_0_stmt_19109;lo_module_0_stmt_19135;lo_module_0_stmt_19136;lo_module_0_stmt_19137;lo_module_0_stmt_19037;lo_module_0_stmt_19139;lo_module_0_stmt_19140;lo_module_0_stmt_19141;lo_module_0_stmt_19076;lo_module_0_stmt_19143;lo_module_0_stmt_19144;lo_module_0_stmt_19145;lo_module_0_stmt_19033;lo_module_0_stmt_19147;lo_module_0_stmt_19148;lo_module_0_stmt_19149;lo_module_0_stmt_19039;lo_module_0_stmt_19151;lo_module_0_stmt_19152;lo_module_0_stmt_19153;lo_module_0_stmt_19089;lo_module_0_stmt_19155;lo_module_0_stmt_19156;lo_module_0_stmt_19157;lo_module_0_stmt_19083;lo_module_0_stmt_19159;lo_module_0_stmt_19160;lo_module_0_stmt_19161;lo_module_0_stmt_19069;lo_module_0_stmt_19163;lo_module_0_stmt_19164;lo_module_0_stmt_19165;lo_module_0_stmt_19167;lo_module_0_stmt_19168;lo_module_0_stmt_19169;lo_module_0_stmt_18940;lo_module_0_stmt_19060;lo_module_0_stmt_18939;lo_module_0_stmt_19061;lo_module_0_stmt_19062;lo_module_0_stmt_18938;lo_module_0_stmt_19063;lo_module_0_stmt_19064;lo_module_0_stmt_18937;lo_module_0_stmt_19055;lo_module_0_stmt_18936;lo_module_0_stmt_19056;lo_module_0_stmt_19057;lo_module_0_stmt_18935;lo_module_0_stmt_19058;lo_module_0_stmt_19059;lo_module_0_stmt_19065;lo_module_0_stmt_18934;lo_module_0_stmt_19049;lo_module_0_stmt_18933;lo_module_0_stmt_19050;lo_module_0_stmt_19051;lo_module_0_stmt_18932;lo_module_0_stmt_19052;lo_module_0_stmt_19053;lo_module_0_stmt_18931;lo_module_0_stmt_19044;lo_module_0_stmt_18930;lo_module_0_stmt_19045;lo_module_0_stmt_19046;lo_module_0_stmt_18929;lo_module_0_stmt_19047;lo_module_0_stmt_19048;lo_module_0_stmt_19054;lo_module_0_stmt_19066;lo_module_0_stmt_19171;lo_module_0_stmt_19172;lo_module_0_stmt_19173;lo_module_0_stmt_18997;lo_module_0_stmt_19175;lo_module_0_stmt_19176;lo_module_0_stmt_19177;lo_module_0_stmt_19081;lo_module_0_stmt_19179;lo_module_0_stmt_19180;lo_module_0_stmt_19181;lo_module_0_stmt_19079;lo_module_0_stmt_19183;lo_module_0_stmt_19184;lo_module_0_stmt_19185;lo_module_0_stmt_19020;lo_module_0_stmt_19187;lo_module_0_stmt_19188;lo_module_0_stmt_19189;lo_module_0_stmt_19119;lo_module_0_stmt_19191;lo_module_0_stmt_19192;lo_module_0_stmt_19193;lo_module_0_stmt_19043;lo_module_0_stmt_19195;lo_module_0_stmt_19196;lo_module_0_stmt_19197;lo_module_0_stmt_19075;lo_module_0_stmt_19199;lo_module_0_stmt_19200;lo_module_0_stmt_19201;lo_module_0_stmt_19073;lo_module_0_stmt_19203;lo_module_0_stmt_19204;lo_module_0_stmt_19205;lo_module_0_stmt_19018;lo_module_0_stmt_19207;lo_module_0_stmt_19208;lo_module_0_stmt_19209;lo_module_0_stmt_19113;lo_module_0_stmt_19211;lo_module_0_stmt_19212;lo_module_0_stmt_19213;lo_module_0_stmt_19099;lo_module_0_stmt_19100;lo_module_0_stmt_19097;lo_module_0_stmt_19098;lo_module_0_stmt_19101;lo_module_0_stmt_19094;lo_module_0_stmt_19095;lo_module_0_stmt_19092;lo_module_0_stmt_19093;lo_module_0_stmt_19096;lo_module_0_stmt_19102;lo_module_0_stmt_19103;lo_module_0_stmt_19215;lo_module_0_stmt_19216;lo_module_0_stmt_19217;lo_module_0_stmt_19022;lo_module_0_stmt_19219;lo_module_0_stmt_19220;lo_module_0_stmt_19221;lo_module_0_stmt_19111;lo_module_0_stmt_19223;lo_module_0_stmt_19224;lo_module_0_stmt_19225;lo_module_0_stmt_19077;lo_module_0_stmt_19227;lo_module_0_stmt_19228;lo_module_0_stmt_19229;lo_module_0_stmt_19117;lo_module_0_stmt_19231;lo_module_0_stmt_19232;lo_module_0_stmt_19233;lo_module_0_stmt_19071;lo_module_0_stmt_19235;lo_module_0_stmt_19236;lo_module_0_stmt_19237;lo_module_0_stmt_19107;lo_module_0_stmt_19239;lo_module_0_stmt_19240;lo_module_0_stmt_19241;lo_module_0_stmt_19085;lo_module_0_stmt_19243;lo_module_0_stmt_19244;lo_module_0_stmt_19245;lo_module_0_stmt_19072;lo_module_0_stmt_19247;lo_module_0_stmt_19248;lo_module_0_stmt_19249;lo_module_0_stmt_19087;lo_module_0_stmt_19251;lo_module_0_stmt_19252;lo_module_0_stmt_19253;lo_module_0_stmt_19091;lo_module_0_stmt_19255;lo_module_0_stmt_19256;lo_module_0_stmt_19257;lo_module_0_stmt_19035;lo_module_0_stmt_19259;lo_module_0_stmt_19260;lo_module_0_stmt_19261;lo_module_0_stmt_19105;lo_module_0_stmt_19263;lo_module_0_stmt_19264;lo_module_0_stmt_19265;lo_module_0_stmt_19041;lo_module_0_stmt_19267;lo_module_0_stmt_19268;lo_module_0_stmt_19269;lo_module_0_stmt_19270;lo_module_0_stmt_19271;lo_module_0_stmt_19272;lo_module_0_stmt_19285;lo_module_0_stmt_19290;lo_module_0_stmt_19273;lo_module_0_stmt_19274;lo_module_0_stmt_19286;lo_module_0_stmt_19291;lo_module_0_stmt_19121;lo_module_0_stmt_19122;lo_module_0_stmt_19287;lo_module_0_stmt_19292;lo_module_0_stmt_19275;lo_module_0_stmt_19288;lo_module_0_stmt_19293;lo_module_0_stmt_19276;lo_module_0_stmt_19277;lo_module_0_stmt_19289;lo_module_0_stmt_19294;lo_module_0_stmt_19295;lo_module_0_stmt_19118;lo_module_0_stmt_19461;lo_module_0_stmt_19462;lo_module_0_stmt_19463;lo_module_0_stmt_19464;lo_module_0_stmt_19116;lo_module_0_stmt_19554;lo_module_0_stmt_19555;lo_module_0_stmt_19556;lo_module_0_stmt_19557;lo_module_0_stmt_19114;lo_module_0_stmt_19340;lo_module_0_stmt_19341;lo_module_0_stmt_19342;lo_module_0_stmt_19343;lo_module_0_stmt_19112;lo_module_0_stmt_19526;lo_module_0_stmt_19527;lo_module_0_stmt_19528;lo_module_0_stmt_19529;lo_module_0_stmt_19110;lo_module_0_stmt_19540;lo_module_0_stmt_19541;lo_module_0_stmt_19542;lo_module_0_stmt_19543;lo_module_0_stmt_19108;lo_module_0_stmt_19347;lo_module_0_stmt_19348;lo_module_0_stmt_19349;lo_module_0_stmt_19350;lo_module_0_stmt_19106;lo_module_0_stmt_19561;lo_module_0_stmt_19562;lo_module_0_stmt_19563;lo_module_0_stmt_19564;lo_module_0_stmt_19104;lo_module_0_stmt_19596;lo_module_0_stmt_19597;lo_module_0_stmt_19598;lo_module_0_stmt_19599;lo_module_0_stmt_19465;lo_module_0_stmt_19558;lo_module_0_stmt_19344;lo_module_0_stmt_19530;lo_module_0_stmt_19544;lo_module_0_stmt_19351;lo_module_0_stmt_19565;lo_module_0_stmt_19600].
Definition frontier:seq(VarOrder.T*fgtyp):=[::(41541%num,Fuint 64);(41851%num,Fuint 64);(41853%num,Fuint 64);(41855%num,Fuint 64);(41857%num,Fuint 64);(41859%num,Fuint 64);(41861%num,Fuint 64);(41863%num,Fuint 64);(41865%num,Fuint 64);(41867%num,Fuint 64);(41869%num,Fuint 64);(41871%num,Fuint 64);(41873%num,Fuint 64);(41875%num,Fuint 64);(41877%num,Fuint 64);(41879%num,Fuint 64);(41881%num,Fuint 64);(41883%num,Fuint 64);(41885%num,Fuint 64);(41887%num,Fuint 64);(41891%num,Fuint 64);(41893%num,Fuint 64);(41895%num,Fuint 64);(41897%num,Fuint 64);(41899%num,Fuint 64);(41901%num,Fuint 64);(41903%num,Fuint 64);(41905%num,Fuint 64);(41907%num,Fuint 64);(41909%num,Fuint 64);(41911%num,Fuint 64);(41954%num,Fuint 64);(41956%num,Fuint 64);(41958%num,Fuint 64)].
Lemma type_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)type_positions=type_nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma type_bounds:all(fun n=>n<size lo_module_0_stmts)type_positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma type_filter:all x0_pending_filter type_nodes=true.
Proof. vm_compute;reflexivity. Qed.
Definition checked_fields:=TypeFlowCertificates.check_type_targets(map fst fields)(Fuint 64)(TypeFlowCertificates.propagate_node_types type_nodes(TypeFlowCertificates.frontier_type_table frontier)).
Lemma canonical_fields:checked_fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma initial_frontier:all(fun f=>TE.vtyp f.1(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)==f.2)frontier=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frame_frontier:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)frontier=true.
Proof. vm_compute;reflexivity. Qed.
Definition decl_index(k:kind)(delay:bool):nat:=match k,delay with
|Addr3,false=>18996
|Addr3,true=>20913
|Addr2,false=>18995
|Addr2,true=>20912
|Addr1,false=>18994
|Addr1,true=>20911
|Addr0,false=>18993
|Addr0,true=>20910
|Cfg3,false=>18992
|Cfg3,true=>20909
|Cfg2,false=>18991
|Cfg2,true=>20908
|Cfg1,false=>18990
|Cfg1,true=>20907
|Cfg0,false=>18989
|Cfg0,true=>20906
end.
Definition drive_index(k:kind)(delay:bool):nat:=match k,delay with
|Addr3,false=>21472
|Addr3,true=>21540
|Addr2,false=>21471
|Addr2,true=>21539
|Addr1,false=>21470
|Addr1,true=>21538
|Addr0,false=>21469
|Addr0,true=>21537
|Cfg3,false=>21468
|Cfg3,true=>21536
|Cfg2,false=>21467
|Cfg2,true=>21535
|Cfg1,false=>21466
|Cfg1,true=>21534
|Cfg0,false=>21465
|Cfg0,true=>21533
end.
Definition target k delay:=if delay then N.succ(reg k)else reg k.
Definition driver k delay:fexpr VarOrder.T:=if delay then(@Eref VarOrder.T(reg k))else
 (@Emux VarOrder.T(@Eref VarOrder.T 41544%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T(update k))).
Definition decl_prefix k delay:=take(decl_index k delay)lo_module_0_stmts.
Definition decl_suffix k delay:=drop(decl_index k delay).+1 lo_module_0_stmts.
Definition drive_prefix k delay:=take(drive_index k delay)lo_module_0_stmts.
Definition drive_suffix k delay:=drop(drive_index k delay).+1 lo_module_0_stmts.
Lemma decl_nth k delay:nth(@Sskip VarOrder.T)lo_module_0_stmts(decl_index k delay)=@Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(target k delay)64 41545%num).
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma drive_nth k delay:nth(@Sskip VarOrder.T)lo_module_0_stmts(drive_index k delay)=@Sfcnct VarOrder.T(target k delay)(driver k delay).
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma decl_bound k delay:decl_index k delay<size lo_module_0_stmts.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma drive_bound k delay:drive_index k delay<size lo_module_0_stmts.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma is_reg k delay:target k delay \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma decl_before k delay:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside(target k delay))(decl_prefix k delay)=true.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma decl_after k delay:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside(target k delay))(decl_suffix k delay)=true.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma drive_after k delay:all(register_outside(target k delay))(drive_suffix k delay)=true.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma decl_split k delay:lo_module_0_stmts=decl_prefix k delay++(@Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(target k delay)64 41545%num))::decl_suffix k delay.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _(@Sskip VarOrder.T)_ _(decl_bound k delay))(decl_nth k delay). reflexivity. Qed.
Lemma drive_split k delay:lo_module_0_stmts=drive_prefix k delay++(@Sfcnct VarOrder.T(target k delay)(driver k delay))::drive_suffix k delay.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _(@Sskip VarOrder.T)_ _(drive_bound k delay))(drive_nth k delay). reflexivity. Qed.
Lemma member_pending st:List.In st statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -selected_slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
Lemma type_pending st:List.In st type_nodes ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -type_slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts type_positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_filter Member).
Qed.
End DUTPMPHoldBindings.
