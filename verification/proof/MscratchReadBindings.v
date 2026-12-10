From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module MscratchReadBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19120;lo_module_0_stmt_19085;lo_module_0_stmt_19243;lo_module_0_stmt_19123;lo_module_0_stmt_19125;lo_module_0_stmt_19126;lo_module_0_stmt_19128;lo_module_0_stmt_19129;lo_module_0_stmt_19130;lo_module_0_stmt_19132;lo_module_0_stmt_19133;lo_module_0_stmt_19134;lo_module_0_stmt_19136;lo_module_0_stmt_19137;lo_module_0_stmt_19138;lo_module_0_stmt_19140;lo_module_0_stmt_19141;lo_module_0_stmt_19142;lo_module_0_stmt_19144;lo_module_0_stmt_19145;lo_module_0_stmt_19146;lo_module_0_stmt_19148;lo_module_0_stmt_19149;lo_module_0_stmt_19150;lo_module_0_stmt_19152;lo_module_0_stmt_19153;lo_module_0_stmt_19154;lo_module_0_stmt_19156;lo_module_0_stmt_19157;lo_module_0_stmt_19158;lo_module_0_stmt_19160;lo_module_0_stmt_19161;lo_module_0_stmt_19162;lo_module_0_stmt_19164;lo_module_0_stmt_19165;lo_module_0_stmt_19166;lo_module_0_stmt_19168;lo_module_0_stmt_19169;lo_module_0_stmt_19170;lo_module_0_stmt_19172;lo_module_0_stmt_19173;lo_module_0_stmt_19174;lo_module_0_stmt_19176;lo_module_0_stmt_19177;lo_module_0_stmt_19178;lo_module_0_stmt_19180;lo_module_0_stmt_19181;lo_module_0_stmt_19182;lo_module_0_stmt_19184;lo_module_0_stmt_19185;lo_module_0_stmt_19186;lo_module_0_stmt_19188;lo_module_0_stmt_19189;lo_module_0_stmt_19190;lo_module_0_stmt_19192;lo_module_0_stmt_19193;lo_module_0_stmt_19194;lo_module_0_stmt_19196;lo_module_0_stmt_19197;lo_module_0_stmt_19198;lo_module_0_stmt_19200;lo_module_0_stmt_19201;lo_module_0_stmt_19202;lo_module_0_stmt_19204;lo_module_0_stmt_19205;lo_module_0_stmt_19206;lo_module_0_stmt_19208;lo_module_0_stmt_19209;lo_module_0_stmt_19210;lo_module_0_stmt_19212;lo_module_0_stmt_19213;lo_module_0_stmt_19214;lo_module_0_stmt_19216;lo_module_0_stmt_19217;lo_module_0_stmt_19218;lo_module_0_stmt_19220;lo_module_0_stmt_19221;lo_module_0_stmt_19222;lo_module_0_stmt_19224;lo_module_0_stmt_19225;lo_module_0_stmt_19226;lo_module_0_stmt_19228;lo_module_0_stmt_19229;lo_module_0_stmt_19230;lo_module_0_stmt_19232;lo_module_0_stmt_19233;lo_module_0_stmt_19234;lo_module_0_stmt_19236;lo_module_0_stmt_19237;lo_module_0_stmt_19238;lo_module_0_stmt_19240;lo_module_0_stmt_19241;lo_module_0_stmt_19242;lo_module_0_stmt_19244;lo_module_0_stmt_19245;lo_module_0_stmt_19246;lo_module_0_stmt_19248;lo_module_0_stmt_19249;lo_module_0_stmt_19250;lo_module_0_stmt_19252;lo_module_0_stmt_19253;lo_module_0_stmt_19254;lo_module_0_stmt_19256;lo_module_0_stmt_19257;lo_module_0_stmt_19258;lo_module_0_stmt_19260;lo_module_0_stmt_19261;lo_module_0_stmt_19262;lo_module_0_stmt_19264;lo_module_0_stmt_19265;lo_module_0_stmt_19266;lo_module_0_stmt_19268;lo_module_0_stmt_19269;lo_module_0_stmt_19270;lo_module_0_stmt_19271].
Definition positions : seq nat := [::19120;19085;19243;19123;19125;19126;19128;19129;19130;19132;19133;19134;19136;19137;19138;19140;19141;19142;19144;19145;19146;19148;19149;19150;19152;19153;19154;19156;19157;19158;19160;19161;19162;19164;19165;19166;19168;19169;19170;19172;19173;19174;19176;19177;19178;19180;19181;19182;19184;19185;19186;19188;19189;19190;19192;19193;19194;19196;19197;19198;19200;19201;19202;19204;19205;19206;19208;19209;19210;19212;19213;19214;19216;19217;19218;19220;19221;19222;19224;19225;19226;19228;19229;19230;19232;19233;19234;19236;19237;19238;19240;19241;19242;19244;19245;19246;19248;19249;19250;19252;19253;19254;19256;19257;19258;19260;19261;19262;19264;19265;19266;19268;19269;19270;19271].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (OX_N.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (OX_N.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Print Assumptions pending.
End MscratchReadBindings.
