From NutFixed Require Import RFPortJointCounterArithmetic CSRPortArithmetic CSRPortLocal CSRPortALU CSRPortDecode RFPortCSRBinding.
From NutFixed Require Import RFPortJointCounterEdges DUTAdd64Cone.
From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import CheckerRows CheckerWiring PCPortRegisters CSRTypePath
 CSRPortCursorBase RFPortRun RFPortObservation CSRPortData CSRZero.
From NutFixed Require LatestVisibleWrite.
Module RFJointCounterReference.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFJointCounterEdges RFJointCounterPins CSRPortData.CSRPortData CSRPortArithmetic.CSRPortArithmetic.
Definition targets:=[::30765%num;30761%num;30757%num;30753%num;30749%num;30773%num;21073%num;21070%num].
Definition steps:=[::28758;55796;57006;57014;58225;59435;63997;63999;64000;64001;
 64002;64003;64004;64005;64006;64009;64010;64011;64012;64013;
 64014;64015;64016;64017;64018;64019;64020;64021;64022;64023;
 64024;64025;64026;64027;64028;64029;64030;64031;64032;64033;
 64034;64035;64036;64037;64038;64039;64040;64041;64042;64043;
 64044;64045;64046;64047;64048;64049;64050;64051;64052;64053;
 64054;64055;64056;64057;64058;64059;64060;64061;64062;64063;
 64064;64065;64066;64067;64068;64069;64070;64071;64072;64073;
 64074;64075;64076;64077;64078;64079;64080;64081;64082;64083;
 64084;64085;64086;64087;64088;64089;64090;64091;64092;64093;
 64094;64095;64096;64097;64098;64099;64100;64101;64102;64103;
 64104;64105;64106;64107;64108;64109;64110;64111;64112;64113;
 64114;64115;64116;64117;64118;64119;64123;64125;64126;64127;
 64128;64129;64130;64131;64132;64135;64136;64137;64138;64139;
 64140;64141;64142;64143;64144;64145;64146;64147;64148;64149;
 64150;64151;64152;64153;64154;64155;64156;64157;64158;64159;
 64160;64161;64162;64163;64164;64165;64166;64167;64168;64169;
 64170;64171;64172;64173;64174;64175;64176;64177;64178;64179;
 64180;64181;64182;64183;64184;64185;64186;64187;64188;64189;
 64190;64191;64192;64193;64194;64195;64196;64197;64198;64199;
 64200;64201;64202;64203;64204;64205;64206;64207;64208;64209;
 64210;64211;64212;64213;64214;64215;64216;64217;64218;64219;
 64220;64221;64222;64223;64224;64225;64226;64227;64228;64229;
 64230;64231;64232;64233;64234;64235;64236;64237;64238;64239;
 64240;64241;64242;64243;64244;64245].
Definition bodies:=[::lo_module_0_stmt_28758;lo_module_0_stmt_55796;lo_module_0_stmt_57006;lo_module_0_stmt_57014;lo_module_0_stmt_58225;lo_module_0_stmt_59435;lo_module_0_stmt_63997;lo_module_0_stmt_63999;lo_module_0_stmt_64000;lo_module_0_stmt_64001;
 lo_module_0_stmt_64002;lo_module_0_stmt_64003;lo_module_0_stmt_64004;lo_module_0_stmt_64005;lo_module_0_stmt_64006;lo_module_0_stmt_64009;lo_module_0_stmt_64010;lo_module_0_stmt_64011;lo_module_0_stmt_64012;lo_module_0_stmt_64013;
 lo_module_0_stmt_64014;lo_module_0_stmt_64015;lo_module_0_stmt_64016;lo_module_0_stmt_64017;lo_module_0_stmt_64018;lo_module_0_stmt_64019;lo_module_0_stmt_64020;lo_module_0_stmt_64021;lo_module_0_stmt_64022;lo_module_0_stmt_64023;
 lo_module_0_stmt_64024;lo_module_0_stmt_64025;lo_module_0_stmt_64026;lo_module_0_stmt_64027;lo_module_0_stmt_64028;lo_module_0_stmt_64029;lo_module_0_stmt_64030;lo_module_0_stmt_64031;lo_module_0_stmt_64032;lo_module_0_stmt_64033;
 lo_module_0_stmt_64034;lo_module_0_stmt_64035;lo_module_0_stmt_64036;lo_module_0_stmt_64037;lo_module_0_stmt_64038;lo_module_0_stmt_64039;lo_module_0_stmt_64040;lo_module_0_stmt_64041;lo_module_0_stmt_64042;lo_module_0_stmt_64043;
 lo_module_0_stmt_64044;lo_module_0_stmt_64045;lo_module_0_stmt_64046;lo_module_0_stmt_64047;lo_module_0_stmt_64048;lo_module_0_stmt_64049;lo_module_0_stmt_64050;lo_module_0_stmt_64051;lo_module_0_stmt_64052;lo_module_0_stmt_64053;
 lo_module_0_stmt_64054;lo_module_0_stmt_64055;lo_module_0_stmt_64056;lo_module_0_stmt_64057;lo_module_0_stmt_64058;lo_module_0_stmt_64059;lo_module_0_stmt_64060;lo_module_0_stmt_64061;lo_module_0_stmt_64062;lo_module_0_stmt_64063;
 lo_module_0_stmt_64064;lo_module_0_stmt_64065;lo_module_0_stmt_64066;lo_module_0_stmt_64067;lo_module_0_stmt_64068;lo_module_0_stmt_64069;lo_module_0_stmt_64070;lo_module_0_stmt_64071;lo_module_0_stmt_64072;lo_module_0_stmt_64073;
 lo_module_0_stmt_64074;lo_module_0_stmt_64075;lo_module_0_stmt_64076;lo_module_0_stmt_64077;lo_module_0_stmt_64078;lo_module_0_stmt_64079;lo_module_0_stmt_64080;lo_module_0_stmt_64081;lo_module_0_stmt_64082;lo_module_0_stmt_64083;
 lo_module_0_stmt_64084;lo_module_0_stmt_64085;lo_module_0_stmt_64086;lo_module_0_stmt_64087;lo_module_0_stmt_64088;lo_module_0_stmt_64089;lo_module_0_stmt_64090;lo_module_0_stmt_64091;lo_module_0_stmt_64092;lo_module_0_stmt_64093;
 lo_module_0_stmt_64094;lo_module_0_stmt_64095;lo_module_0_stmt_64096;lo_module_0_stmt_64097;lo_module_0_stmt_64098;lo_module_0_stmt_64099;lo_module_0_stmt_64100;lo_module_0_stmt_64101;lo_module_0_stmt_64102;lo_module_0_stmt_64103;
 lo_module_0_stmt_64104;lo_module_0_stmt_64105;lo_module_0_stmt_64106;lo_module_0_stmt_64107;lo_module_0_stmt_64108;lo_module_0_stmt_64109;lo_module_0_stmt_64110;lo_module_0_stmt_64111;lo_module_0_stmt_64112;lo_module_0_stmt_64113;
 lo_module_0_stmt_64114;lo_module_0_stmt_64115;lo_module_0_stmt_64116;lo_module_0_stmt_64117;lo_module_0_stmt_64118;lo_module_0_stmt_64119;lo_module_0_stmt_64123;lo_module_0_stmt_64125;lo_module_0_stmt_64126;lo_module_0_stmt_64127;
 lo_module_0_stmt_64128;lo_module_0_stmt_64129;lo_module_0_stmt_64130;lo_module_0_stmt_64131;lo_module_0_stmt_64132;lo_module_0_stmt_64135;lo_module_0_stmt_64136;lo_module_0_stmt_64137;lo_module_0_stmt_64138;lo_module_0_stmt_64139;
 lo_module_0_stmt_64140;lo_module_0_stmt_64141;lo_module_0_stmt_64142;lo_module_0_stmt_64143;lo_module_0_stmt_64144;lo_module_0_stmt_64145;lo_module_0_stmt_64146;lo_module_0_stmt_64147;lo_module_0_stmt_64148;lo_module_0_stmt_64149;
 lo_module_0_stmt_64150;lo_module_0_stmt_64151;lo_module_0_stmt_64152;lo_module_0_stmt_64153;lo_module_0_stmt_64154;lo_module_0_stmt_64155;lo_module_0_stmt_64156;lo_module_0_stmt_64157;lo_module_0_stmt_64158;lo_module_0_stmt_64159;
 lo_module_0_stmt_64160;lo_module_0_stmt_64161;lo_module_0_stmt_64162;lo_module_0_stmt_64163;lo_module_0_stmt_64164;lo_module_0_stmt_64165;lo_module_0_stmt_64166;lo_module_0_stmt_64167;lo_module_0_stmt_64168;lo_module_0_stmt_64169;
 lo_module_0_stmt_64170;lo_module_0_stmt_64171;lo_module_0_stmt_64172;lo_module_0_stmt_64173;lo_module_0_stmt_64174;lo_module_0_stmt_64175;lo_module_0_stmt_64176;lo_module_0_stmt_64177;lo_module_0_stmt_64178;lo_module_0_stmt_64179;
 lo_module_0_stmt_64180;lo_module_0_stmt_64181;lo_module_0_stmt_64182;lo_module_0_stmt_64183;lo_module_0_stmt_64184;lo_module_0_stmt_64185;lo_module_0_stmt_64186;lo_module_0_stmt_64187;lo_module_0_stmt_64188;lo_module_0_stmt_64189;
 lo_module_0_stmt_64190;lo_module_0_stmt_64191;lo_module_0_stmt_64192;lo_module_0_stmt_64193;lo_module_0_stmt_64194;lo_module_0_stmt_64195;lo_module_0_stmt_64196;lo_module_0_stmt_64197;lo_module_0_stmt_64198;lo_module_0_stmt_64199;
 lo_module_0_stmt_64200;lo_module_0_stmt_64201;lo_module_0_stmt_64202;lo_module_0_stmt_64203;lo_module_0_stmt_64204;lo_module_0_stmt_64205;lo_module_0_stmt_64206;lo_module_0_stmt_64207;lo_module_0_stmt_64208;lo_module_0_stmt_64209;
 lo_module_0_stmt_64210;lo_module_0_stmt_64211;lo_module_0_stmt_64212;lo_module_0_stmt_64213;lo_module_0_stmt_64214;lo_module_0_stmt_64215;lo_module_0_stmt_64216;lo_module_0_stmt_64217;lo_module_0_stmt_64218;lo_module_0_stmt_64219;
 lo_module_0_stmt_64220;lo_module_0_stmt_64221;lo_module_0_stmt_64222;lo_module_0_stmt_64223;lo_module_0_stmt_64224;lo_module_0_stmt_64225;lo_module_0_stmt_64226;lo_module_0_stmt_64227;lo_module_0_stmt_64228;lo_module_0_stmt_64229;
 lo_module_0_stmt_64230;lo_module_0_stmt_64231;lo_module_0_stmt_64232;lo_module_0_stmt_64233;lo_module_0_stmt_64234;lo_module_0_stmt_64235;lo_module_0_stmt_64236;lo_module_0_stmt_64237;lo_module_0_stmt_64238;lo_module_0_stmt_64239;
 lo_module_0_stmt_64240;lo_module_0_stmt_64241;lo_module_0_stmt_64242;lo_module_0_stmt_64243;lo_module_0_stmt_64244;lo_module_0_stmt_64245].
Lemma extent: all (fun i=>i<size lo_module_0_stmts) steps.
Proof. vm_compute. reflexivity. Qed.
Lemma found:CheckerWiring.select steps=bodies.
Proof. vm_compute. reflexivity. Qed.
Lemma wide:let actual:=CSRTypePath.CSRTypePath.infer S.base ts in
 all (fun i=>TE.vtyp i actual==Fuint 64) targets.
Proof. vm_compute. reflexivity. Qed.
Lemma available:let ids:=CSRTypePath.CSRTypePath.outputs leaves ts in
 all (fun i=>i \in ids) targets.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base R.eval_module.
Lemma in_nodes st:List.In st bodies -> List.In st lo_module_0_stmts.
Proof.
 rewrite -found. apply (selected_nth_member (@Sskip VarOrder.T) _ steps).
 move=> i M. exact (N.all_list_member _ _ _ _ extent M).
Qed.
Lemma present i st:List.nth_error bodies i=Some st -> List.In st lo_module_0_stmts.
Proof. move=> E. apply in_nodes. exact (List.nth_error_In _ _ E). Qed.
Section Edge.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation x:=(C.current_values state).
Lemma widths i:List.In i targets -> TE.vtyp i te=Fuint 64.
Proof.
 move=> M.
 have A:CSRTypePath.CSRTypePath.agrees leaves te S.base.
 { move=> j In. exact (S.frame snap j (elimT eqP (N.all_list_member _ _ _ _ frame In))). }
 have T:forall v e,List.In (@Snode VarOrder.T v e) ts -> TE.vtyp v te=LoFirrtl.type_of_fexpr e te.
 { move=> v e H. exact (proj1 (S.nodes snap _ _ (in_ts _ H))). }
 have Agree:=CSRTypePath.CSRTypePath.infer_sound te ts leaves S.base T ready A.
 rewrite (Agree i (CSRTypePath.CSRTypePath.available _ _ (N.all_list_member _ _ _ _ available M))).
 exact (elimT eqP (N.all_list_member _ _ _ _ wide M)).
Qed.
Lemma t30765:TE.vtyp 30765%num te=Fuint 64.
Proof. exact (widths 30765%num ltac:(left;reflexivity)). Qed.
Lemma t30761:TE.vtyp 30761%num te=Fuint 64.
Proof. exact (widths 30761%num ltac:(do 1 right; left;reflexivity)). Qed.
Lemma t30757:TE.vtyp 30757%num te=Fuint 64.
Proof. exact (widths 30757%num ltac:(do 2 right; left;reflexivity)). Qed.
Lemma t30753:TE.vtyp 30753%num te=Fuint 64.
Proof. exact (widths 30753%num ltac:(do 3 right; left;reflexivity)). Qed.
Lemma t30749:TE.vtyp 30749%num te=Fuint 64.
Proof. exact (widths 30749%num ltac:(do 4 right; left;reflexivity)). Qed.
Lemma t30773:TE.vtyp 30773%num te=Fuint 64.
Proof. exact (widths 30773%num ltac:(do 5 right; left;reflexivity)). Qed.
Lemma t21073:TE.vtyp 21073%num te=Fuint 64.
Proof. exact (widths 21073%num ltac:(do 6 right; left;reflexivity)). Qed.
Lemma t21070:TE.vtyp 21070%num te=Fuint 64.
Proof. exact (widths 21070%num ltac:(do 7 right; left;reflexivity)). Qed.
Lemma payload u v w t h l r j value:
 node choices phase te x u mask ->
 node choices phase te x v (complement u) ->
 node choices phase te x w (bin Band t v) ->
 node choices phase te x h mask ->
 node choices phase te x l (bin Band r h) ->
 node choices phase te x j (bin Bor w l) ->
 TE.vtyp t te=Fuint 64 -> CSRPortData.CSRPortData.wire te x r value ->
 CSRPortData.CSRPortData.wire te x j value.
Proof.
 move=> A B D E G H T [U V].
 have Keep:=retained _ _ _ _ _ _ _ D T
  (inverse _ _ _ _ _ _ _ B (full _ _ _ _ _ A)).
 have Len:size (Store.acc r x)=64 by rewrite V CSRPortArithmetic.CSRPortArithmetic.width.
 have Write:=applied _ _ _ _ _ _ _ G U Len (full _ _ _ _ _ E).
 have [Ty Eq]:=join _ _ _ _ _ _ _ _ _ H Keep Write.
 rewrite left_id V twice in Eq. exact (conj Ty Eq).
Qed.
Lemma op30765:CSRPortData.CSRPortData.wire te x 30765%num (Store.acc 30765%num x).
Proof. exact (leaf _ _ _ _ _ _ (S.nodes snap _ _ (present 1 lo_module_0_stmt_55796 Logic.eq_refl)) t30765). Qed.
Lemma op30761:CSRPortData.CSRPortData.wire te x 30761%num (Store.acc 30761%num x).
Proof. exact (leaf _ _ _ _ _ _ (S.nodes snap _ _ (present 2 lo_module_0_stmt_57006 Logic.eq_refl)) t30761). Qed.
Lemma op30757:CSRPortData.CSRPortData.wire te x 30757%num (Store.acc 30757%num x).
Proof. exact (leaf _ _ _ _ _ _ (S.nodes snap _ _ (present 3 lo_module_0_stmt_57014 Logic.eq_refl)) t30757). Qed.
Lemma op30753:CSRPortData.CSRPortData.wire te x 30753%num (Store.acc 30753%num x).
Proof. exact (leaf _ _ _ _ _ _ (S.nodes snap _ _ (present 4 lo_module_0_stmt_58225 Logic.eq_refl)) t30753). Qed.
Lemma op30749:CSRPortData.CSRPortData.wire te x 30749%num (Store.acc 30749%num x).
Proof. exact (leaf _ _ _ _ _ _ (S.nodes snap _ _ (present 5 lo_module_0_stmt_59435 Logic.eq_refl)) t30749). Qed.
Lemma op30773:CSRPortData.CSRPortData.wire te x 30773%num (Store.acc 30773%num x).
Proof. exact (leaf _ _ _ _ _ _ (S.nodes snap _ _ (present 0 lo_module_0_stmt_28758 Logic.eq_refl)) t30773). Qed.
Lemma hold21073:CSRPortData.CSRPortData.wire te x 21073%num (Store.acc 11327%num x).
Proof. exact (conj t21073 (path_value snap _ _ _ _ p21073)). Qed.
Lemma data40946:CSRPortData.CSRPortData.wire te x 40946%num (Store.acc 30765%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 16 lo_module_0_stmt_64010 Logic.eq_refl)) (S.nodes snap _ _ (present 17 lo_module_0_stmt_64011 Logic.eq_refl))
   (S.nodes snap _ _ (present 18 lo_module_0_stmt_64012 Logic.eq_refl)) (S.nodes snap _ _ (present 19 lo_module_0_stmt_64013 Logic.eq_refl))
   (S.nodes snap _ _ (present 20 lo_module_0_stmt_64014 Logic.eq_refl)) (S.nodes snap _ _ (present 21 lo_module_0_stmt_64015 Logic.eq_refl)) t21073 op30765).
Qed.
Lemma data40947:CSRPortData.CSRPortData.wire te x 40947%num (Store.acc 30765%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 23 lo_module_0_stmt_64017 Logic.eq_refl)) (S.nodes snap _ _ (present 24 lo_module_0_stmt_64018 Logic.eq_refl))
   (S.nodes snap _ _ (present 25 lo_module_0_stmt_64019 Logic.eq_refl)) (S.nodes snap _ _ (present 26 lo_module_0_stmt_64020 Logic.eq_refl))
   (S.nodes snap _ _ (present 27 lo_module_0_stmt_64021 Logic.eq_refl)) (S.nodes snap _ _ (present 28 lo_module_0_stmt_64022 Logic.eq_refl)) t21073 op30765).
Qed.
Lemma data40954:CSRPortData.CSRPortData.wire te x 40954%num (Store.acc 30761%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 30 lo_module_0_stmt_64024 Logic.eq_refl)) (S.nodes snap _ _ (present 31 lo_module_0_stmt_64025 Logic.eq_refl))
   (S.nodes snap _ _ (present 32 lo_module_0_stmt_64026 Logic.eq_refl)) (S.nodes snap _ _ (present 33 lo_module_0_stmt_64027 Logic.eq_refl))
   (S.nodes snap _ _ (present 34 lo_module_0_stmt_64028 Logic.eq_refl)) (S.nodes snap _ _ (present 35 lo_module_0_stmt_64029 Logic.eq_refl)) t21073 op30761).
Qed.
Lemma data40955:CSRPortData.CSRPortData.wire te x 40955%num (Store.acc 30761%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 37 lo_module_0_stmt_64031 Logic.eq_refl)) (S.nodes snap _ _ (present 38 lo_module_0_stmt_64032 Logic.eq_refl))
   (S.nodes snap _ _ (present 39 lo_module_0_stmt_64033 Logic.eq_refl)) (S.nodes snap _ _ (present 40 lo_module_0_stmt_64034 Logic.eq_refl))
   (S.nodes snap _ _ (present 41 lo_module_0_stmt_64035 Logic.eq_refl)) (S.nodes snap _ _ (present 42 lo_module_0_stmt_64036 Logic.eq_refl)) t21073 op30761).
Qed.
Lemma data40961:CSRPortData.CSRPortData.wire te x 40961%num (Store.acc 30757%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 44 lo_module_0_stmt_64038 Logic.eq_refl)) (S.nodes snap _ _ (present 45 lo_module_0_stmt_64039 Logic.eq_refl))
   (S.nodes snap _ _ (present 46 lo_module_0_stmt_64040 Logic.eq_refl)) (S.nodes snap _ _ (present 47 lo_module_0_stmt_64041 Logic.eq_refl))
   (S.nodes snap _ _ (present 48 lo_module_0_stmt_64042 Logic.eq_refl)) (S.nodes snap _ _ (present 49 lo_module_0_stmt_64043 Logic.eq_refl)) t21073 op30757).
Qed.
Lemma data40962:CSRPortData.CSRPortData.wire te x 40962%num (Store.acc 30757%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 51 lo_module_0_stmt_64045 Logic.eq_refl)) (S.nodes snap _ _ (present 52 lo_module_0_stmt_64046 Logic.eq_refl))
   (S.nodes snap _ _ (present 53 lo_module_0_stmt_64047 Logic.eq_refl)) (S.nodes snap _ _ (present 54 lo_module_0_stmt_64048 Logic.eq_refl))
   (S.nodes snap _ _ (present 55 lo_module_0_stmt_64049 Logic.eq_refl)) (S.nodes snap _ _ (present 56 lo_module_0_stmt_64050 Logic.eq_refl)) t21073 op30757).
Qed.
Lemma data40969:CSRPortData.CSRPortData.wire te x 40969%num (Store.acc 30753%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 58 lo_module_0_stmt_64052 Logic.eq_refl)) (S.nodes snap _ _ (present 59 lo_module_0_stmt_64053 Logic.eq_refl))
   (S.nodes snap _ _ (present 60 lo_module_0_stmt_64054 Logic.eq_refl)) (S.nodes snap _ _ (present 61 lo_module_0_stmt_64055 Logic.eq_refl))
   (S.nodes snap _ _ (present 62 lo_module_0_stmt_64056 Logic.eq_refl)) (S.nodes snap _ _ (present 63 lo_module_0_stmt_64057 Logic.eq_refl)) t21073 op30753).
Qed.
Lemma data40970:CSRPortData.CSRPortData.wire te x 40970%num (Store.acc 30753%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 65 lo_module_0_stmt_64059 Logic.eq_refl)) (S.nodes snap _ _ (present 66 lo_module_0_stmt_64060 Logic.eq_refl))
   (S.nodes snap _ _ (present 67 lo_module_0_stmt_64061 Logic.eq_refl)) (S.nodes snap _ _ (present 68 lo_module_0_stmt_64062 Logic.eq_refl))
   (S.nodes snap _ _ (present 69 lo_module_0_stmt_64063 Logic.eq_refl)) (S.nodes snap _ _ (present 70 lo_module_0_stmt_64064 Logic.eq_refl)) t21073 op30753).
Qed.
Lemma data40977:CSRPortData.CSRPortData.wire te x 40977%num (Store.acc 30749%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 72 lo_module_0_stmt_64066 Logic.eq_refl)) (S.nodes snap _ _ (present 73 lo_module_0_stmt_64067 Logic.eq_refl))
   (S.nodes snap _ _ (present 74 lo_module_0_stmt_64068 Logic.eq_refl)) (S.nodes snap _ _ (present 75 lo_module_0_stmt_64069 Logic.eq_refl))
   (S.nodes snap _ _ (present 76 lo_module_0_stmt_64070 Logic.eq_refl)) (S.nodes snap _ _ (present 77 lo_module_0_stmt_64071 Logic.eq_refl)) t21073 op30749).
Qed.
Lemma data40978:CSRPortData.CSRPortData.wire te x 40978%num (Store.acc 30749%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 79 lo_module_0_stmt_64073 Logic.eq_refl)) (S.nodes snap _ _ (present 80 lo_module_0_stmt_64074 Logic.eq_refl))
   (S.nodes snap _ _ (present 81 lo_module_0_stmt_64075 Logic.eq_refl)) (S.nodes snap _ _ (present 82 lo_module_0_stmt_64076 Logic.eq_refl))
   (S.nodes snap _ _ (present 83 lo_module_0_stmt_64077 Logic.eq_refl)) (S.nodes snap _ _ (present 84 lo_module_0_stmt_64078 Logic.eq_refl)) t21073 op30749).
Qed.
Lemma data40983:CSRPortData.CSRPortData.wire te x 40983%num (Store.acc 30773%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 86 lo_module_0_stmt_64080 Logic.eq_refl)) (S.nodes snap _ _ (present 87 lo_module_0_stmt_64081 Logic.eq_refl))
   (S.nodes snap _ _ (present 88 lo_module_0_stmt_64082 Logic.eq_refl)) (S.nodes snap _ _ (present 90 lo_module_0_stmt_64084 Logic.eq_refl))
   (S.nodes snap _ _ (present 91 lo_module_0_stmt_64085 Logic.eq_refl)) (S.nodes snap _ _ (present 92 lo_module_0_stmt_64086 Logic.eq_refl)) t21073 (alias _ _ _ _ _ _ _ (S.nodes snap _ _ (present 89 lo_module_0_stmt_64083 Logic.eq_refl)) op30773)).
Qed.
Lemma data41042:CSRPortData.CSRPortData.wire te x 41042%num (Store.acc 30773%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 7 lo_module_0_stmt_63999 Logic.eq_refl)) (S.nodes snap _ _ (present 8 lo_module_0_stmt_64000 Logic.eq_refl))
   (S.nodes snap _ _ (present 9 lo_module_0_stmt_64001 Logic.eq_refl)) (S.nodes snap _ _ (present 10 lo_module_0_stmt_64002 Logic.eq_refl))
   (S.nodes snap _ _ (present 12 lo_module_0_stmt_64004 Logic.eq_refl)) (S.nodes snap _ _ (present 13 lo_module_0_stmt_64005 Logic.eq_refl)) t21073 (alias _ _ _ _ _ _ _ (S.nodes snap _ _ (present 11 lo_module_0_stmt_64003 Logic.eq_refl)) op30773)).
Qed.
Lemma hold21070:CSRPortData.CSRPortData.wire te x 21070%num (Store.acc 11325%num x).
Proof. exact (conj t21070 (path_value snap _ _ _ _ p21070)). Qed.
Lemma data40832:CSRPortData.CSRPortData.wire te x 40832%num (Store.acc 30765%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 136 lo_module_0_stmt_64136 Logic.eq_refl)) (S.nodes snap _ _ (present 137 lo_module_0_stmt_64137 Logic.eq_refl))
   (S.nodes snap _ _ (present 138 lo_module_0_stmt_64138 Logic.eq_refl)) (S.nodes snap _ _ (present 139 lo_module_0_stmt_64139 Logic.eq_refl))
   (S.nodes snap _ _ (present 140 lo_module_0_stmt_64140 Logic.eq_refl)) (S.nodes snap _ _ (present 141 lo_module_0_stmt_64141 Logic.eq_refl)) t21070 op30765).
Qed.
Lemma data40833:CSRPortData.CSRPortData.wire te x 40833%num (Store.acc 30765%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 143 lo_module_0_stmt_64143 Logic.eq_refl)) (S.nodes snap _ _ (present 144 lo_module_0_stmt_64144 Logic.eq_refl))
   (S.nodes snap _ _ (present 145 lo_module_0_stmt_64145 Logic.eq_refl)) (S.nodes snap _ _ (present 146 lo_module_0_stmt_64146 Logic.eq_refl))
   (S.nodes snap _ _ (present 147 lo_module_0_stmt_64147 Logic.eq_refl)) (S.nodes snap _ _ (present 148 lo_module_0_stmt_64148 Logic.eq_refl)) t21070 op30765).
Qed.
Lemma data40840:CSRPortData.CSRPortData.wire te x 40840%num (Store.acc 30761%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 150 lo_module_0_stmt_64150 Logic.eq_refl)) (S.nodes snap _ _ (present 151 lo_module_0_stmt_64151 Logic.eq_refl))
   (S.nodes snap _ _ (present 152 lo_module_0_stmt_64152 Logic.eq_refl)) (S.nodes snap _ _ (present 153 lo_module_0_stmt_64153 Logic.eq_refl))
   (S.nodes snap _ _ (present 154 lo_module_0_stmt_64154 Logic.eq_refl)) (S.nodes snap _ _ (present 155 lo_module_0_stmt_64155 Logic.eq_refl)) t21070 op30761).
Qed.
Lemma data40841:CSRPortData.CSRPortData.wire te x 40841%num (Store.acc 30761%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 157 lo_module_0_stmt_64157 Logic.eq_refl)) (S.nodes snap _ _ (present 158 lo_module_0_stmt_64158 Logic.eq_refl))
   (S.nodes snap _ _ (present 159 lo_module_0_stmt_64159 Logic.eq_refl)) (S.nodes snap _ _ (present 160 lo_module_0_stmt_64160 Logic.eq_refl))
   (S.nodes snap _ _ (present 161 lo_module_0_stmt_64161 Logic.eq_refl)) (S.nodes snap _ _ (present 162 lo_module_0_stmt_64162 Logic.eq_refl)) t21070 op30761).
Qed.
Lemma data40847:CSRPortData.CSRPortData.wire te x 40847%num (Store.acc 30757%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 164 lo_module_0_stmt_64164 Logic.eq_refl)) (S.nodes snap _ _ (present 165 lo_module_0_stmt_64165 Logic.eq_refl))
   (S.nodes snap _ _ (present 166 lo_module_0_stmt_64166 Logic.eq_refl)) (S.nodes snap _ _ (present 167 lo_module_0_stmt_64167 Logic.eq_refl))
   (S.nodes snap _ _ (present 168 lo_module_0_stmt_64168 Logic.eq_refl)) (S.nodes snap _ _ (present 169 lo_module_0_stmt_64169 Logic.eq_refl)) t21070 op30757).
Qed.
Lemma data40848:CSRPortData.CSRPortData.wire te x 40848%num (Store.acc 30757%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 171 lo_module_0_stmt_64171 Logic.eq_refl)) (S.nodes snap _ _ (present 172 lo_module_0_stmt_64172 Logic.eq_refl))
   (S.nodes snap _ _ (present 173 lo_module_0_stmt_64173 Logic.eq_refl)) (S.nodes snap _ _ (present 174 lo_module_0_stmt_64174 Logic.eq_refl))
   (S.nodes snap _ _ (present 175 lo_module_0_stmt_64175 Logic.eq_refl)) (S.nodes snap _ _ (present 176 lo_module_0_stmt_64176 Logic.eq_refl)) t21070 op30757).
Qed.
Lemma data40855:CSRPortData.CSRPortData.wire te x 40855%num (Store.acc 30753%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 178 lo_module_0_stmt_64178 Logic.eq_refl)) (S.nodes snap _ _ (present 179 lo_module_0_stmt_64179 Logic.eq_refl))
   (S.nodes snap _ _ (present 180 lo_module_0_stmt_64180 Logic.eq_refl)) (S.nodes snap _ _ (present 181 lo_module_0_stmt_64181 Logic.eq_refl))
   (S.nodes snap _ _ (present 182 lo_module_0_stmt_64182 Logic.eq_refl)) (S.nodes snap _ _ (present 183 lo_module_0_stmt_64183 Logic.eq_refl)) t21070 op30753).
Qed.
Lemma data40856:CSRPortData.CSRPortData.wire te x 40856%num (Store.acc 30753%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 185 lo_module_0_stmt_64185 Logic.eq_refl)) (S.nodes snap _ _ (present 186 lo_module_0_stmt_64186 Logic.eq_refl))
   (S.nodes snap _ _ (present 187 lo_module_0_stmt_64187 Logic.eq_refl)) (S.nodes snap _ _ (present 188 lo_module_0_stmt_64188 Logic.eq_refl))
   (S.nodes snap _ _ (present 189 lo_module_0_stmt_64189 Logic.eq_refl)) (S.nodes snap _ _ (present 190 lo_module_0_stmt_64190 Logic.eq_refl)) t21070 op30753).
Qed.
Lemma data40863:CSRPortData.CSRPortData.wire te x 40863%num (Store.acc 30749%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 192 lo_module_0_stmt_64192 Logic.eq_refl)) (S.nodes snap _ _ (present 193 lo_module_0_stmt_64193 Logic.eq_refl))
   (S.nodes snap _ _ (present 194 lo_module_0_stmt_64194 Logic.eq_refl)) (S.nodes snap _ _ (present 195 lo_module_0_stmt_64195 Logic.eq_refl))
   (S.nodes snap _ _ (present 196 lo_module_0_stmt_64196 Logic.eq_refl)) (S.nodes snap _ _ (present 197 lo_module_0_stmt_64197 Logic.eq_refl)) t21070 op30749).
Qed.
Lemma data40864:CSRPortData.CSRPortData.wire te x 40864%num (Store.acc 30749%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 199 lo_module_0_stmt_64199 Logic.eq_refl)) (S.nodes snap _ _ (present 200 lo_module_0_stmt_64200 Logic.eq_refl))
   (S.nodes snap _ _ (present 201 lo_module_0_stmt_64201 Logic.eq_refl)) (S.nodes snap _ _ (present 202 lo_module_0_stmt_64202 Logic.eq_refl))
   (S.nodes snap _ _ (present 203 lo_module_0_stmt_64203 Logic.eq_refl)) (S.nodes snap _ _ (present 204 lo_module_0_stmt_64204 Logic.eq_refl)) t21070 op30749).
Qed.
Lemma data40869:CSRPortData.CSRPortData.wire te x 40869%num (Store.acc 30773%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 206 lo_module_0_stmt_64206 Logic.eq_refl)) (S.nodes snap _ _ (present 207 lo_module_0_stmt_64207 Logic.eq_refl))
   (S.nodes snap _ _ (present 208 lo_module_0_stmt_64208 Logic.eq_refl)) (S.nodes snap _ _ (present 210 lo_module_0_stmt_64210 Logic.eq_refl))
   (S.nodes snap _ _ (present 211 lo_module_0_stmt_64211 Logic.eq_refl)) (S.nodes snap _ _ (present 212 lo_module_0_stmt_64212 Logic.eq_refl)) t21070 (alias _ _ _ _ _ _ _ (S.nodes snap _ _ (present 209 lo_module_0_stmt_64209 Logic.eq_refl)) op30773)).
Qed.
Lemma data40928:CSRPortData.CSRPortData.wire te x 40928%num (Store.acc 30773%num x).
Proof.
 exact (payload _ _ _ _ _ _ _ _ _
   (S.nodes snap _ _ (present 127 lo_module_0_stmt_64125 Logic.eq_refl)) (S.nodes snap _ _ (present 128 lo_module_0_stmt_64126 Logic.eq_refl))
   (S.nodes snap _ _ (present 129 lo_module_0_stmt_64127 Logic.eq_refl)) (S.nodes snap _ _ (present 130 lo_module_0_stmt_64128 Logic.eq_refl))
   (S.nodes snap _ _ (present 132 lo_module_0_stmt_64130 Logic.eq_refl)) (S.nodes snap _ _ (present 133 lo_module_0_stmt_64131 Logic.eq_refl)) t21070 (alias _ _ _ _ _ _ _ (S.nodes snap _ _ (present 131 lo_module_0_stmt_64129 Logic.eq_refl)) op30773)).
Qed.
End Edge.
Definition select40939 (x:Store.t):option bits:=
 let p21073:=@None bits in
 let p40946:=Some (Store.acc 30765%num x) in
 let p40947:=Some (Store.acc 30765%num x) in
 let p40954:=Some (Store.acc 30761%num x) in
 let p40955:=Some (Store.acc 30761%num x) in
 let p40961:=Some (Store.acc 30757%num x) in
 let p40962:=Some (Store.acc 30757%num x) in
 let p40969:=Some (Store.acc 30753%num x) in
 let p40970:=Some (Store.acc 30753%num x) in
 let p40977:=Some (Store.acc 30749%num x) in
 let p40978:=Some (Store.acc 30749%num x) in
 let p40983:=Some (Store.acc 30773%num x) in
 let p41042:=Some (Store.acc 30773%num x) in
 let p40982:=choose x 40937%num p41042 p21073 in
 let p40981:=choose x 31703%num p40983 p40982 in
 let p40980:=choose x 30706%num p40981 p21073 in
 let p40979:=choose x 30666%num p40980 p21073 in
 let p40971:=choose x 30588%num p40979 p21073 in
 let p40976:=choose x 29281%num p40978 p40971 in
 let p40975:=choose x 28634%num p40977 p40976 in
 let p40974:=choose x 28545%num p40975 p40971 in
 let p40973:=choose x 28538%num p40974 p40971 in
 let p40972:=choose x 28500%num p40973 p40971 in
 let p40963:=choose x 28418%num p40972 p40971 in
 let p40968:=choose x 27111%num p40970 p40963 in
 let p40967:=choose x 26464%num p40969 p40968 in
 let p40966:=choose x 26375%num p40967 p40963 in
 let p40965:=choose x 26368%num p40966 p40963 in
 let p40964:=choose x 26329%num p40965 p40963 in
 let p40956:=choose x 26247%num p40964 p40963 in
 let p40960:=choose x 24906%num p40962 p40956 in
 let p40959:=choose x 24259%num p40961 p40960 in
 let p40958:=choose x 24168%num p40959 p40956 in
 let p40957:=choose x 24129%num p40958 p40956 in
 let p40948:=choose x 24051%num p40957 p40956 in
 let p40953:=choose x 22744%num p40955 p40948 in
 let p40952:=choose x 22097%num p40954 p40953 in
 let p40951:=choose x 22008%num p40952 p40948 in
 let p40950:=choose x 22003%num p40951 p40948 in
 let p40949:=choose x 21965%num p40950 p40948 in
 let p40940:=choose x 21887%num p40949 p40948 in
 let p40945:=choose x 20412%num p40947 p40940 in
 let p40944:=choose x 19765%num p40946 p40945 in
 let p40943:=choose x 19676%num p40944 p40940 in
 let p40942:=choose x 19670%num p40943 p40940 in
 let p40941:=choose x 19631%num p40942 p40940 in
 let p40939:=choose x 19553%num p40941 p40940 in
 p40939.
Lemma selected40939 {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let x:=C.current_values state in
 CSRPortData.CSRPortData.wire te x 40939%num (resolve (select40939 x) (Store.acc 11327%num x)).
Proof.
 move=> x. pose p21073:=@None bits.
 have w21073:CSRPortData.CSRPortData.wire te x 21073%num (resolve p21073 (Store.acc 11327%num x)):=hold21073 snap.
 pose p40946:=Some (Store.acc 30765%num x).
 have w40946:CSRPortData.CSRPortData.wire te x 40946%num (resolve p40946 (Store.acc 11327%num x)):=data40946 snap.
 pose p40947:=Some (Store.acc 30765%num x).
 have w40947:CSRPortData.CSRPortData.wire te x 40947%num (resolve p40947 (Store.acc 11327%num x)):=data40947 snap.
 pose p40954:=Some (Store.acc 30761%num x).
 have w40954:CSRPortData.CSRPortData.wire te x 40954%num (resolve p40954 (Store.acc 11327%num x)):=data40954 snap.
 pose p40955:=Some (Store.acc 30761%num x).
 have w40955:CSRPortData.CSRPortData.wire te x 40955%num (resolve p40955 (Store.acc 11327%num x)):=data40955 snap.
 pose p40961:=Some (Store.acc 30757%num x).
 have w40961:CSRPortData.CSRPortData.wire te x 40961%num (resolve p40961 (Store.acc 11327%num x)):=data40961 snap.
 pose p40962:=Some (Store.acc 30757%num x).
 have w40962:CSRPortData.CSRPortData.wire te x 40962%num (resolve p40962 (Store.acc 11327%num x)):=data40962 snap.
 pose p40969:=Some (Store.acc 30753%num x).
 have w40969:CSRPortData.CSRPortData.wire te x 40969%num (resolve p40969 (Store.acc 11327%num x)):=data40969 snap.
 pose p40970:=Some (Store.acc 30753%num x).
 have w40970:CSRPortData.CSRPortData.wire te x 40970%num (resolve p40970 (Store.acc 11327%num x)):=data40970 snap.
 pose p40977:=Some (Store.acc 30749%num x).
 have w40977:CSRPortData.CSRPortData.wire te x 40977%num (resolve p40977 (Store.acc 11327%num x)):=data40977 snap.
 pose p40978:=Some (Store.acc 30749%num x).
 have w40978:CSRPortData.CSRPortData.wire te x 40978%num (resolve p40978 (Store.acc 11327%num x)):=data40978 snap.
 pose p40983:=Some (Store.acc 30773%num x).
 have w40983:CSRPortData.CSRPortData.wire te x 40983%num (resolve p40983 (Store.acc 11327%num x)):=data40983 snap.
 pose p41042:=Some (Store.acc 30773%num x).
 have w41042:CSRPortData.CSRPortData.wire te x 41042%num (resolve p41042 (Store.acc 11327%num x)):=data41042 snap.
 pose p40982:=choose x 40937%num p41042 p21073.
 have w40982:=branch choices phase te x 40982%num 40937%num 41042%num 21073%num p41042 p21073 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 14 lo_module_0_stmt_64006 Logic.eq_refl)) w41042 w21073.
 pose p40981:=choose x 31703%num p40983 p40982.
 have w40981:=branch choices phase te x 40981%num 31703%num 40983%num 40982%num p40983 p40982 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 93 lo_module_0_stmt_64087 Logic.eq_refl)) w40983 w40982.
 pose p40980:=choose x 30706%num p40981 p21073.
 have w40980:=branch choices phase te x 40980%num 30706%num 40981%num 21073%num p40981 p21073 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 94 lo_module_0_stmt_64088 Logic.eq_refl)) w40981 w21073.
 pose p40979:=choose x 30666%num p40980 p21073.
 have w40979:=branch choices phase te x 40979%num 30666%num 40980%num 21073%num p40980 p21073 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 95 lo_module_0_stmt_64089 Logic.eq_refl)) w40980 w21073.
 pose p40971:=choose x 30588%num p40979 p21073.
 have w40971:=branch choices phase te x 40971%num 30588%num 40979%num 21073%num p40979 p21073 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 96 lo_module_0_stmt_64090 Logic.eq_refl)) w40979 w21073.
 pose p40976:=choose x 29281%num p40978 p40971.
 have w40976:=branch choices phase te x 40976%num 29281%num 40978%num 40971%num p40978 p40971 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 97 lo_module_0_stmt_64091 Logic.eq_refl)) w40978 w40971.
 pose p40975:=choose x 28634%num p40977 p40976.
 have w40975:=branch choices phase te x 40975%num 28634%num 40977%num 40976%num p40977 p40976 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 98 lo_module_0_stmt_64092 Logic.eq_refl)) w40977 w40976.
 pose p40974:=choose x 28545%num p40975 p40971.
 have w40974:=branch choices phase te x 40974%num 28545%num 40975%num 40971%num p40975 p40971 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 99 lo_module_0_stmt_64093 Logic.eq_refl)) w40975 w40971.
 pose p40973:=choose x 28538%num p40974 p40971.
 have w40973:=branch choices phase te x 40973%num 28538%num 40974%num 40971%num p40974 p40971 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 100 lo_module_0_stmt_64094 Logic.eq_refl)) w40974 w40971.
 pose p40972:=choose x 28500%num p40973 p40971.
 have w40972:=branch choices phase te x 40972%num 28500%num 40973%num 40971%num p40973 p40971 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 101 lo_module_0_stmt_64095 Logic.eq_refl)) w40973 w40971.
 pose p40963:=choose x 28418%num p40972 p40971.
 have w40963:=branch choices phase te x 40963%num 28418%num 40972%num 40971%num p40972 p40971 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 102 lo_module_0_stmt_64096 Logic.eq_refl)) w40972 w40971.
 pose p40968:=choose x 27111%num p40970 p40963.
 have w40968:=branch choices phase te x 40968%num 27111%num 40970%num 40963%num p40970 p40963 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 103 lo_module_0_stmt_64097 Logic.eq_refl)) w40970 w40963.
 pose p40967:=choose x 26464%num p40969 p40968.
 have w40967:=branch choices phase te x 40967%num 26464%num 40969%num 40968%num p40969 p40968 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 104 lo_module_0_stmt_64098 Logic.eq_refl)) w40969 w40968.
 pose p40966:=choose x 26375%num p40967 p40963.
 have w40966:=branch choices phase te x 40966%num 26375%num 40967%num 40963%num p40967 p40963 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 105 lo_module_0_stmt_64099 Logic.eq_refl)) w40967 w40963.
 pose p40965:=choose x 26368%num p40966 p40963.
 have w40965:=branch choices phase te x 40965%num 26368%num 40966%num 40963%num p40966 p40963 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 106 lo_module_0_stmt_64100 Logic.eq_refl)) w40966 w40963.
 pose p40964:=choose x 26329%num p40965 p40963.
 have w40964:=branch choices phase te x 40964%num 26329%num 40965%num 40963%num p40965 p40963 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 107 lo_module_0_stmt_64101 Logic.eq_refl)) w40965 w40963.
 pose p40956:=choose x 26247%num p40964 p40963.
 have w40956:=branch choices phase te x 40956%num 26247%num 40964%num 40963%num p40964 p40963 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 108 lo_module_0_stmt_64102 Logic.eq_refl)) w40964 w40963.
 pose p40960:=choose x 24906%num p40962 p40956.
 have w40960:=branch choices phase te x 40960%num 24906%num 40962%num 40956%num p40962 p40956 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 109 lo_module_0_stmt_64103 Logic.eq_refl)) w40962 w40956.
 pose p40959:=choose x 24259%num p40961 p40960.
 have w40959:=branch choices phase te x 40959%num 24259%num 40961%num 40960%num p40961 p40960 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 110 lo_module_0_stmt_64104 Logic.eq_refl)) w40961 w40960.
 pose p40958:=choose x 24168%num p40959 p40956.
 have w40958:=branch choices phase te x 40958%num 24168%num 40959%num 40956%num p40959 p40956 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 111 lo_module_0_stmt_64105 Logic.eq_refl)) w40959 w40956.
 pose p40957:=choose x 24129%num p40958 p40956.
 have w40957:=branch choices phase te x 40957%num 24129%num 40958%num 40956%num p40958 p40956 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 112 lo_module_0_stmt_64106 Logic.eq_refl)) w40958 w40956.
 pose p40948:=choose x 24051%num p40957 p40956.
 have w40948:=branch choices phase te x 40948%num 24051%num 40957%num 40956%num p40957 p40956 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 113 lo_module_0_stmt_64107 Logic.eq_refl)) w40957 w40956.
 pose p40953:=choose x 22744%num p40955 p40948.
 have w40953:=branch choices phase te x 40953%num 22744%num 40955%num 40948%num p40955 p40948 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 114 lo_module_0_stmt_64108 Logic.eq_refl)) w40955 w40948.
 pose p40952:=choose x 22097%num p40954 p40953.
 have w40952:=branch choices phase te x 40952%num 22097%num 40954%num 40953%num p40954 p40953 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 115 lo_module_0_stmt_64109 Logic.eq_refl)) w40954 w40953.
 pose p40951:=choose x 22008%num p40952 p40948.
 have w40951:=branch choices phase te x 40951%num 22008%num 40952%num 40948%num p40952 p40948 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 116 lo_module_0_stmt_64110 Logic.eq_refl)) w40952 w40948.
 pose p40950:=choose x 22003%num p40951 p40948.
 have w40950:=branch choices phase te x 40950%num 22003%num 40951%num 40948%num p40951 p40948 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 117 lo_module_0_stmt_64111 Logic.eq_refl)) w40951 w40948.
 pose p40949:=choose x 21965%num p40950 p40948.
 have w40949:=branch choices phase te x 40949%num 21965%num 40950%num 40948%num p40950 p40948 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 118 lo_module_0_stmt_64112 Logic.eq_refl)) w40950 w40948.
 pose p40940:=choose x 21887%num p40949 p40948.
 have w40940:=branch choices phase te x 40940%num 21887%num 40949%num 40948%num p40949 p40948 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 119 lo_module_0_stmt_64113 Logic.eq_refl)) w40949 w40948.
 pose p40945:=choose x 20412%num p40947 p40940.
 have w40945:=branch choices phase te x 40945%num 20412%num 40947%num 40940%num p40947 p40940 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 120 lo_module_0_stmt_64114 Logic.eq_refl)) w40947 w40940.
 pose p40944:=choose x 19765%num p40946 p40945.
 have w40944:=branch choices phase te x 40944%num 19765%num 40946%num 40945%num p40946 p40945 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 121 lo_module_0_stmt_64115 Logic.eq_refl)) w40946 w40945.
 pose p40943:=choose x 19676%num p40944 p40940.
 have w40943:=branch choices phase te x 40943%num 19676%num 40944%num 40940%num p40944 p40940 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 122 lo_module_0_stmt_64116 Logic.eq_refl)) w40944 w40940.
 pose p40942:=choose x 19670%num p40943 p40940.
 have w40942:=branch choices phase te x 40942%num 19670%num 40943%num 40940%num p40943 p40940 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 123 lo_module_0_stmt_64117 Logic.eq_refl)) w40943 w40940.
 pose p40941:=choose x 19631%num p40942 p40940.
 have w40941:=branch choices phase te x 40941%num 19631%num 40942%num 40940%num p40942 p40940 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 124 lo_module_0_stmt_64118 Logic.eq_refl)) w40942 w40940.
 pose p40939:=choose x 19553%num p40941 p40940.
 have w40939:=branch choices phase te x 40939%num 19553%num 40941%num 40940%num p40941 p40940 (Store.acc 11327%num x)
   (S.nodes snap _ _ (present 125 lo_module_0_stmt_64119 Logic.eq_refl)) w40941 w40940.
 exact w40939.
Qed.
Definition select40825 (x:Store.t):option bits:=
 let p21070:=@None bits in
 let p40832:=Some (Store.acc 30765%num x) in
 let p40833:=Some (Store.acc 30765%num x) in
 let p40840:=Some (Store.acc 30761%num x) in
 let p40841:=Some (Store.acc 30761%num x) in
 let p40847:=Some (Store.acc 30757%num x) in
 let p40848:=Some (Store.acc 30757%num x) in
 let p40855:=Some (Store.acc 30753%num x) in
 let p40856:=Some (Store.acc 30753%num x) in
 let p40863:=Some (Store.acc 30749%num x) in
 let p40864:=Some (Store.acc 30749%num x) in
 let p40869:=Some (Store.acc 30773%num x) in
 let p40928:=Some (Store.acc 30773%num x) in
 let p40868:=choose x 40823%num p40928 p21070 in
 let p40867:=choose x 31698%num p40869 p40868 in
 let p40866:=choose x 30706%num p40867 p21070 in
 let p40865:=choose x 30666%num p40866 p21070 in
 let p40857:=choose x 30588%num p40865 p21070 in
 let p40862:=choose x 29276%num p40864 p40857 in
 let p40861:=choose x 28629%num p40863 p40862 in
 let p40860:=choose x 28545%num p40861 p40857 in
 let p40859:=choose x 28538%num p40860 p40857 in
 let p40858:=choose x 28500%num p40859 p40857 in
 let p40849:=choose x 28418%num p40858 p40857 in
 let p40854:=choose x 27106%num p40856 p40849 in
 let p40853:=choose x 26459%num p40855 p40854 in
 let p40852:=choose x 26375%num p40853 p40849 in
 let p40851:=choose x 26368%num p40852 p40849 in
 let p40850:=choose x 26329%num p40851 p40849 in
 let p40842:=choose x 26247%num p40850 p40849 in
 let p40846:=choose x 24901%num p40848 p40842 in
 let p40845:=choose x 24254%num p40847 p40846 in
 let p40844:=choose x 24168%num p40845 p40842 in
 let p40843:=choose x 24129%num p40844 p40842 in
 let p40834:=choose x 24051%num p40843 p40842 in
 let p40839:=choose x 22739%num p40841 p40834 in
 let p40838:=choose x 22092%num p40840 p40839 in
 let p40837:=choose x 22008%num p40838 p40834 in
 let p40836:=choose x 22003%num p40837 p40834 in
 let p40835:=choose x 21965%num p40836 p40834 in
 let p40826:=choose x 21887%num p40835 p40834 in
 let p40831:=choose x 20407%num p40833 p40826 in
 let p40830:=choose x 19760%num p40832 p40831 in
 let p40829:=choose x 19676%num p40830 p40826 in
 let p40828:=choose x 19670%num p40829 p40826 in
 let p40827:=choose x 19631%num p40828 p40826 in
 let p40825:=choose x 19553%num p40827 p40826 in
 p40825.
Lemma selected40825 {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let x:=C.current_values state in
 CSRPortData.CSRPortData.wire te x 40825%num (resolve (select40825 x) (Store.acc 11325%num x)).
Proof.
 move=> x. pose p21070:=@None bits.
 have w21070:CSRPortData.CSRPortData.wire te x 21070%num (resolve p21070 (Store.acc 11325%num x)):=hold21070 snap.
 pose p40832:=Some (Store.acc 30765%num x).
 have w40832:CSRPortData.CSRPortData.wire te x 40832%num (resolve p40832 (Store.acc 11325%num x)):=data40832 snap.
 pose p40833:=Some (Store.acc 30765%num x).
 have w40833:CSRPortData.CSRPortData.wire te x 40833%num (resolve p40833 (Store.acc 11325%num x)):=data40833 snap.
 pose p40840:=Some (Store.acc 30761%num x).
 have w40840:CSRPortData.CSRPortData.wire te x 40840%num (resolve p40840 (Store.acc 11325%num x)):=data40840 snap.
 pose p40841:=Some (Store.acc 30761%num x).
 have w40841:CSRPortData.CSRPortData.wire te x 40841%num (resolve p40841 (Store.acc 11325%num x)):=data40841 snap.
 pose p40847:=Some (Store.acc 30757%num x).
 have w40847:CSRPortData.CSRPortData.wire te x 40847%num (resolve p40847 (Store.acc 11325%num x)):=data40847 snap.
 pose p40848:=Some (Store.acc 30757%num x).
 have w40848:CSRPortData.CSRPortData.wire te x 40848%num (resolve p40848 (Store.acc 11325%num x)):=data40848 snap.
 pose p40855:=Some (Store.acc 30753%num x).
 have w40855:CSRPortData.CSRPortData.wire te x 40855%num (resolve p40855 (Store.acc 11325%num x)):=data40855 snap.
 pose p40856:=Some (Store.acc 30753%num x).
 have w40856:CSRPortData.CSRPortData.wire te x 40856%num (resolve p40856 (Store.acc 11325%num x)):=data40856 snap.
 pose p40863:=Some (Store.acc 30749%num x).
 have w40863:CSRPortData.CSRPortData.wire te x 40863%num (resolve p40863 (Store.acc 11325%num x)):=data40863 snap.
 pose p40864:=Some (Store.acc 30749%num x).
 have w40864:CSRPortData.CSRPortData.wire te x 40864%num (resolve p40864 (Store.acc 11325%num x)):=data40864 snap.
 pose p40869:=Some (Store.acc 30773%num x).
 have w40869:CSRPortData.CSRPortData.wire te x 40869%num (resolve p40869 (Store.acc 11325%num x)):=data40869 snap.
 pose p40928:=Some (Store.acc 30773%num x).
 have w40928:CSRPortData.CSRPortData.wire te x 40928%num (resolve p40928 (Store.acc 11325%num x)):=data40928 snap.
 pose p40868:=choose x 40823%num p40928 p21070.
 have w40868:=branch choices phase te x 40868%num 40823%num 40928%num 21070%num p40928 p21070 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 134 lo_module_0_stmt_64132 Logic.eq_refl)) w40928 w21070.
 pose p40867:=choose x 31698%num p40869 p40868.
 have w40867:=branch choices phase te x 40867%num 31698%num 40869%num 40868%num p40869 p40868 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 213 lo_module_0_stmt_64213 Logic.eq_refl)) w40869 w40868.
 pose p40866:=choose x 30706%num p40867 p21070.
 have w40866:=branch choices phase te x 40866%num 30706%num 40867%num 21070%num p40867 p21070 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 214 lo_module_0_stmt_64214 Logic.eq_refl)) w40867 w21070.
 pose p40865:=choose x 30666%num p40866 p21070.
 have w40865:=branch choices phase te x 40865%num 30666%num 40866%num 21070%num p40866 p21070 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 215 lo_module_0_stmt_64215 Logic.eq_refl)) w40866 w21070.
 pose p40857:=choose x 30588%num p40865 p21070.
 have w40857:=branch choices phase te x 40857%num 30588%num 40865%num 21070%num p40865 p21070 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 216 lo_module_0_stmt_64216 Logic.eq_refl)) w40865 w21070.
 pose p40862:=choose x 29276%num p40864 p40857.
 have w40862:=branch choices phase te x 40862%num 29276%num 40864%num 40857%num p40864 p40857 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 217 lo_module_0_stmt_64217 Logic.eq_refl)) w40864 w40857.
 pose p40861:=choose x 28629%num p40863 p40862.
 have w40861:=branch choices phase te x 40861%num 28629%num 40863%num 40862%num p40863 p40862 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 218 lo_module_0_stmt_64218 Logic.eq_refl)) w40863 w40862.
 pose p40860:=choose x 28545%num p40861 p40857.
 have w40860:=branch choices phase te x 40860%num 28545%num 40861%num 40857%num p40861 p40857 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 219 lo_module_0_stmt_64219 Logic.eq_refl)) w40861 w40857.
 pose p40859:=choose x 28538%num p40860 p40857.
 have w40859:=branch choices phase te x 40859%num 28538%num 40860%num 40857%num p40860 p40857 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 220 lo_module_0_stmt_64220 Logic.eq_refl)) w40860 w40857.
 pose p40858:=choose x 28500%num p40859 p40857.
 have w40858:=branch choices phase te x 40858%num 28500%num 40859%num 40857%num p40859 p40857 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 221 lo_module_0_stmt_64221 Logic.eq_refl)) w40859 w40857.
 pose p40849:=choose x 28418%num p40858 p40857.
 have w40849:=branch choices phase te x 40849%num 28418%num 40858%num 40857%num p40858 p40857 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 222 lo_module_0_stmt_64222 Logic.eq_refl)) w40858 w40857.
 pose p40854:=choose x 27106%num p40856 p40849.
 have w40854:=branch choices phase te x 40854%num 27106%num 40856%num 40849%num p40856 p40849 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 223 lo_module_0_stmt_64223 Logic.eq_refl)) w40856 w40849.
 pose p40853:=choose x 26459%num p40855 p40854.
 have w40853:=branch choices phase te x 40853%num 26459%num 40855%num 40854%num p40855 p40854 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 224 lo_module_0_stmt_64224 Logic.eq_refl)) w40855 w40854.
 pose p40852:=choose x 26375%num p40853 p40849.
 have w40852:=branch choices phase te x 40852%num 26375%num 40853%num 40849%num p40853 p40849 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 225 lo_module_0_stmt_64225 Logic.eq_refl)) w40853 w40849.
 pose p40851:=choose x 26368%num p40852 p40849.
 have w40851:=branch choices phase te x 40851%num 26368%num 40852%num 40849%num p40852 p40849 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 226 lo_module_0_stmt_64226 Logic.eq_refl)) w40852 w40849.
 pose p40850:=choose x 26329%num p40851 p40849.
 have w40850:=branch choices phase te x 40850%num 26329%num 40851%num 40849%num p40851 p40849 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 227 lo_module_0_stmt_64227 Logic.eq_refl)) w40851 w40849.
 pose p40842:=choose x 26247%num p40850 p40849.
 have w40842:=branch choices phase te x 40842%num 26247%num 40850%num 40849%num p40850 p40849 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 228 lo_module_0_stmt_64228 Logic.eq_refl)) w40850 w40849.
 pose p40846:=choose x 24901%num p40848 p40842.
 have w40846:=branch choices phase te x 40846%num 24901%num 40848%num 40842%num p40848 p40842 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 229 lo_module_0_stmt_64229 Logic.eq_refl)) w40848 w40842.
 pose p40845:=choose x 24254%num p40847 p40846.
 have w40845:=branch choices phase te x 40845%num 24254%num 40847%num 40846%num p40847 p40846 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 230 lo_module_0_stmt_64230 Logic.eq_refl)) w40847 w40846.
 pose p40844:=choose x 24168%num p40845 p40842.
 have w40844:=branch choices phase te x 40844%num 24168%num 40845%num 40842%num p40845 p40842 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 231 lo_module_0_stmt_64231 Logic.eq_refl)) w40845 w40842.
 pose p40843:=choose x 24129%num p40844 p40842.
 have w40843:=branch choices phase te x 40843%num 24129%num 40844%num 40842%num p40844 p40842 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 232 lo_module_0_stmt_64232 Logic.eq_refl)) w40844 w40842.
 pose p40834:=choose x 24051%num p40843 p40842.
 have w40834:=branch choices phase te x 40834%num 24051%num 40843%num 40842%num p40843 p40842 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 233 lo_module_0_stmt_64233 Logic.eq_refl)) w40843 w40842.
 pose p40839:=choose x 22739%num p40841 p40834.
 have w40839:=branch choices phase te x 40839%num 22739%num 40841%num 40834%num p40841 p40834 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 234 lo_module_0_stmt_64234 Logic.eq_refl)) w40841 w40834.
 pose p40838:=choose x 22092%num p40840 p40839.
 have w40838:=branch choices phase te x 40838%num 22092%num 40840%num 40839%num p40840 p40839 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 235 lo_module_0_stmt_64235 Logic.eq_refl)) w40840 w40839.
 pose p40837:=choose x 22008%num p40838 p40834.
 have w40837:=branch choices phase te x 40837%num 22008%num 40838%num 40834%num p40838 p40834 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 236 lo_module_0_stmt_64236 Logic.eq_refl)) w40838 w40834.
 pose p40836:=choose x 22003%num p40837 p40834.
 have w40836:=branch choices phase te x 40836%num 22003%num 40837%num 40834%num p40837 p40834 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 237 lo_module_0_stmt_64237 Logic.eq_refl)) w40837 w40834.
 pose p40835:=choose x 21965%num p40836 p40834.
 have w40835:=branch choices phase te x 40835%num 21965%num 40836%num 40834%num p40836 p40834 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 238 lo_module_0_stmt_64238 Logic.eq_refl)) w40836 w40834.
 pose p40826:=choose x 21887%num p40835 p40834.
 have w40826:=branch choices phase te x 40826%num 21887%num 40835%num 40834%num p40835 p40834 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 239 lo_module_0_stmt_64239 Logic.eq_refl)) w40835 w40834.
 pose p40831:=choose x 20407%num p40833 p40826.
 have w40831:=branch choices phase te x 40831%num 20407%num 40833%num 40826%num p40833 p40826 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 240 lo_module_0_stmt_64240 Logic.eq_refl)) w40833 w40826.
 pose p40830:=choose x 19760%num p40832 p40831.
 have w40830:=branch choices phase te x 40830%num 19760%num 40832%num 40831%num p40832 p40831 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 241 lo_module_0_stmt_64241 Logic.eq_refl)) w40832 w40831.
 pose p40829:=choose x 19676%num p40830 p40826.
 have w40829:=branch choices phase te x 40829%num 19676%num 40830%num 40826%num p40830 p40826 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 242 lo_module_0_stmt_64242 Logic.eq_refl)) w40830 w40826.
 pose p40828:=choose x 19670%num p40829 p40826.
 have w40828:=branch choices phase te x 40828%num 19670%num 40829%num 40826%num p40829 p40826 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 243 lo_module_0_stmt_64243 Logic.eq_refl)) w40829 w40826.
 pose p40827:=choose x 19631%num p40828 p40826.
 have w40827:=branch choices phase te x 40827%num 19631%num 40828%num 40826%num p40828 p40826 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 244 lo_module_0_stmt_64244 Logic.eq_refl)) w40828 w40826.
 pose p40825:=choose x 19553%num p40827 p40826.
 have w40825:=branch choices phase te x 40825%num 19553%num 40827%num 40826%num p40827 p40826 (Store.acc 11325%num x)
   (S.nodes snap _ _ (present 245 lo_module_0_stmt_64245 Logic.eq_refl)) w40827 w40826.
 exact w40825.
Qed.
Definition bank_of (cycle:bool):=if cycle then RCycle else RInstret.
Definition port (cycle:bool) x:option bits:=
 if active x 10444%num then Some (zeros 64) else
 if active x 11610%num then (if cycle then select40939 x else select40825 x) else None.
Definition value cycle:=LatestVisibleWrite.latest (port cycle) norm (zeros 64).
Lemma step {choices phase states state te} (snap:S.snapshot choices phase states state te) c old:
 let x:=C.current_values state in Store.acc (reg (bank_of c)) x=old -> norm old=old ->
 (match issued (bank_of c) x with Some d=>norm d|None=>old end)=
 (match port c x with Some d=>norm d|None=>old end).
Proof.
 move=> x Read Fit. destruct c;unfold port,issued;cbn [bank_of reg] in Read |- *;
 case:(active x 10444%num);try reflexivity.
 - case:(active x 11610%num);last reflexivity.
   have D:Store.acc 40939%num x=norm (resolve (select40939 x) (Store.acc 11327%num x)):=
      proj2 (selected40939 snap).
   rewrite D twice Read. case:(select40939 x)=>[a|];[reflexivity|exact Fit].
 - case:(active x 11610%num);last reflexivity.
   have D:Store.acc 40825%num x=norm (resolve (select40825 x) (Store.acc 11325%num x)):=
      proj2 (selected40825 snap).
   rewrite D twice Read. case:(select40825 x)=>[a|];[reflexivity|exact Fit].
Qed.
Theorem history choices input initial xs final past c:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some initial ->
 RFObservation.logged choices initial xs final past ->
 replay (bank_of c) past=value c past.
Proof.
 move=> Init Log. induction Log as [|p prev prior sample states st Log IH Eval Root];first reflexivity.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 have [old [Top Held]]:=RFJointCounterPins.history _ _ _ _ _ _ (bank_of c) Init Log.
 have Read:=Logic.eq_trans (carry v (bank_of c) old Top) Held.
 unfold value. cbn [LatestVisibleWrite.latest]. unfold value in IH. rewrite -IH.
 exact (step (PCPortRegisters.PCPortRegisters.snap v) c _ Read (normalized _ _)).
Qed.
Definition alias_hit (cycle:bool) x:=
 CSRPortDecode.CSRPortDecode.testR 12 12 (from_nat 12 (if cycle then 3072 else 3074)) (Store.acc 19671%num x).
Definition machine_hit (cycle:bool) x:=
 CSRPortDecode.CSRPortDecode.testR 12 12 (from_nat 12 (if cycle then 2816 else 2818)) (Store.acc 19671%num x).
Definition decoded (cycle:bool) (x:Store.t):option bits:=
 let adr:=alias_hit cycle x || machine_hit cycle x in
 let op:=CSRPortDecode.CSRPortDecode.opcode (Store.acc 19145%num x) in
 if CSRPortDecode.CSRPortDecode.testL 32 15 (from_nat 15 28787) op && active x 19631%num && active x 19670%num && active x 19676%num && adr then Some (CSRPortALU.CSRPortALU.data (CSRPortALU.CSRPortALU.op5 x)) else
 if CSRPortDecode.CSRPortDecode.testL 32 15 (from_nat 15 24691) op && active x 21965%num && active x 22003%num && active x 22008%num && adr then Some (CSRPortALU.CSRPortALU.data (CSRPortALU.CSRPortALU.op4 x)) else
 if CSRPortDecode.CSRPortDecode.testL 32 15 (from_nat 15 20595) op && active x 24129%num && active x 24168%num && adr then Some (CSRPortALU.CSRPortALU.data (CSRPortALU.CSRPortALU.op3 x)) else
 if CSRPortDecode.CSRPortDecode.testL 32 14 (from_nat 14 12403) op && active x 26329%num && active x 26368%num && active x 26375%num && adr then Some (CSRPortALU.CSRPortALU.data (CSRPortALU.CSRPortALU.op2 x)) else
 if CSRPortDecode.CSRPortDecode.testL 32 14 (from_nat 14 8307) op && active x 28500%num && active x 28538%num && active x 28545%num && adr then Some (CSRPortALU.CSRPortALU.data (CSRPortALU.CSRPortALU.op1 x)) else
 if CSRPortDecode.CSRPortDecode.testL 32 13 (from_nat 13 4211) op && active x 30666%num && active x 30706%num && adr then Some (CSRPortALU.CSRPortALU.data (CSRPortALU.CSRPortALU.op0 x)) else
 None.
Lemma guard (a b c z m:bool) (v:bits) (rest:option bits):
 (if a then if b then if c then if z then Some v else if m then Some v else rest else rest else rest else rest)=
 (if a && b && c && (z || m) then Some v else rest).
Proof. by case:a;case:b;case:c;case:z;case:m. Qed.
Lemma guard4 (a b c d z m:bool) (v:bits) (rest:option bits):
 (if a then if b then if c then if d then if z then Some v else if m then Some v else rest else rest else rest else rest else rest)=
 (if a && b && c && d && (z || m) then Some v else rest).
Proof. by case:a;case:b;case:c;case:d;case:z;case:m. Qed.
Section Decode.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation x:=(C.current_values state).
Lemma decode40939: CSRPortALU.CSRPortALU.operands x -> select40939 x=decoded true x.
Proof.
 move=> [_ [D0 [D1 [D2 [D3 [D4 [D5 [A5 [A4 [A3 [A2 [A1 A0]]]]]]]]]]]].
 have [W _]:=CSRBinding.address snap.
 have H19765:active x 19765%num=alias_hit true x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 15 lo_module_0_stmt_64009 Logic.eq_refl)) W). reflexivity. }
 have H20412:active x 20412%num=machine_hit true x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 22 lo_module_0_stmt_64016 Logic.eq_refl)) W). reflexivity. }
 have H22097:active x 22097%num=alias_hit true x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 29 lo_module_0_stmt_64023 Logic.eq_refl)) W). reflexivity. }
 have H22744:active x 22744%num=machine_hit true x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 36 lo_module_0_stmt_64030 Logic.eq_refl)) W). reflexivity. }
 have H24259:active x 24259%num=alias_hit true x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 43 lo_module_0_stmt_64037 Logic.eq_refl)) W). reflexivity. }
 have H24906:active x 24906%num=machine_hit true x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 50 lo_module_0_stmt_64044 Logic.eq_refl)) W). reflexivity. }
 have H26464:active x 26464%num=alias_hit true x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 57 lo_module_0_stmt_64051 Logic.eq_refl)) W). reflexivity. }
 have H27111:active x 27111%num=machine_hit true x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 64 lo_module_0_stmt_64058 Logic.eq_refl)) W). reflexivity. }
 have H28634:active x 28634%num=alias_hit true x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 71 lo_module_0_stmt_64065 Logic.eq_refl)) W). reflexivity. }
 have H29281:active x 29281%num=machine_hit true x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 78 lo_module_0_stmt_64072 Logic.eq_refl)) W). reflexivity. }
 have H31703:active x 31703%num=alias_hit true x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 85 lo_module_0_stmt_64079 Logic.eq_refl)) W). reflexivity. }
 have H40937:active x 40937%num=machine_hit true x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 6 lo_module_0_stmt_63997 Logic.eq_refl)) W). reflexivity. }
 rewrite /select40939 /choose.
 rewrite H19765 H20412 H22097 H22744 H24259 H24906 H26464 H27111 H28634 H29281 H31703 H40937.
 rewrite !guard4 !guard.
 rewrite /active A5 A4 A3 A2 A1 A0 D5 D4 D3 D2 D1 D0. reflexivity.
Qed.
Lemma decode40825: CSRPortALU.CSRPortALU.operands x -> select40825 x=decoded false x.
Proof.
 move=> [_ [D0 [D1 [D2 [D3 [D4 [D5 [A5 [A4 [A3 [A2 [A1 A0]]]]]]]]]]]].
 have [W _]:=CSRBinding.address snap.
 have H19760:active x 19760%num=alias_hit false x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 135 lo_module_0_stmt_64135 Logic.eq_refl)) W). reflexivity. }
 have H20407:active x 20407%num=machine_hit false x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 142 lo_module_0_stmt_64142 Logic.eq_refl)) W). reflexivity. }
 have H22092:active x 22092%num=alias_hit false x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 149 lo_module_0_stmt_64149 Logic.eq_refl)) W). reflexivity. }
 have H22739:active x 22739%num=machine_hit false x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 156 lo_module_0_stmt_64156 Logic.eq_refl)) W). reflexivity. }
 have H24254:active x 24254%num=alias_hit false x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 163 lo_module_0_stmt_64163 Logic.eq_refl)) W). reflexivity. }
 have H24901:active x 24901%num=machine_hit false x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 170 lo_module_0_stmt_64170 Logic.eq_refl)) W). reflexivity. }
 have H26459:active x 26459%num=alias_hit false x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 177 lo_module_0_stmt_64177 Logic.eq_refl)) W). reflexivity. }
 have H27106:active x 27106%num=machine_hit false x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 184 lo_module_0_stmt_64184 Logic.eq_refl)) W). reflexivity. }
 have H28629:active x 28629%num=alias_hit false x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 191 lo_module_0_stmt_64191 Logic.eq_refl)) W). reflexivity. }
 have H29276:active x 29276%num=machine_hit false x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 198 lo_module_0_stmt_64198 Logic.eq_refl)) W). reflexivity. }
 have H31698:active x 31698%num=alias_hit false x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 205 lo_module_0_stmt_64205 Logic.eq_refl)) W). reflexivity. }
 have H40823:active x 40823%num=machine_hit false x.
 { rewrite /active (CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 126 lo_module_0_stmt_64123 Logic.eq_refl)) W). reflexivity. }
 rewrite /select40825 /choose.
 rewrite H19760 H20407 H22092 H22739 H24254 H24901 H26459 H27106 H28629 H29276 H31698 H40823.
 rewrite !guard4 !guard.
 rewrite /active A5 A4 A3 A2 A1 A0 D5 D4 D3 D2 D1 D0. reflexivity.
Qed.
End Decode.
Definition accepted c x:=
 if active x 10444%num then Some (zeros 64) else
 if active x 11610%num then decoded c x else None.
Definition chronological c:=LatestVisibleWrite.latest (accepted c) norm (zeros 64).
Theorem actual choices input initial xs final past c:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some initial ->
 RFObservation.logged choices initial xs final past ->
 replay (bank_of c) past=chronological c past.
Proof.
 move=> Init Log. rewrite (history _ _ _ _ _ _ c Init Log).
 induction Log as [|p prev prior sample states st Log IH Eval Root];first reflexivity.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have Good:=CSRPortLocal.CSRPortLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortLocal.CSRPortLocal.good Root in Good.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Eq:port c (lane_store v)=accepted c (lane_store v).
 { unfold port,accepted,lane_store. destruct c.
   - by rewrite (decode40939 Snap (proj1 Good)).
   - by rewrite (decode40825 Snap (proj1 Good)). }
 change (value c (lane_store v::prior)=chronological c (lane_store v::prior)).
 unfold value,chronological in IH |- *. cbn [LatestVisibleWrite.latest]. by rewrite Eq IH.
Qed.
End RFJointCounterReference.

Definition counter_reference_audit :=
 (@RFJointCounterReference.payload,
  @RFJointCounterReference.selected40939,
  @RFJointCounterReference.selected40825,
  @RFJointCounterReference.step,
  @RFJointCounterReference.history,
  @RFJointCounterReference.decode40939,
  @RFJointCounterReference.decode40825,
  @RFJointCounterReference.actual).
Print Assumptions counter_reference_audit.
