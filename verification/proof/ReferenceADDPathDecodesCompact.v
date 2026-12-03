From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
Ltac ref_add_normalize_rhs H :=
 lazymatch type of H with ?left = ?right =>
 let reduced := eval vm_compute in right in change (left = reduced) in H end.
Definition reference_decode_path_stmts : seq DAC.stmt := [::lo_module_0_stmt_23790;lo_module_0_stmt_23791;lo_module_0_stmt_23794;lo_module_0_stmt_23795;lo_module_0_stmt_23798;lo_module_0_stmt_23799;lo_module_0_stmt_23802;lo_module_0_stmt_23803;lo_module_0_stmt_23806;lo_module_0_stmt_23807;lo_module_0_stmt_23810;lo_module_0_stmt_23811;lo_module_0_stmt_23830;lo_module_0_stmt_23831;lo_module_0_stmt_23835;lo_module_0_stmt_23836;lo_module_0_stmt_23840;lo_module_0_stmt_23841;lo_module_0_stmt_23845;lo_module_0_stmt_23846;lo_module_0_stmt_23850;lo_module_0_stmt_23851;lo_module_0_stmt_23855;lo_module_0_stmt_23856;lo_module_0_stmt_23860;lo_module_0_stmt_23861;lo_module_0_stmt_23865;lo_module_0_stmt_23866;lo_module_0_stmt_23870;lo_module_0_stmt_23871;lo_module_0_stmt_23875;lo_module_0_stmt_23876;lo_module_0_stmt_23880;lo_module_0_stmt_23881;lo_module_0_stmt_23885;lo_module_0_stmt_23886;lo_module_0_stmt_23890;lo_module_0_stmt_23891;lo_module_0_stmt_28926;lo_module_0_stmt_28927;lo_module_0_stmt_28928;lo_module_0_stmt_28929;lo_module_0_stmt_23895;lo_module_0_stmt_23896;lo_module_0_stmt_23897;lo_module_0_stmt_23898;lo_module_0_stmt_23899;lo_module_0_stmt_22950;lo_module_0_stmt_22951;lo_module_0_stmt_23159;lo_module_0_stmt_23160;lo_module_0_stmt_23161;lo_module_0_stmt_23162;lo_module_0_stmt_23163;lo_module_0_stmt_28930;lo_module_0_stmt_28931;lo_module_0_stmt_28932;lo_module_0_stmt_28933;lo_module_0_stmt_28934;lo_module_0_stmt_28935;lo_module_0_stmt_28936;lo_module_0_stmt_28937;lo_module_0_stmt_23914;lo_module_0_stmt_23915;lo_module_0_stmt_23916;lo_module_0_stmt_23917;lo_module_0_stmt_23918;lo_module_0_stmt_23919;lo_module_0_stmt_23920;lo_module_0_stmt_23921;lo_module_0_stmt_23925;lo_module_0_stmt_23926;lo_module_0_stmt_23927;lo_module_0_stmt_23928;lo_module_0_stmt_23929;lo_module_0_stmt_23930;lo_module_0_stmt_23931;lo_module_0_stmt_23932;lo_module_0_stmt_24622;lo_module_0_stmt_24623;lo_module_0_stmt_24639;lo_module_0_stmt_24640;lo_module_0_stmt_24641;lo_module_0_stmt_24642;lo_module_0_stmt_24643;lo_module_0_stmt_24644;lo_module_0_stmt_24645;lo_module_0_stmt_24646;lo_module_0_stmt_24658;lo_module_0_stmt_24659;lo_module_0_stmt_24660;lo_module_0_stmt_24661;lo_module_0_stmt_24662;lo_module_0_stmt_24663;lo_module_0_stmt_24664;lo_module_0_stmt_24665;lo_module_0_stmt_23936;lo_module_0_stmt_23937;lo_module_0_stmt_23938;lo_module_0_stmt_23939;lo_module_0_stmt_23940;lo_module_0_stmt_23941;lo_module_0_stmt_23942;lo_module_0_stmt_23943;lo_module_0_stmt_23944;lo_module_0_stmt_23945;lo_module_0_stmt_23946;lo_module_0_stmt_28938;lo_module_0_stmt_28939;lo_module_0_stmt_28940;lo_module_0_stmt_28941;lo_module_0_stmt_28942;lo_module_0_stmt_23962;lo_module_0_stmt_23963;lo_module_0_stmt_23964;lo_module_0_stmt_23965;lo_module_0_stmt_23966;lo_module_0_stmt_23967;lo_module_0_stmt_23968;lo_module_0_stmt_23969;lo_module_0_stmt_23970;lo_module_0_stmt_23971;lo_module_0_stmt_23976;lo_module_0_stmt_23977;lo_module_0_stmt_23978;lo_module_0_stmt_23979;lo_module_0_stmt_23980;lo_module_0_stmt_23981;lo_module_0_stmt_23982;lo_module_0_stmt_23983;lo_module_0_stmt_23984;lo_module_0_stmt_23985;lo_module_0_stmt_23986;lo_module_0_stmt_23987;lo_module_0_stmt_23988;lo_module_0_stmt_23993;lo_module_0_stmt_23994;lo_module_0_stmt_23995;lo_module_0_stmt_23996;lo_module_0_stmt_23997;lo_module_0_stmt_24002;lo_module_0_stmt_24003;lo_module_0_stmt_24004;lo_module_0_stmt_24005;lo_module_0_stmt_24006;lo_module_0_stmt_24747;lo_module_0_stmt_24748;lo_module_0_stmt_24749;lo_module_0_stmt_23368;lo_module_0_stmt_23369;lo_module_0_stmt_23574;lo_module_0_stmt_23575;lo_module_0_stmt_23576;lo_module_0_stmt_23577;lo_module_0_stmt_23578;lo_module_0_stmt_23783;lo_module_0_stmt_23784;lo_module_0_stmt_24029;lo_module_0_stmt_24030;lo_module_0_stmt_24033;lo_module_0_stmt_24034;lo_module_0_stmt_24038;lo_module_0_stmt_24039;lo_module_0_stmt_24043;lo_module_0_stmt_24044;lo_module_0_stmt_24048;lo_module_0_stmt_24049;lo_module_0_stmt_24053;lo_module_0_stmt_24054;lo_module_0_stmt_24058;lo_module_0_stmt_24059;lo_module_0_stmt_24063;lo_module_0_stmt_24064;lo_module_0_stmt_24068;lo_module_0_stmt_24069;lo_module_0_stmt_24073;lo_module_0_stmt_24074;lo_module_0_stmt_24077;lo_module_0_stmt_24078;lo_module_0_stmt_24081;lo_module_0_stmt_24082;lo_module_0_stmt_24085;lo_module_0_stmt_24086;lo_module_0_stmt_24089;lo_module_0_stmt_24090;lo_module_0_stmt_24093;lo_module_0_stmt_24094;lo_module_0_stmt_24097;lo_module_0_stmt_24098;lo_module_0_stmt_24128;lo_module_0_stmt_24129;lo_module_0_stmt_24132;lo_module_0_stmt_24133;lo_module_0_stmt_24136;lo_module_0_stmt_24137;lo_module_0_stmt_24140;lo_module_0_stmt_24141;lo_module_0_stmt_24144;lo_module_0_stmt_24145;lo_module_0_stmt_24184;lo_module_0_stmt_24185;lo_module_0_stmt_25010;lo_module_0_stmt_25011;lo_module_0_stmt_24188;lo_module_0_stmt_24189;lo_module_0_stmt_24193;lo_module_0_stmt_24194;lo_module_0_stmt_24198;lo_module_0_stmt_24199;lo_module_0_stmt_24203;lo_module_0_stmt_24204;lo_module_0_stmt_24208;lo_module_0_stmt_24209;lo_module_0_stmt_24213;lo_module_0_stmt_24214;lo_module_0_stmt_24218;lo_module_0_stmt_24219;lo_module_0_stmt_24223;lo_module_0_stmt_24224;lo_module_0_stmt_24228;lo_module_0_stmt_24229;lo_module_0_stmt_24233;lo_module_0_stmt_24234].
Theorem reference_add_x1_x2_x3_path_decodes_compact choices phase path te store :
 TE.vtyp (14936%num) te = Fuint 32 ->
 Store.acc (14936%num) store = from_nat 32 3211443 ->
 List.Forall (dut_add64_node_equation choices phase path te store) reference_decode_path_stmts ->
 Store.acc (15276%num) store = [::false] /\
 Store.acc (16207%num) store = [::false] /\
 Store.acc (17133%num) store = [::false] /\
 Store.acc (18066%num) store = [::false] /\
 Store.acc (18992%num) store = [::false] /\
 Store.acc (19917%num) store = [::false] /\
 Store.acc (22386%num) store = [::false] /\
 Store.acc (22472%num) store = [::false] /\
 Store.acc (22568%num) store = [::false] /\
 Store.acc (22654%num) store = [::false] /\
 Store.acc (22754%num) store = [::false] /\
 Store.acc (22838%num) store = [::false] /\
 Store.acc (22919%num) store = [::false] /\
 Store.acc (23013%num) store = [::false] /\
 Store.acc (23094%num) store = [::false] /\
 Store.acc (23191%num) store = [::false] /\
 Store.acc (23269%num) store = [::false] /\
 Store.acc (23352%num) store = [::false] /\
 Store.acc (23433%num) store = [::false] /\
 Store.acc (23511%num) store = [::false] /\
 Store.acc (23665%num) store = [::false] /\
 Store.acc (23817%num) store = [::false] /\
 Store.acc (24204%num) store = [::false] /\
 Store.acc (24778%num) store = [::false] /\
 Store.acc (25100%num) store = [::false] /\
 Store.acc (25246%num) store = [::false] /\
 Store.acc (25391%num) store = [::false] /\
 Store.acc (25536%num) store = [::false] /\
 Store.acc (25679%num) store = [::false] /\
 Store.acc (25755%num) store = [::false] /\
 Store.acc (25830%num) store = [::false] /\
 Store.acc (25944%num) store = [::false] /\
 Store.acc (26061%num) store = [::false] /\
 Store.acc (26176%num) store = [::false] /\
 Store.acc (26257%num) store = [::false] /\
 Store.acc (26383%num) store = [::false] /\
 Store.acc (26510%num) store = [::false] /\
 Store.acc (26604%num) store = [::false] /\
 Store.acc (26790%num) store = [::false] /\
 Store.acc (26816%num) store = [::false] /\
 Store.acc (27167%num) store = [::false] /\
 Store.acc (27790%num) store = [::false] /\
 Store.acc (28347%num) store = [::false] /\
 Store.acc (28704%num) store = [::false] /\
 Store.acc (29060%num) store = [::false] /\
 Store.acc (29145%num) store = [::false] /\
 Store.acc (29230%num) store = [::false] /\
 Store.acc (29314%num) store = [::false] /\
 Store.acc (29398%num) store = [::false] /\
 Store.acc (29483%num) store = [::false] /\
 Store.acc (29563%num) store = [::false] /\
 Store.acc (29641%num) store = [::false] /\
 Store.acc (29719%num) store = [::false] /\
 Store.acc (29801%num) store = [::false] /\
 Store.acc (29881%num) store = [::false] /\
 Store.acc (29962%num) store = [::false] /\
 Store.acc (30039%num) store = [::false] /\
 Store.acc (30114%num) store = [::false] /\
 Store.acc (30189%num) store = [::false] /\
 Store.acc (31021%num) store = [::false] /\
 Store.acc (31377%num) store = [::false] /\
 Store.acc (31682%num) store = [::false] /\
 Store.acc (32041%num) store = [::false] /\
 Store.acc (32400%num) store = [::false] /\
 Store.acc (32893%num) store = [::false] /\
 Store.acc (33018%num) store = [::false] /\
 Store.acc (33131%num) store = [::false] /\
 Store.acc (33211%num) store = [::false] /\
 Store.acc (33289%num) store = [::false] /\
 Store.acc (33367%num) store = [::false] /\
 Store.acc (33445%num) store = [::false] /\
 Store.acc (33522%num) store = [::false] /\
 Store.acc (33599%num) store = [::false] /\
 Store.acc (33676%num) store = [::false] /\
 Store.acc (33754%num) store = [::false] /\
 Store.acc (33834%num) store = [::true].
Proof.
 move=> T14936 V14936 Equations.
 have E40510 := List.Forall_inv Equations.
 have Rest0 := List.Forall_inv_tail Equations.
 have [T40510 V40510] := dut_add64_node_legacy_value choices phase path te store _ _ E40510 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40510. rewrite ?T14936 in T40510. ref_add_normalize_rhs T40510.
 cbn [DAL.type_of_fexpr] in V40510. unfold DAC.value in V40510.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40510.
 rewrite ?T14936 ?V14936 in V40510. ref_add_normalize_rhs V40510.
 have E15276 := List.Forall_inv Rest0.
 have Rest1 := List.Forall_inv_tail Rest0.
 have [T15276 V15276] := dut_add64_node_legacy_value choices phase path te store _ _ E15276 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T15276. rewrite ?T40510 in T15276. ref_add_normalize_rhs T15276.
 cbn [DAL.type_of_fexpr] in V15276. unfold DAC.value in V15276.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V15276.
 rewrite ?T40510 ?V40510 in V15276. ref_add_normalize_rhs V15276.
 have E40509 := List.Forall_inv Rest1.
 have Rest2 := List.Forall_inv_tail Rest1.
 have [T40509 V40509] := dut_add64_node_legacy_value choices phase path te store _ _ E40509 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40509. rewrite ?T14936 in T40509. ref_add_normalize_rhs T40509.
 cbn [DAL.type_of_fexpr] in V40509. unfold DAC.value in V40509.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40509.
 rewrite ?T14936 ?V14936 in V40509. ref_add_normalize_rhs V40509.
 have E16207 := List.Forall_inv Rest2.
 have Rest3 := List.Forall_inv_tail Rest2.
 have [T16207 V16207] := dut_add64_node_legacy_value choices phase path te store _ _ E16207 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T16207. rewrite ?T40509 in T16207. ref_add_normalize_rhs T16207.
 cbn [DAL.type_of_fexpr] in V16207. unfold DAC.value in V16207.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V16207.
 rewrite ?T40509 ?V40509 in V16207. ref_add_normalize_rhs V16207.
 have E40508 := List.Forall_inv Rest3.
 have Rest4 := List.Forall_inv_tail Rest3.
 have [T40508 V40508] := dut_add64_node_legacy_value choices phase path te store _ _ E40508 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40508. rewrite ?T14936 in T40508. ref_add_normalize_rhs T40508.
 cbn [DAL.type_of_fexpr] in V40508. unfold DAC.value in V40508.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40508.
 rewrite ?T14936 ?V14936 in V40508. ref_add_normalize_rhs V40508.
 have E17133 := List.Forall_inv Rest4.
 have Rest5 := List.Forall_inv_tail Rest4.
 have [T17133 V17133] := dut_add64_node_legacy_value choices phase path te store _ _ E17133 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T17133. rewrite ?T40508 in T17133. ref_add_normalize_rhs T17133.
 cbn [DAL.type_of_fexpr] in V17133. unfold DAC.value in V17133.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V17133.
 rewrite ?T40508 ?V40508 in V17133. ref_add_normalize_rhs V17133.
 have E40507 := List.Forall_inv Rest5.
 have Rest6 := List.Forall_inv_tail Rest5.
 have [T40507 V40507] := dut_add64_node_legacy_value choices phase path te store _ _ E40507 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40507. rewrite ?T14936 in T40507. ref_add_normalize_rhs T40507.
 cbn [DAL.type_of_fexpr] in V40507. unfold DAC.value in V40507.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40507.
 rewrite ?T14936 ?V14936 in V40507. ref_add_normalize_rhs V40507.
 have E18066 := List.Forall_inv Rest6.
 have Rest7 := List.Forall_inv_tail Rest6.
 have [T18066 V18066] := dut_add64_node_legacy_value choices phase path te store _ _ E18066 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T18066. rewrite ?T40507 in T18066. ref_add_normalize_rhs T18066.
 cbn [DAL.type_of_fexpr] in V18066. unfold DAC.value in V18066.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V18066.
 rewrite ?T40507 ?V40507 in V18066. ref_add_normalize_rhs V18066.
 have E40506 := List.Forall_inv Rest7.
 have Rest8 := List.Forall_inv_tail Rest7.
 have [T40506 V40506] := dut_add64_node_legacy_value choices phase path te store _ _ E40506 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40506. rewrite ?T14936 in T40506. ref_add_normalize_rhs T40506.
 cbn [DAL.type_of_fexpr] in V40506. unfold DAC.value in V40506.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40506.
 rewrite ?T14936 ?V14936 in V40506. ref_add_normalize_rhs V40506.
 have E18992 := List.Forall_inv Rest8.
 have Rest9 := List.Forall_inv_tail Rest8.
 have [T18992 V18992] := dut_add64_node_legacy_value choices phase path te store _ _ E18992 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T18992. rewrite ?T40506 in T18992. ref_add_normalize_rhs T18992.
 cbn [DAL.type_of_fexpr] in V18992. unfold DAC.value in V18992.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V18992.
 rewrite ?T40506 ?V40506 in V18992. ref_add_normalize_rhs V18992.
 have E40505 := List.Forall_inv Rest9.
 have Rest10 := List.Forall_inv_tail Rest9.
 have [T40505 V40505] := dut_add64_node_legacy_value choices phase path te store _ _ E40505 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40505. rewrite ?T14936 in T40505. ref_add_normalize_rhs T40505.
 cbn [DAL.type_of_fexpr] in V40505. unfold DAC.value in V40505.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40505.
 rewrite ?T14936 ?V14936 in V40505. ref_add_normalize_rhs V40505.
 have E19917 := List.Forall_inv Rest10.
 have Rest11 := List.Forall_inv_tail Rest10.
 have [T19917 V19917] := dut_add64_node_legacy_value choices phase path te store _ _ E19917 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T19917. rewrite ?T40505 in T19917. ref_add_normalize_rhs T19917.
 cbn [DAL.type_of_fexpr] in V19917. unfold DAC.value in V19917.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V19917.
 rewrite ?T40505 ?V40505 in V19917. ref_add_normalize_rhs V19917.
 have E40500 := List.Forall_inv Rest11.
 have Rest12 := List.Forall_inv_tail Rest11.
 have [T40500 V40500] := dut_add64_node_legacy_value choices phase path te store _ _ E40500 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40500. rewrite ?T14936 in T40500. ref_add_normalize_rhs T40500.
 cbn [DAL.type_of_fexpr] in V40500. unfold DAC.value in V40500.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40500.
 rewrite ?T14936 ?V14936 in V40500. ref_add_normalize_rhs V40500.
 have E22386 := List.Forall_inv Rest12.
 have Rest13 := List.Forall_inv_tail Rest12.
 have [T22386 V22386] := dut_add64_node_legacy_value choices phase path te store _ _ E22386 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T22386. rewrite ?T40500 in T22386. ref_add_normalize_rhs T22386.
 cbn [DAL.type_of_fexpr] in V22386. unfold DAC.value in V22386.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V22386.
 rewrite ?T40500 ?V40500 in V22386. ref_add_normalize_rhs V22386.
 have E40499 := List.Forall_inv Rest13.
 have Rest14 := List.Forall_inv_tail Rest13.
 have [T40499 V40499] := dut_add64_node_legacy_value choices phase path te store _ _ E40499 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40499. rewrite ?T14936 in T40499. ref_add_normalize_rhs T40499.
 cbn [DAL.type_of_fexpr] in V40499. unfold DAC.value in V40499.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40499.
 rewrite ?T14936 ?V14936 in V40499. ref_add_normalize_rhs V40499.
 have E22472 := List.Forall_inv Rest14.
 have Rest15 := List.Forall_inv_tail Rest14.
 have [T22472 V22472] := dut_add64_node_legacy_value choices phase path te store _ _ E22472 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T22472. rewrite ?T40499 in T22472. ref_add_normalize_rhs T22472.
 cbn [DAL.type_of_fexpr] in V22472. unfold DAC.value in V22472.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V22472.
 rewrite ?T40499 ?V40499 in V22472. ref_add_normalize_rhs V22472.
 have E40498 := List.Forall_inv Rest15.
 have Rest16 := List.Forall_inv_tail Rest15.
 have [T40498 V40498] := dut_add64_node_legacy_value choices phase path te store _ _ E40498 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40498. rewrite ?T14936 in T40498. ref_add_normalize_rhs T40498.
 cbn [DAL.type_of_fexpr] in V40498. unfold DAC.value in V40498.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40498.
 rewrite ?T14936 ?V14936 in V40498. ref_add_normalize_rhs V40498.
 have E22568 := List.Forall_inv Rest16.
 have Rest17 := List.Forall_inv_tail Rest16.
 have [T22568 V22568] := dut_add64_node_legacy_value choices phase path te store _ _ E22568 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T22568. rewrite ?T40498 in T22568. ref_add_normalize_rhs T22568.
 cbn [DAL.type_of_fexpr] in V22568. unfold DAC.value in V22568.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V22568.
 rewrite ?T40498 ?V40498 in V22568. ref_add_normalize_rhs V22568.
 have E40497 := List.Forall_inv Rest17.
 have Rest18 := List.Forall_inv_tail Rest17.
 have [T40497 V40497] := dut_add64_node_legacy_value choices phase path te store _ _ E40497 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40497. rewrite ?T14936 in T40497. ref_add_normalize_rhs T40497.
 cbn [DAL.type_of_fexpr] in V40497. unfold DAC.value in V40497.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40497.
 rewrite ?T14936 ?V14936 in V40497. ref_add_normalize_rhs V40497.
 have E22654 := List.Forall_inv Rest18.
 have Rest19 := List.Forall_inv_tail Rest18.
 have [T22654 V22654] := dut_add64_node_legacy_value choices phase path te store _ _ E22654 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T22654. rewrite ?T40497 in T22654. ref_add_normalize_rhs T22654.
 cbn [DAL.type_of_fexpr] in V22654. unfold DAC.value in V22654.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V22654.
 rewrite ?T40497 ?V40497 in V22654. ref_add_normalize_rhs V22654.
 have E40496 := List.Forall_inv Rest19.
 have Rest20 := List.Forall_inv_tail Rest19.
 have [T40496 V40496] := dut_add64_node_legacy_value choices phase path te store _ _ E40496 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40496. rewrite ?T14936 in T40496. ref_add_normalize_rhs T40496.
 cbn [DAL.type_of_fexpr] in V40496. unfold DAC.value in V40496.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40496.
 rewrite ?T14936 ?V14936 in V40496. ref_add_normalize_rhs V40496.
 have E22754 := List.Forall_inv Rest20.
 have Rest21 := List.Forall_inv_tail Rest20.
 have [T22754 V22754] := dut_add64_node_legacy_value choices phase path te store _ _ E22754 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T22754. rewrite ?T40496 in T22754. ref_add_normalize_rhs T22754.
 cbn [DAL.type_of_fexpr] in V22754. unfold DAC.value in V22754.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V22754.
 rewrite ?T40496 ?V40496 in V22754. ref_add_normalize_rhs V22754.
 have E40495 := List.Forall_inv Rest21.
 have Rest22 := List.Forall_inv_tail Rest21.
 have [T40495 V40495] := dut_add64_node_legacy_value choices phase path te store _ _ E40495 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40495. rewrite ?T14936 in T40495. ref_add_normalize_rhs T40495.
 cbn [DAL.type_of_fexpr] in V40495. unfold DAC.value in V40495.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40495.
 rewrite ?T14936 ?V14936 in V40495. ref_add_normalize_rhs V40495.
 have E22838 := List.Forall_inv Rest22.
 have Rest23 := List.Forall_inv_tail Rest22.
 have [T22838 V22838] := dut_add64_node_legacy_value choices phase path te store _ _ E22838 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T22838. rewrite ?T40495 in T22838. ref_add_normalize_rhs T22838.
 cbn [DAL.type_of_fexpr] in V22838. unfold DAC.value in V22838.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V22838.
 rewrite ?T40495 ?V40495 in V22838. ref_add_normalize_rhs V22838.
 have E40494 := List.Forall_inv Rest23.
 have Rest24 := List.Forall_inv_tail Rest23.
 have [T40494 V40494] := dut_add64_node_legacy_value choices phase path te store _ _ E40494 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40494. rewrite ?T14936 in T40494. ref_add_normalize_rhs T40494.
 cbn [DAL.type_of_fexpr] in V40494. unfold DAC.value in V40494.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40494.
 rewrite ?T14936 ?V14936 in V40494. ref_add_normalize_rhs V40494.
 have E22919 := List.Forall_inv Rest24.
 have Rest25 := List.Forall_inv_tail Rest24.
 have [T22919 V22919] := dut_add64_node_legacy_value choices phase path te store _ _ E22919 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T22919. rewrite ?T40494 in T22919. ref_add_normalize_rhs T22919.
 cbn [DAL.type_of_fexpr] in V22919. unfold DAC.value in V22919.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V22919.
 rewrite ?T40494 ?V40494 in V22919. ref_add_normalize_rhs V22919.
 have E40493 := List.Forall_inv Rest25.
 have Rest26 := List.Forall_inv_tail Rest25.
 have [T40493 V40493] := dut_add64_node_legacy_value choices phase path te store _ _ E40493 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40493. rewrite ?T14936 in T40493. ref_add_normalize_rhs T40493.
 cbn [DAL.type_of_fexpr] in V40493. unfold DAC.value in V40493.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40493.
 rewrite ?T14936 ?V14936 in V40493. ref_add_normalize_rhs V40493.
 have E23013 := List.Forall_inv Rest26.
 have Rest27 := List.Forall_inv_tail Rest26.
 have [T23013 V23013] := dut_add64_node_legacy_value choices phase path te store _ _ E23013 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T23013. rewrite ?T40493 in T23013. ref_add_normalize_rhs T23013.
 cbn [DAL.type_of_fexpr] in V23013. unfold DAC.value in V23013.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V23013.
 rewrite ?T40493 ?V40493 in V23013. ref_add_normalize_rhs V23013.
 have E40492 := List.Forall_inv Rest27.
 have Rest28 := List.Forall_inv_tail Rest27.
 have [T40492 V40492] := dut_add64_node_legacy_value choices phase path te store _ _ E40492 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40492. rewrite ?T14936 in T40492. ref_add_normalize_rhs T40492.
 cbn [DAL.type_of_fexpr] in V40492. unfold DAC.value in V40492.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40492.
 rewrite ?T14936 ?V14936 in V40492. ref_add_normalize_rhs V40492.
 have E23094 := List.Forall_inv Rest28.
 have Rest29 := List.Forall_inv_tail Rest28.
 have [T23094 V23094] := dut_add64_node_legacy_value choices phase path te store _ _ E23094 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T23094. rewrite ?T40492 in T23094. ref_add_normalize_rhs T23094.
 cbn [DAL.type_of_fexpr] in V23094. unfold DAC.value in V23094.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V23094.
 rewrite ?T40492 ?V40492 in V23094. ref_add_normalize_rhs V23094.
 have E40491 := List.Forall_inv Rest29.
 have Rest30 := List.Forall_inv_tail Rest29.
 have [T40491 V40491] := dut_add64_node_legacy_value choices phase path te store _ _ E40491 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40491. rewrite ?T14936 in T40491. ref_add_normalize_rhs T40491.
 cbn [DAL.type_of_fexpr] in V40491. unfold DAC.value in V40491.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40491.
 rewrite ?T14936 ?V14936 in V40491. ref_add_normalize_rhs V40491.
 have E23191 := List.Forall_inv Rest30.
 have Rest31 := List.Forall_inv_tail Rest30.
 have [T23191 V23191] := dut_add64_node_legacy_value choices phase path te store _ _ E23191 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T23191. rewrite ?T40491 in T23191. ref_add_normalize_rhs T23191.
 cbn [DAL.type_of_fexpr] in V23191. unfold DAC.value in V23191.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V23191.
 rewrite ?T40491 ?V40491 in V23191. ref_add_normalize_rhs V23191.
 have E40490 := List.Forall_inv Rest31.
 have Rest32 := List.Forall_inv_tail Rest31.
 have [T40490 V40490] := dut_add64_node_legacy_value choices phase path te store _ _ E40490 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40490. rewrite ?T14936 in T40490. ref_add_normalize_rhs T40490.
 cbn [DAL.type_of_fexpr] in V40490. unfold DAC.value in V40490.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40490.
 rewrite ?T14936 ?V14936 in V40490. ref_add_normalize_rhs V40490.
 have E23269 := List.Forall_inv Rest32.
 have Rest33 := List.Forall_inv_tail Rest32.
 have [T23269 V23269] := dut_add64_node_legacy_value choices phase path te store _ _ E23269 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T23269. rewrite ?T40490 in T23269. ref_add_normalize_rhs T23269.
 cbn [DAL.type_of_fexpr] in V23269. unfold DAC.value in V23269.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V23269.
 rewrite ?T40490 ?V40490 in V23269. ref_add_normalize_rhs V23269.
 have E40489 := List.Forall_inv Rest33.
 have Rest34 := List.Forall_inv_tail Rest33.
 have [T40489 V40489] := dut_add64_node_legacy_value choices phase path te store _ _ E40489 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40489. rewrite ?T14936 in T40489. ref_add_normalize_rhs T40489.
 cbn [DAL.type_of_fexpr] in V40489. unfold DAC.value in V40489.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40489.
 rewrite ?T14936 ?V14936 in V40489. ref_add_normalize_rhs V40489.
 have E23352 := List.Forall_inv Rest34.
 have Rest35 := List.Forall_inv_tail Rest34.
 have [T23352 V23352] := dut_add64_node_legacy_value choices phase path te store _ _ E23352 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T23352. rewrite ?T40489 in T23352. ref_add_normalize_rhs T23352.
 cbn [DAL.type_of_fexpr] in V23352. unfold DAC.value in V23352.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V23352.
 rewrite ?T40489 ?V40489 in V23352. ref_add_normalize_rhs V23352.
 have E40488 := List.Forall_inv Rest35.
 have Rest36 := List.Forall_inv_tail Rest35.
 have [T40488 V40488] := dut_add64_node_legacy_value choices phase path te store _ _ E40488 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40488. rewrite ?T14936 in T40488. ref_add_normalize_rhs T40488.
 cbn [DAL.type_of_fexpr] in V40488. unfold DAC.value in V40488.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40488.
 rewrite ?T14936 ?V14936 in V40488. ref_add_normalize_rhs V40488.
 have E23433 := List.Forall_inv Rest36.
 have Rest37 := List.Forall_inv_tail Rest36.
 have [T23433 V23433] := dut_add64_node_legacy_value choices phase path te store _ _ E23433 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T23433. rewrite ?T40488 in T23433. ref_add_normalize_rhs T23433.
 cbn [DAL.type_of_fexpr] in V23433. unfold DAC.value in V23433.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V23433.
 rewrite ?T40488 ?V40488 in V23433. ref_add_normalize_rhs V23433.
 have E36072 := List.Forall_inv Rest37.
 have Rest38 := List.Forall_inv_tail Rest37.
 have [T36072 V36072] := dut_add64_node_legacy_value choices phase path te store _ _ E36072 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T36072. rewrite ?T14936 in T36072. ref_add_normalize_rhs T36072.
 cbn [DAL.type_of_fexpr] in V36072. unfold DAC.value in V36072.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V36072.
 rewrite ?T14936 ?V14936 in V36072. ref_add_normalize_rhs V36072.
 have E23511 := List.Forall_inv Rest38.
 have Rest39 := List.Forall_inv_tail Rest38.
 have [T23511 V23511] := dut_add64_node_legacy_value choices phase path te store _ _ E23511 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T23511. rewrite ?T36072 in T23511. ref_add_normalize_rhs T23511.
 cbn [DAL.type_of_fexpr] in V23511. unfold DAC.value in V23511.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V23511.
 rewrite ?T36072 ?V36072 in V23511. ref_add_normalize_rhs V23511.
 have E36071 := List.Forall_inv Rest39.
 have Rest40 := List.Forall_inv_tail Rest39.
 have [T36071 V36071] := dut_add64_node_legacy_value choices phase path te store _ _ E36071 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T36071. rewrite ?T14936 in T36071. ref_add_normalize_rhs T36071.
 cbn [DAL.type_of_fexpr] in V36071. unfold DAC.value in V36071.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V36071.
 rewrite ?T14936 ?V14936 in V36071. ref_add_normalize_rhs V36071.
 have E23665 := List.Forall_inv Rest40.
 have Rest41 := List.Forall_inv_tail Rest40.
 have [T23665 V23665] := dut_add64_node_legacy_value choices phase path te store _ _ E23665 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T23665. rewrite ?T36071 in T23665. ref_add_normalize_rhs T23665.
 cbn [DAL.type_of_fexpr] in V23665. unfold DAC.value in V23665.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V23665.
 rewrite ?T36071 ?V36071 in V23665. ref_add_normalize_rhs V23665.
 have E40487 := List.Forall_inv Rest41.
 have Rest42 := List.Forall_inv_tail Rest41.
 have [T40487 V40487] := dut_add64_node_legacy_value choices phase path te store _ _ E40487 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40487. rewrite ?T14936 in T40487. ref_add_normalize_rhs T40487.
 cbn [DAL.type_of_fexpr] in V40487. unfold DAC.value in V40487.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40487.
 rewrite ?T14936 ?V14936 in V40487. ref_add_normalize_rhs V40487.
 have E40485 := List.Forall_inv Rest42.
 have Rest43 := List.Forall_inv_tail Rest42.
 have [T40485 V40485] := dut_add64_node_legacy_value choices phase path te store _ _ E40485 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40485. rewrite ?T40487 in T40485. ref_add_normalize_rhs T40485.
 cbn [DAL.type_of_fexpr] in V40485. unfold DAC.value in V40485.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40485.
 rewrite ?T40487 ?V40487 in V40485. ref_add_normalize_rhs V40485.
 have E40486 := List.Forall_inv Rest43.
 have Rest44 := List.Forall_inv_tail Rest43.
 have [T40486 V40486] := dut_add64_node_legacy_value choices phase path te store _ _ E40486 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40486. rewrite ?T14936 in T40486. ref_add_normalize_rhs T40486.
 cbn [DAL.type_of_fexpr] in V40486. unfold DAC.value in V40486.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40486.
 rewrite ?T14936 ?V14936 in V40486. ref_add_normalize_rhs V40486.
 have E40484 := List.Forall_inv Rest44.
 have Rest45 := List.Forall_inv_tail Rest44.
 have [T40484 V40484] := dut_add64_node_legacy_value choices phase path te store _ _ E40484 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40484. rewrite ?T40486 in T40484. ref_add_normalize_rhs T40484.
 cbn [DAL.type_of_fexpr] in V40484. unfold DAC.value in V40484.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40484.
 rewrite ?T40486 ?V40486 in V40484. ref_add_normalize_rhs V40484.
 have E23817 := List.Forall_inv Rest45.
 have Rest46 := List.Forall_inv_tail Rest45.
 have [T23817 V23817] := dut_add64_node_legacy_value choices phase path te store _ _ E23817 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T23817. rewrite ?T40485 ?T40484 in T23817. ref_add_normalize_rhs T23817.
 cbn [DAL.type_of_fexpr] in V23817. unfold DAC.value in V23817.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V23817.
 rewrite ?T40485 ?V40485 ?T40484 ?V40484 in V23817. ref_add_normalize_rhs V23817.
 have E41230 := List.Forall_inv Rest46.
 have Rest47 := List.Forall_inv_tail Rest46.
 have [T41230 V41230] := dut_add64_node_legacy_value choices phase path te store _ _ E41230 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T41230. rewrite ?T14936 in T41230. ref_add_normalize_rhs T41230.
 cbn [DAL.type_of_fexpr] in V41230. unfold DAC.value in V41230.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V41230.
 rewrite ?T14936 ?V14936 in V41230. ref_add_normalize_rhs V41230.
 have E24204 := List.Forall_inv Rest47.
 have Rest48 := List.Forall_inv_tail Rest47.
 have [T24204 V24204] := dut_add64_node_legacy_value choices phase path te store _ _ E24204 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T24204. rewrite ?T41230 in T24204. ref_add_normalize_rhs T24204.
 cbn [DAL.type_of_fexpr] in V24204. unfold DAC.value in V24204.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V24204.
 rewrite ?T41230 ?V41230 in V24204. ref_add_normalize_rhs V24204.
 have E41052 := List.Forall_inv Rest48.
 have Rest49 := List.Forall_inv_tail Rest48.
 have [T41052 V41052] := dut_add64_node_legacy_value choices phase path te store _ _ E41052 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T41052. rewrite ?T14936 in T41052. ref_add_normalize_rhs T41052.
 cbn [DAL.type_of_fexpr] in V41052. unfold DAC.value in V41052.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V41052.
 rewrite ?T14936 ?V14936 in V41052. ref_add_normalize_rhs V41052.
 have E41050 := List.Forall_inv Rest49.
 have Rest50 := List.Forall_inv_tail Rest49.
 have [T41050 V41050] := dut_add64_node_legacy_value choices phase path te store _ _ E41050 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T41050. rewrite ?T41052 in T41050. ref_add_normalize_rhs T41050.
 cbn [DAL.type_of_fexpr] in V41050. unfold DAC.value in V41050.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V41050.
 rewrite ?T41052 ?V41052 in V41050. ref_add_normalize_rhs V41050.
 have E41051 := List.Forall_inv Rest50.
 have Rest51 := List.Forall_inv_tail Rest50.
 have [T41051 V41051] := dut_add64_node_legacy_value choices phase path te store _ _ E41051 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T41051. rewrite ?T14936 in T41051. ref_add_normalize_rhs T41051.
 cbn [DAL.type_of_fexpr] in V41051. unfold DAC.value in V41051.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V41051.
 rewrite ?T14936 ?V14936 in V41051. ref_add_normalize_rhs V41051.
 have E41049 := List.Forall_inv Rest51.
 have Rest52 := List.Forall_inv_tail Rest51.
 have [T41049 V41049] := dut_add64_node_legacy_value choices phase path te store _ _ E41049 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T41049. rewrite ?T41051 in T41049. ref_add_normalize_rhs T41049.
 cbn [DAL.type_of_fexpr] in V41049. unfold DAC.value in V41049.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V41049.
 rewrite ?T41051 ?V41051 in V41049. ref_add_normalize_rhs V41049.
 have E24778 := List.Forall_inv Rest52.
 have Rest53 := List.Forall_inv_tail Rest52.
 have [T24778 V24778] := dut_add64_node_legacy_value choices phase path te store _ _ E24778 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T24778. rewrite ?T41050 ?T41049 in T24778. ref_add_normalize_rhs T24778.
 cbn [DAL.type_of_fexpr] in V24778. unfold DAC.value in V24778.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V24778.
 rewrite ?T41050 ?V41050 ?T41049 ?V41049 in V24778. ref_add_normalize_rhs V24778.
 have E36070 := List.Forall_inv Rest53.
 have Rest54 := List.Forall_inv_tail Rest53.
 have [T36070 V36070] := dut_add64_node_legacy_value choices phase path te store _ _ E36070 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T36070. rewrite ?T14936 in T36070. ref_add_normalize_rhs T36070.
 cbn [DAL.type_of_fexpr] in V36070. unfold DAC.value in V36070.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V36070.
 rewrite ?T14936 ?V14936 in V36070. ref_add_normalize_rhs V36070.
 have E25100 := List.Forall_inv Rest54.
 have Rest55 := List.Forall_inv_tail Rest54.
 have [T25100 V25100] := dut_add64_node_legacy_value choices phase path te store _ _ E25100 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T25100. rewrite ?T36070 in T25100. ref_add_normalize_rhs T25100.
 cbn [DAL.type_of_fexpr] in V25100. unfold DAC.value in V25100.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V25100.
 rewrite ?T36070 ?V36070 in V25100. ref_add_normalize_rhs V25100.
 have E36069 := List.Forall_inv Rest55.
 have Rest56 := List.Forall_inv_tail Rest55.
 have [T36069 V36069] := dut_add64_node_legacy_value choices phase path te store _ _ E36069 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T36069. rewrite ?T14936 in T36069. ref_add_normalize_rhs T36069.
 cbn [DAL.type_of_fexpr] in V36069. unfold DAC.value in V36069.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V36069.
 rewrite ?T14936 ?V14936 in V36069. ref_add_normalize_rhs V36069.
 have E25246 := List.Forall_inv Rest56.
 have Rest57 := List.Forall_inv_tail Rest56.
 have [T25246 V25246] := dut_add64_node_legacy_value choices phase path te store _ _ E25246 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T25246. rewrite ?T36069 in T25246. ref_add_normalize_rhs T25246.
 cbn [DAL.type_of_fexpr] in V25246. unfold DAC.value in V25246.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V25246.
 rewrite ?T36069 ?V36069 in V25246. ref_add_normalize_rhs V25246.
 have E36068 := List.Forall_inv Rest57.
 have Rest58 := List.Forall_inv_tail Rest57.
 have [T36068 V36068] := dut_add64_node_legacy_value choices phase path te store _ _ E36068 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T36068. rewrite ?T14936 in T36068. ref_add_normalize_rhs T36068.
 cbn [DAL.type_of_fexpr] in V36068. unfold DAC.value in V36068.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V36068.
 rewrite ?T14936 ?V14936 in V36068. ref_add_normalize_rhs V36068.
 have E25391 := List.Forall_inv Rest58.
 have Rest59 := List.Forall_inv_tail Rest58.
 have [T25391 V25391] := dut_add64_node_legacy_value choices phase path te store _ _ E25391 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T25391. rewrite ?T36068 in T25391. ref_add_normalize_rhs T25391.
 cbn [DAL.type_of_fexpr] in V25391. unfold DAC.value in V25391.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V25391.
 rewrite ?T36068 ?V36068 in V25391. ref_add_normalize_rhs V25391.
 have E36067 := List.Forall_inv Rest59.
 have Rest60 := List.Forall_inv_tail Rest59.
 have [T36067 V36067] := dut_add64_node_legacy_value choices phase path te store _ _ E36067 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T36067. rewrite ?T14936 in T36067. ref_add_normalize_rhs T36067.
 cbn [DAL.type_of_fexpr] in V36067. unfold DAC.value in V36067.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V36067.
 rewrite ?T14936 ?V14936 in V36067. ref_add_normalize_rhs V36067.
 have E25536 := List.Forall_inv Rest60.
 have Rest61 := List.Forall_inv_tail Rest60.
 have [T25536 V25536] := dut_add64_node_legacy_value choices phase path te store _ _ E25536 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T25536. rewrite ?T36067 in T25536. ref_add_normalize_rhs T25536.
 cbn [DAL.type_of_fexpr] in V25536. unfold DAC.value in V25536.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V25536.
 rewrite ?T36067 ?V36067 in V25536. ref_add_normalize_rhs V25536.
 have E40482 := List.Forall_inv Rest61.
 have Rest62 := List.Forall_inv_tail Rest61.
 have [T40482 V40482] := dut_add64_node_legacy_value choices phase path te store _ _ E40482 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40482. rewrite ?T14936 in T40482. ref_add_normalize_rhs T40482.
 cbn [DAL.type_of_fexpr] in V40482. unfold DAC.value in V40482.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40482.
 rewrite ?T14936 ?V14936 in V40482. ref_add_normalize_rhs V40482.
 have E40477 := List.Forall_inv Rest62.
 have Rest63 := List.Forall_inv_tail Rest62.
 have [T40477 V40477] := dut_add64_node_legacy_value choices phase path te store _ _ E40477 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40477. rewrite ?T40482 in T40477. ref_add_normalize_rhs T40477.
 cbn [DAL.type_of_fexpr] in V40477. unfold DAC.value in V40477.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40477.
 rewrite ?T40482 ?V40482 in V40477. ref_add_normalize_rhs V40477.
 have E40481 := List.Forall_inv Rest63.
 have Rest64 := List.Forall_inv_tail Rest63.
 have [T40481 V40481] := dut_add64_node_legacy_value choices phase path te store _ _ E40481 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40481. rewrite ?T14936 in T40481. ref_add_normalize_rhs T40481.
 cbn [DAL.type_of_fexpr] in V40481. unfold DAC.value in V40481.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40481.
 rewrite ?T14936 ?V14936 in V40481. ref_add_normalize_rhs V40481.
 have E40479 := List.Forall_inv Rest64.
 have Rest65 := List.Forall_inv_tail Rest64.
 have [T40479 V40479] := dut_add64_node_legacy_value choices phase path te store _ _ E40479 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40479. rewrite ?T40481 in T40479. ref_add_normalize_rhs T40479.
 cbn [DAL.type_of_fexpr] in V40479. unfold DAC.value in V40479.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40479.
 rewrite ?T40481 ?V40481 in V40479. ref_add_normalize_rhs V40479.
 have E40480 := List.Forall_inv Rest65.
 have Rest66 := List.Forall_inv_tail Rest65.
 have [T40480 V40480] := dut_add64_node_legacy_value choices phase path te store _ _ E40480 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40480. rewrite ?T14936 in T40480. ref_add_normalize_rhs T40480.
 cbn [DAL.type_of_fexpr] in V40480. unfold DAC.value in V40480.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40480.
 rewrite ?T14936 ?V14936 in V40480. ref_add_normalize_rhs V40480.
 have E40478 := List.Forall_inv Rest66.
 have Rest67 := List.Forall_inv_tail Rest66.
 have [T40478 V40478] := dut_add64_node_legacy_value choices phase path te store _ _ E40478 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40478. rewrite ?T40480 in T40478. ref_add_normalize_rhs T40478.
 cbn [DAL.type_of_fexpr] in V40478. unfold DAC.value in V40478.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40478.
 rewrite ?T40480 ?V40480 in V40478. ref_add_normalize_rhs V40478.
 have E40476 := List.Forall_inv Rest67.
 have Rest68 := List.Forall_inv_tail Rest67.
 have [T40476 V40476] := dut_add64_node_legacy_value choices phase path te store _ _ E40476 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40476. rewrite ?T40479 ?T40478 in T40476. ref_add_normalize_rhs T40476.
 cbn [DAL.type_of_fexpr] in V40476. unfold DAC.value in V40476.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40476.
 rewrite ?T40479 ?V40479 ?T40478 ?V40478 in V40476. ref_add_normalize_rhs V40476.
 have E25679 := List.Forall_inv Rest68.
 have Rest69 := List.Forall_inv_tail Rest68.
 have [T25679 V25679] := dut_add64_node_legacy_value choices phase path te store _ _ E25679 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T25679. rewrite ?T40477 ?T40476 in T25679. ref_add_normalize_rhs T25679.
 cbn [DAL.type_of_fexpr] in V25679. unfold DAC.value in V25679.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V25679.
 rewrite ?T40477 ?V40477 ?T40476 ?V40476 in V25679. ref_add_normalize_rhs V25679.
 have E40475 := List.Forall_inv Rest69.
 have Rest70 := List.Forall_inv_tail Rest69.
 have [T40475 V40475] := dut_add64_node_legacy_value choices phase path te store _ _ E40475 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40475. rewrite ?T14936 in T40475. ref_add_normalize_rhs T40475.
 cbn [DAL.type_of_fexpr] in V40475. unfold DAC.value in V40475.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40475.
 rewrite ?T14936 ?V14936 in V40475. ref_add_normalize_rhs V40475.
 have E40470 := List.Forall_inv Rest70.
 have Rest71 := List.Forall_inv_tail Rest70.
 have [T40470 V40470] := dut_add64_node_legacy_value choices phase path te store _ _ E40470 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40470. rewrite ?T40475 in T40470. ref_add_normalize_rhs T40470.
 cbn [DAL.type_of_fexpr] in V40470. unfold DAC.value in V40470.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40470.
 rewrite ?T40475 ?V40475 in V40470. ref_add_normalize_rhs V40470.
 have E40474 := List.Forall_inv Rest71.
 have Rest72 := List.Forall_inv_tail Rest71.
 have [T40474 V40474] := dut_add64_node_legacy_value choices phase path te store _ _ E40474 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40474. rewrite ?T14936 in T40474. ref_add_normalize_rhs T40474.
 cbn [DAL.type_of_fexpr] in V40474. unfold DAC.value in V40474.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40474.
 rewrite ?T14936 ?V14936 in V40474. ref_add_normalize_rhs V40474.
 have E40472 := List.Forall_inv Rest72.
 have Rest73 := List.Forall_inv_tail Rest72.
 have [T40472 V40472] := dut_add64_node_legacy_value choices phase path te store _ _ E40472 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40472. rewrite ?T40474 in T40472. ref_add_normalize_rhs T40472.
 cbn [DAL.type_of_fexpr] in V40472. unfold DAC.value in V40472.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40472.
 rewrite ?T40474 ?V40474 in V40472. ref_add_normalize_rhs V40472.
 have E40473 := List.Forall_inv Rest73.
 have Rest74 := List.Forall_inv_tail Rest73.
 have [T40473 V40473] := dut_add64_node_legacy_value choices phase path te store _ _ E40473 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40473. rewrite ?T14936 in T40473. ref_add_normalize_rhs T40473.
 cbn [DAL.type_of_fexpr] in V40473. unfold DAC.value in V40473.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40473.
 rewrite ?T14936 ?V14936 in V40473. ref_add_normalize_rhs V40473.
 have E40471 := List.Forall_inv Rest74.
 have Rest75 := List.Forall_inv_tail Rest74.
 have [T40471 V40471] := dut_add64_node_legacy_value choices phase path te store _ _ E40471 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40471. rewrite ?T40473 in T40471. ref_add_normalize_rhs T40471.
 cbn [DAL.type_of_fexpr] in V40471. unfold DAC.value in V40471.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40471.
 rewrite ?T40473 ?V40473 in V40471. ref_add_normalize_rhs V40471.
 have E40469 := List.Forall_inv Rest75.
 have Rest76 := List.Forall_inv_tail Rest75.
 have [T40469 V40469] := dut_add64_node_legacy_value choices phase path te store _ _ E40469 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40469. rewrite ?T40472 ?T40471 in T40469. ref_add_normalize_rhs T40469.
 cbn [DAL.type_of_fexpr] in V40469. unfold DAC.value in V40469.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40469.
 rewrite ?T40472 ?V40472 ?T40471 ?V40471 in V40469. ref_add_normalize_rhs V40469.
 have E25755 := List.Forall_inv Rest76.
 have Rest77 := List.Forall_inv_tail Rest76.
 have [T25755 V25755] := dut_add64_node_legacy_value choices phase path te store _ _ E25755 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T25755. rewrite ?T40470 ?T40469 in T25755. ref_add_normalize_rhs T25755.
 cbn [DAL.type_of_fexpr] in V25755. unfold DAC.value in V25755.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V25755.
 rewrite ?T40470 ?V40470 ?T40469 ?V40469 in V25755. ref_add_normalize_rhs V25755.
 have E39979 := List.Forall_inv Rest77.
 have Rest78 := List.Forall_inv_tail Rest77.
 have [T39979 V39979] := dut_add64_node_legacy_value choices phase path te store _ _ E39979 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39979. rewrite ?T14936 in T39979. ref_add_normalize_rhs T39979.
 cbn [DAL.type_of_fexpr] in V39979. unfold DAC.value in V39979.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39979.
 rewrite ?T14936 ?V14936 in V39979. ref_add_normalize_rhs V39979.
 have E25830 := List.Forall_inv Rest78.
 have Rest79 := List.Forall_inv_tail Rest78.
 have [T25830 V25830] := dut_add64_node_legacy_value choices phase path te store _ _ E25830 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T25830. rewrite ?T39979 in T25830. ref_add_normalize_rhs T25830.
 cbn [DAL.type_of_fexpr] in V25830. unfold DAC.value in V25830.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V25830.
 rewrite ?T39979 ?V39979 in V25830. ref_add_normalize_rhs V25830.
 have E39964 := List.Forall_inv Rest79.
 have Rest80 := List.Forall_inv_tail Rest79.
 have [T39964 V39964] := dut_add64_node_legacy_value choices phase path te store _ _ E39964 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39964. rewrite ?T14936 in T39964. ref_add_normalize_rhs T39964.
 cbn [DAL.type_of_fexpr] in V39964. unfold DAC.value in V39964.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39964.
 rewrite ?T14936 ?V14936 in V39964. ref_add_normalize_rhs V39964.
 have E39959 := List.Forall_inv Rest80.
 have Rest81 := List.Forall_inv_tail Rest80.
 have [T39959 V39959] := dut_add64_node_legacy_value choices phase path te store _ _ E39959 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39959. rewrite ?T39964 in T39959. ref_add_normalize_rhs T39959.
 cbn [DAL.type_of_fexpr] in V39959. unfold DAC.value in V39959.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39959.
 rewrite ?T39964 ?V39964 in V39959. ref_add_normalize_rhs V39959.
 have E39963 := List.Forall_inv Rest81.
 have Rest82 := List.Forall_inv_tail Rest81.
 have [T39963 V39963] := dut_add64_node_legacy_value choices phase path te store _ _ E39963 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39963. rewrite ?T14936 in T39963. ref_add_normalize_rhs T39963.
 cbn [DAL.type_of_fexpr] in V39963. unfold DAC.value in V39963.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39963.
 rewrite ?T14936 ?V14936 in V39963. ref_add_normalize_rhs V39963.
 have E39962 := List.Forall_inv Rest82.
 have Rest83 := List.Forall_inv_tail Rest82.
 have [T39962 V39962] := dut_add64_node_legacy_value choices phase path te store _ _ E39962 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39962. rewrite ?T14936 in T39962. ref_add_normalize_rhs T39962.
 cbn [DAL.type_of_fexpr] in V39962. unfold DAC.value in V39962.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39962.
 rewrite ?T14936 ?V14936 in V39962. ref_add_normalize_rhs V39962.
 have E39961 := List.Forall_inv Rest83.
 have Rest84 := List.Forall_inv_tail Rest83.
 have [T39961 V39961] := dut_add64_node_legacy_value choices phase path te store _ _ E39961 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39961. rewrite ?T39963 ?T39962 in T39961. ref_add_normalize_rhs T39961.
 cbn [DAL.type_of_fexpr] in V39961. unfold DAC.value in V39961.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39961.
 rewrite ?T39963 ?V39963 ?T39962 ?V39962 in V39961. ref_add_normalize_rhs V39961.
 have E39960 := List.Forall_inv Rest84.
 have Rest85 := List.Forall_inv_tail Rest84.
 have [T39960 V39960] := dut_add64_node_legacy_value choices phase path te store _ _ E39960 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39960. rewrite ?T39961 in T39960. ref_add_normalize_rhs T39960.
 cbn [DAL.type_of_fexpr] in V39960. unfold DAC.value in V39960.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39960.
 rewrite ?T39961 ?V39961 in V39960. ref_add_normalize_rhs V39960.
 have E39958 := List.Forall_inv Rest85.
 have Rest86 := List.Forall_inv_tail Rest85.
 have [T39958 V39958] := dut_add64_node_legacy_value choices phase path te store _ _ E39958 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39958. rewrite ?T39960 in T39958. ref_add_normalize_rhs T39958.
 cbn [DAL.type_of_fexpr] in V39958. unfold DAC.value in V39958.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39958.
 rewrite ?T39960 ?V39960 in V39958. ref_add_normalize_rhs V39958.
 have E25944 := List.Forall_inv Rest86.
 have Rest87 := List.Forall_inv_tail Rest86.
 have [T25944 V25944] := dut_add64_node_legacy_value choices phase path te store _ _ E25944 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T25944. rewrite ?T39959 ?T39958 in T25944. ref_add_normalize_rhs T25944.
 cbn [DAL.type_of_fexpr] in V25944. unfold DAC.value in V25944.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V25944.
 rewrite ?T39959 ?V39959 ?T39958 ?V39958 in V25944. ref_add_normalize_rhs V25944.
 have E39947 := List.Forall_inv Rest87.
 have Rest88 := List.Forall_inv_tail Rest87.
 have [T39947 V39947] := dut_add64_node_legacy_value choices phase path te store _ _ E39947 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39947. rewrite ?T14936 in T39947. ref_add_normalize_rhs T39947.
 cbn [DAL.type_of_fexpr] in V39947. unfold DAC.value in V39947.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39947.
 rewrite ?T14936 ?V14936 in V39947. ref_add_normalize_rhs V39947.
 have E39942 := List.Forall_inv Rest88.
 have Rest89 := List.Forall_inv_tail Rest88.
 have [T39942 V39942] := dut_add64_node_legacy_value choices phase path te store _ _ E39942 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39942. rewrite ?T39947 in T39942. ref_add_normalize_rhs T39942.
 cbn [DAL.type_of_fexpr] in V39942. unfold DAC.value in V39942.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39942.
 rewrite ?T39947 ?V39947 in V39942. ref_add_normalize_rhs V39942.
 have E39946 := List.Forall_inv Rest89.
 have Rest90 := List.Forall_inv_tail Rest89.
 have [T39946 V39946] := dut_add64_node_legacy_value choices phase path te store _ _ E39946 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39946. rewrite ?T14936 in T39946. ref_add_normalize_rhs T39946.
 cbn [DAL.type_of_fexpr] in V39946. unfold DAC.value in V39946.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39946.
 rewrite ?T14936 ?V14936 in V39946. ref_add_normalize_rhs V39946.
 have E39945 := List.Forall_inv Rest90.
 have Rest91 := List.Forall_inv_tail Rest90.
 have [T39945 V39945] := dut_add64_node_legacy_value choices phase path te store _ _ E39945 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39945. rewrite ?T14936 in T39945. ref_add_normalize_rhs T39945.
 cbn [DAL.type_of_fexpr] in V39945. unfold DAC.value in V39945.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39945.
 rewrite ?T14936 ?V14936 in V39945. ref_add_normalize_rhs V39945.
 have E39944 := List.Forall_inv Rest91.
 have Rest92 := List.Forall_inv_tail Rest91.
 have [T39944 V39944] := dut_add64_node_legacy_value choices phase path te store _ _ E39944 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39944. rewrite ?T39946 ?T39945 in T39944. ref_add_normalize_rhs T39944.
 cbn [DAL.type_of_fexpr] in V39944. unfold DAC.value in V39944.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39944.
 rewrite ?T39946 ?V39946 ?T39945 ?V39945 in V39944. ref_add_normalize_rhs V39944.
 have E39943 := List.Forall_inv Rest92.
 have Rest93 := List.Forall_inv_tail Rest92.
 have [T39943 V39943] := dut_add64_node_legacy_value choices phase path te store _ _ E39943 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39943. rewrite ?T39944 in T39943. ref_add_normalize_rhs T39943.
 cbn [DAL.type_of_fexpr] in V39943. unfold DAC.value in V39943.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39943.
 rewrite ?T39944 ?V39944 in V39943. ref_add_normalize_rhs V39943.
 have E39941 := List.Forall_inv Rest93.
 have Rest94 := List.Forall_inv_tail Rest93.
 have [T39941 V39941] := dut_add64_node_legacy_value choices phase path te store _ _ E39941 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39941. rewrite ?T39943 in T39941. ref_add_normalize_rhs T39941.
 cbn [DAL.type_of_fexpr] in V39941. unfold DAC.value in V39941.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39941.
 rewrite ?T39943 ?V39943 in V39941. ref_add_normalize_rhs V39941.
 have E26061 := List.Forall_inv Rest94.
 have Rest95 := List.Forall_inv_tail Rest94.
 have [T26061 V26061] := dut_add64_node_legacy_value choices phase path te store _ _ E26061 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T26061. rewrite ?T39942 ?T39941 in T26061. ref_add_normalize_rhs T26061.
 cbn [DAL.type_of_fexpr] in V26061. unfold DAC.value in V26061.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V26061.
 rewrite ?T39942 ?V39942 ?T39941 ?V39941 in V26061. ref_add_normalize_rhs V26061.
 have E40468 := List.Forall_inv Rest95.
 have Rest96 := List.Forall_inv_tail Rest95.
 have [T40468 V40468] := dut_add64_node_legacy_value choices phase path te store _ _ E40468 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40468. rewrite ?T14936 in T40468. ref_add_normalize_rhs T40468.
 cbn [DAL.type_of_fexpr] in V40468. unfold DAC.value in V40468.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40468.
 rewrite ?T14936 ?V14936 in V40468. ref_add_normalize_rhs V40468.
 have E40460 := List.Forall_inv Rest96.
 have Rest97 := List.Forall_inv_tail Rest96.
 have [T40460 V40460] := dut_add64_node_legacy_value choices phase path te store _ _ E40460 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40460. rewrite ?T40468 in T40460. ref_add_normalize_rhs T40460.
 cbn [DAL.type_of_fexpr] in V40460. unfold DAC.value in V40460.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40460.
 rewrite ?T40468 ?V40468 in V40460. ref_add_normalize_rhs V40460.
 have E40467 := List.Forall_inv Rest97.
 have Rest98 := List.Forall_inv_tail Rest97.
 have [T40467 V40467] := dut_add64_node_legacy_value choices phase path te store _ _ E40467 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40467. rewrite ?T14936 in T40467. ref_add_normalize_rhs T40467.
 cbn [DAL.type_of_fexpr] in V40467. unfold DAC.value in V40467.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40467.
 rewrite ?T14936 ?V14936 in V40467. ref_add_normalize_rhs V40467.
 have E40462 := List.Forall_inv Rest98.
 have Rest99 := List.Forall_inv_tail Rest98.
 have [T40462 V40462] := dut_add64_node_legacy_value choices phase path te store _ _ E40462 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40462. rewrite ?T40467 in T40462. ref_add_normalize_rhs T40462.
 cbn [DAL.type_of_fexpr] in V40462. unfold DAC.value in V40462.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40462.
 rewrite ?T40467 ?V40467 in V40462. ref_add_normalize_rhs V40462.
 have E40466 := List.Forall_inv Rest99.
 have Rest100 := List.Forall_inv_tail Rest99.
 have [T40466 V40466] := dut_add64_node_legacy_value choices phase path te store _ _ E40466 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40466. rewrite ?T14936 in T40466. ref_add_normalize_rhs T40466.
 cbn [DAL.type_of_fexpr] in V40466. unfold DAC.value in V40466.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40466.
 rewrite ?T14936 ?V14936 in V40466. ref_add_normalize_rhs V40466.
 have E40465 := List.Forall_inv Rest100.
 have Rest101 := List.Forall_inv_tail Rest100.
 have [T40465 V40465] := dut_add64_node_legacy_value choices phase path te store _ _ E40465 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40465. rewrite ?T14936 in T40465. ref_add_normalize_rhs T40465.
 cbn [DAL.type_of_fexpr] in V40465. unfold DAC.value in V40465.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40465.
 rewrite ?T14936 ?V14936 in V40465. ref_add_normalize_rhs V40465.
 have E40464 := List.Forall_inv Rest101.
 have Rest102 := List.Forall_inv_tail Rest101.
 have [T40464 V40464] := dut_add64_node_legacy_value choices phase path te store _ _ E40464 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40464. rewrite ?T40466 ?T40465 in T40464. ref_add_normalize_rhs T40464.
 cbn [DAL.type_of_fexpr] in V40464. unfold DAC.value in V40464.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40464.
 rewrite ?T40466 ?V40466 ?T40465 ?V40465 in V40464. ref_add_normalize_rhs V40464.
 have E40463 := List.Forall_inv Rest102.
 have Rest103 := List.Forall_inv_tail Rest102.
 have [T40463 V40463] := dut_add64_node_legacy_value choices phase path te store _ _ E40463 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40463. rewrite ?T40464 in T40463. ref_add_normalize_rhs T40463.
 cbn [DAL.type_of_fexpr] in V40463. unfold DAC.value in V40463.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40463.
 rewrite ?T40464 ?V40464 in V40463. ref_add_normalize_rhs V40463.
 have E40461 := List.Forall_inv Rest103.
 have Rest104 := List.Forall_inv_tail Rest103.
 have [T40461 V40461] := dut_add64_node_legacy_value choices phase path te store _ _ E40461 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40461. rewrite ?T40463 in T40461. ref_add_normalize_rhs T40461.
 cbn [DAL.type_of_fexpr] in V40461. unfold DAC.value in V40461.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40461.
 rewrite ?T40463 ?V40463 in V40461. ref_add_normalize_rhs V40461.
 have E40459 := List.Forall_inv Rest104.
 have Rest105 := List.Forall_inv_tail Rest104.
 have [T40459 V40459] := dut_add64_node_legacy_value choices phase path te store _ _ E40459 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40459. rewrite ?T40462 ?T40461 in T40459. ref_add_normalize_rhs T40459.
 cbn [DAL.type_of_fexpr] in V40459. unfold DAC.value in V40459.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40459.
 rewrite ?T40462 ?V40462 ?T40461 ?V40461 in V40459. ref_add_normalize_rhs V40459.
 have E26176 := List.Forall_inv Rest105.
 have Rest106 := List.Forall_inv_tail Rest105.
 have [T26176 V26176] := dut_add64_node_legacy_value choices phase path te store _ _ E26176 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T26176. rewrite ?T40460 ?T40459 in T26176. ref_add_normalize_rhs T26176.
 cbn [DAL.type_of_fexpr] in V26176. unfold DAC.value in V26176.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V26176.
 rewrite ?T40460 ?V40460 ?T40459 ?V40459 in V26176. ref_add_normalize_rhs V26176.
 have E36066 := List.Forall_inv Rest106.
 have Rest107 := List.Forall_inv_tail Rest106.
 have [T36066 V36066] := dut_add64_node_legacy_value choices phase path te store _ _ E36066 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T36066. rewrite ?T14936 in T36066. ref_add_normalize_rhs T36066.
 cbn [DAL.type_of_fexpr] in V36066. unfold DAC.value in V36066.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V36066.
 rewrite ?T14936 ?V14936 in V36066. ref_add_normalize_rhs V36066.
 have E36064 := List.Forall_inv Rest107.
 have Rest108 := List.Forall_inv_tail Rest107.
 have [T36064 V36064] := dut_add64_node_legacy_value choices phase path te store _ _ E36064 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T36064. rewrite ?T36066 in T36064. ref_add_normalize_rhs T36064.
 cbn [DAL.type_of_fexpr] in V36064. unfold DAC.value in V36064.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V36064.
 rewrite ?T36066 ?V36066 in V36064. ref_add_normalize_rhs V36064.
 have E36065 := List.Forall_inv Rest108.
 have Rest109 := List.Forall_inv_tail Rest108.
 have [T36065 V36065] := dut_add64_node_legacy_value choices phase path te store _ _ E36065 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T36065. rewrite ?T14936 in T36065. ref_add_normalize_rhs T36065.
 cbn [DAL.type_of_fexpr] in V36065. unfold DAC.value in V36065.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V36065.
 rewrite ?T14936 ?V14936 in V36065. ref_add_normalize_rhs V36065.
 have E36063 := List.Forall_inv Rest109.
 have Rest110 := List.Forall_inv_tail Rest109.
 have [T36063 V36063] := dut_add64_node_legacy_value choices phase path te store _ _ E36063 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T36063. rewrite ?T36065 in T36063. ref_add_normalize_rhs T36063.
 cbn [DAL.type_of_fexpr] in V36063. unfold DAC.value in V36063.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V36063.
 rewrite ?T36065 ?V36065 in V36063. ref_add_normalize_rhs V36063.
 have E26257 := List.Forall_inv Rest110.
 have Rest111 := List.Forall_inv_tail Rest110.
 have [T26257 V26257] := dut_add64_node_legacy_value choices phase path te store _ _ E26257 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T26257. rewrite ?T36064 ?T36063 in T26257. ref_add_normalize_rhs T26257.
 cbn [DAL.type_of_fexpr] in V26257. unfold DAC.value in V26257.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V26257.
 rewrite ?T36064 ?V36064 ?T36063 ?V36063 in V26257. ref_add_normalize_rhs V26257.
 have E40452 := List.Forall_inv Rest111.
 have Rest112 := List.Forall_inv_tail Rest111.
 have [T40452 V40452] := dut_add64_node_legacy_value choices phase path te store _ _ E40452 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40452. rewrite ?T14936 in T40452. ref_add_normalize_rhs T40452.
 cbn [DAL.type_of_fexpr] in V40452. unfold DAC.value in V40452.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40452.
 rewrite ?T14936 ?V14936 in V40452. ref_add_normalize_rhs V40452.
 have E40445 := List.Forall_inv Rest112.
 have Rest113 := List.Forall_inv_tail Rest112.
 have [T40445 V40445] := dut_add64_node_legacy_value choices phase path te store _ _ E40445 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40445. rewrite ?T40452 in T40445. ref_add_normalize_rhs T40445.
 cbn [DAL.type_of_fexpr] in V40445. unfold DAC.value in V40445.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40445.
 rewrite ?T40452 ?V40452 in V40445. ref_add_normalize_rhs V40445.
 have E40451 := List.Forall_inv Rest113.
 have Rest114 := List.Forall_inv_tail Rest113.
 have [T40451 V40451] := dut_add64_node_legacy_value choices phase path te store _ _ E40451 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40451. rewrite ?T14936 in T40451. ref_add_normalize_rhs T40451.
 cbn [DAL.type_of_fexpr] in V40451. unfold DAC.value in V40451.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40451.
 rewrite ?T14936 ?V14936 in V40451. ref_add_normalize_rhs V40451.
 have E40447 := List.Forall_inv Rest114.
 have Rest115 := List.Forall_inv_tail Rest114.
 have [T40447 V40447] := dut_add64_node_legacy_value choices phase path te store _ _ E40447 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40447. rewrite ?T40451 in T40447. ref_add_normalize_rhs T40447.
 cbn [DAL.type_of_fexpr] in V40447. unfold DAC.value in V40447.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40447.
 rewrite ?T40451 ?V40451 in V40447. ref_add_normalize_rhs V40447.
 have E40450 := List.Forall_inv Rest115.
 have Rest116 := List.Forall_inv_tail Rest115.
 have [T40450 V40450] := dut_add64_node_legacy_value choices phase path te store _ _ E40450 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40450. rewrite ?T14936 in T40450. ref_add_normalize_rhs T40450.
 cbn [DAL.type_of_fexpr] in V40450. unfold DAC.value in V40450.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40450.
 rewrite ?T14936 ?V14936 in V40450. ref_add_normalize_rhs V40450.
 have E40449 := List.Forall_inv Rest116.
 have Rest117 := List.Forall_inv_tail Rest116.
 have [T40449 V40449] := dut_add64_node_legacy_value choices phase path te store _ _ E40449 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40449. rewrite ?T14936 in T40449. ref_add_normalize_rhs T40449.
 cbn [DAL.type_of_fexpr] in V40449. unfold DAC.value in V40449.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40449.
 rewrite ?T14936 ?V14936 in V40449. ref_add_normalize_rhs V40449.
 have E40448 := List.Forall_inv Rest117.
 have Rest118 := List.Forall_inv_tail Rest117.
 have [T40448 V40448] := dut_add64_node_legacy_value choices phase path te store _ _ E40448 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40448. rewrite ?T40450 ?T40449 in T40448. ref_add_normalize_rhs T40448.
 cbn [DAL.type_of_fexpr] in V40448. unfold DAC.value in V40448.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40448.
 rewrite ?T40450 ?V40450 ?T40449 ?V40449 in V40448. ref_add_normalize_rhs V40448.
 have E40446 := List.Forall_inv Rest118.
 have Rest119 := List.Forall_inv_tail Rest118.
 have [T40446 V40446] := dut_add64_node_legacy_value choices phase path te store _ _ E40446 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40446. rewrite ?T40448 in T40446. ref_add_normalize_rhs T40446.
 cbn [DAL.type_of_fexpr] in V40446. unfold DAC.value in V40446.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40446.
 rewrite ?T40448 ?V40448 in V40446. ref_add_normalize_rhs V40446.
 have E40444 := List.Forall_inv Rest119.
 have Rest120 := List.Forall_inv_tail Rest119.
 have [T40444 V40444] := dut_add64_node_legacy_value choices phase path te store _ _ E40444 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40444. rewrite ?T40447 ?T40446 in T40444. ref_add_normalize_rhs T40444.
 cbn [DAL.type_of_fexpr] in V40444. unfold DAC.value in V40444.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40444.
 rewrite ?T40447 ?V40447 ?T40446 ?V40446 in V40444. ref_add_normalize_rhs V40444.
 have E26383 := List.Forall_inv Rest120.
 have Rest121 := List.Forall_inv_tail Rest120.
 have [T26383 V26383] := dut_add64_node_legacy_value choices phase path te store _ _ E26383 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T26383. rewrite ?T40445 ?T40444 in T26383. ref_add_normalize_rhs T26383.
 cbn [DAL.type_of_fexpr] in V26383. unfold DAC.value in V26383.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V26383.
 rewrite ?T40445 ?V40445 ?T40444 ?V40444 in V26383. ref_add_normalize_rhs V26383.
 have E40443 := List.Forall_inv Rest121.
 have Rest122 := List.Forall_inv_tail Rest121.
 have [T40443 V40443] := dut_add64_node_legacy_value choices phase path te store _ _ E40443 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40443. rewrite ?T14936 in T40443. ref_add_normalize_rhs T40443.
 cbn [DAL.type_of_fexpr] in V40443. unfold DAC.value in V40443.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40443.
 rewrite ?T14936 ?V14936 in V40443. ref_add_normalize_rhs V40443.
 have E40433 := List.Forall_inv Rest122.
 have Rest123 := List.Forall_inv_tail Rest122.
 have [T40433 V40433] := dut_add64_node_legacy_value choices phase path te store _ _ E40433 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40433. rewrite ?T40443 in T40433. ref_add_normalize_rhs T40433.
 cbn [DAL.type_of_fexpr] in V40433. unfold DAC.value in V40433.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40433.
 rewrite ?T40443 ?V40443 in V40433. ref_add_normalize_rhs V40433.
 have E40442 := List.Forall_inv Rest123.
 have Rest124 := List.Forall_inv_tail Rest123.
 have [T40442 V40442] := dut_add64_node_legacy_value choices phase path te store _ _ E40442 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40442. rewrite ?T14936 in T40442. ref_add_normalize_rhs T40442.
 cbn [DAL.type_of_fexpr] in V40442. unfold DAC.value in V40442.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40442.
 rewrite ?T14936 ?V14936 in V40442. ref_add_normalize_rhs V40442.
 have E40440 := List.Forall_inv Rest124.
 have Rest125 := List.Forall_inv_tail Rest124.
 have [T40440 V40440] := dut_add64_node_legacy_value choices phase path te store _ _ E40440 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40440. rewrite ?T40442 in T40440. ref_add_normalize_rhs T40440.
 cbn [DAL.type_of_fexpr] in V40440. unfold DAC.value in V40440.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40440.
 rewrite ?T40442 ?V40442 in V40440. ref_add_normalize_rhs V40440.
 have E40441 := List.Forall_inv Rest125.
 have Rest126 := List.Forall_inv_tail Rest125.
 have [T40441 V40441] := dut_add64_node_legacy_value choices phase path te store _ _ E40441 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40441. rewrite ?T14936 in T40441. ref_add_normalize_rhs T40441.
 cbn [DAL.type_of_fexpr] in V40441. unfold DAC.value in V40441.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40441.
 rewrite ?T14936 ?V14936 in V40441. ref_add_normalize_rhs V40441.
 have E40439 := List.Forall_inv Rest126.
 have Rest127 := List.Forall_inv_tail Rest126.
 have [T40439 V40439] := dut_add64_node_legacy_value choices phase path te store _ _ E40439 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40439. rewrite ?T40441 in T40439. ref_add_normalize_rhs T40439.
 cbn [DAL.type_of_fexpr] in V40439. unfold DAC.value in V40439.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40439.
 rewrite ?T40441 ?V40441 in V40439. ref_add_normalize_rhs V40439.
 have E40435 := List.Forall_inv Rest127.
 have Rest128 := List.Forall_inv_tail Rest127.
 have [T40435 V40435] := dut_add64_node_legacy_value choices phase path te store _ _ E40435 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40435. rewrite ?T40440 ?T40439 in T40435. ref_add_normalize_rhs T40435.
 cbn [DAL.type_of_fexpr] in V40435. unfold DAC.value in V40435.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40435.
 rewrite ?T40440 ?V40440 ?T40439 ?V40439 in V40435. ref_add_normalize_rhs V40435.
 have E40438 := List.Forall_inv Rest128.
 have Rest129 := List.Forall_inv_tail Rest128.
 have [T40438 V40438] := dut_add64_node_legacy_value choices phase path te store _ _ E40438 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40438. rewrite ?T14936 in T40438. ref_add_normalize_rhs T40438.
 cbn [DAL.type_of_fexpr] in V40438. unfold DAC.value in V40438.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40438.
 rewrite ?T14936 ?V14936 in V40438. ref_add_normalize_rhs V40438.
 have E40437 := List.Forall_inv Rest129.
 have Rest130 := List.Forall_inv_tail Rest129.
 have [T40437 V40437] := dut_add64_node_legacy_value choices phase path te store _ _ E40437 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40437. rewrite ?T14936 in T40437. ref_add_normalize_rhs T40437.
 cbn [DAL.type_of_fexpr] in V40437. unfold DAC.value in V40437.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40437.
 rewrite ?T14936 ?V14936 in V40437. ref_add_normalize_rhs V40437.
 have E40436 := List.Forall_inv Rest130.
 have Rest131 := List.Forall_inv_tail Rest130.
 have [T40436 V40436] := dut_add64_node_legacy_value choices phase path te store _ _ E40436 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40436. rewrite ?T40438 ?T40437 in T40436. ref_add_normalize_rhs T40436.
 cbn [DAL.type_of_fexpr] in V40436. unfold DAC.value in V40436.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40436.
 rewrite ?T40438 ?V40438 ?T40437 ?V40437 in V40436. ref_add_normalize_rhs V40436.
 have E40434 := List.Forall_inv Rest131.
 have Rest132 := List.Forall_inv_tail Rest131.
 have [T40434 V40434] := dut_add64_node_legacy_value choices phase path te store _ _ E40434 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40434. rewrite ?T40436 in T40434. ref_add_normalize_rhs T40434.
 cbn [DAL.type_of_fexpr] in V40434. unfold DAC.value in V40434.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40434.
 rewrite ?T40436 ?V40436 in V40434. ref_add_normalize_rhs V40434.
 have E40432 := List.Forall_inv Rest132.
 have Rest133 := List.Forall_inv_tail Rest132.
 have [T40432 V40432] := dut_add64_node_legacy_value choices phase path te store _ _ E40432 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40432. rewrite ?T40435 ?T40434 in T40432. ref_add_normalize_rhs T40432.
 cbn [DAL.type_of_fexpr] in V40432. unfold DAC.value in V40432.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40432.
 rewrite ?T40435 ?V40435 ?T40434 ?V40434 in V40432. ref_add_normalize_rhs V40432.
 have E26510 := List.Forall_inv Rest133.
 have Rest134 := List.Forall_inv_tail Rest133.
 have [T26510 V26510] := dut_add64_node_legacy_value choices phase path te store _ _ E26510 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T26510. rewrite ?T40433 ?T40432 in T26510. ref_add_normalize_rhs T26510.
 cbn [DAL.type_of_fexpr] in V26510. unfold DAC.value in V26510.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V26510.
 rewrite ?T40433 ?V40433 ?T40432 ?V40432 in V26510. ref_add_normalize_rhs V26510.
 have E40431 := List.Forall_inv Rest134.
 have Rest135 := List.Forall_inv_tail Rest134.
 have [T40431 V40431] := dut_add64_node_legacy_value choices phase path te store _ _ E40431 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40431. rewrite ?T14936 in T40431. ref_add_normalize_rhs T40431.
 cbn [DAL.type_of_fexpr] in V40431. unfold DAC.value in V40431.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40431.
 rewrite ?T14936 ?V14936 in V40431. ref_add_normalize_rhs V40431.
 have E40429 := List.Forall_inv Rest135.
 have Rest136 := List.Forall_inv_tail Rest135.
 have [T40429 V40429] := dut_add64_node_legacy_value choices phase path te store _ _ E40429 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40429. rewrite ?T40431 in T40429. ref_add_normalize_rhs T40429.
 cbn [DAL.type_of_fexpr] in V40429. unfold DAC.value in V40429.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40429.
 rewrite ?T40431 ?V40431 in V40429. ref_add_normalize_rhs V40429.
 have E40430 := List.Forall_inv Rest136.
 have Rest137 := List.Forall_inv_tail Rest136.
 have [T40430 V40430] := dut_add64_node_legacy_value choices phase path te store _ _ E40430 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40430. rewrite ?T14936 in T40430. ref_add_normalize_rhs T40430.
 cbn [DAL.type_of_fexpr] in V40430. unfold DAC.value in V40430.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40430.
 rewrite ?T14936 ?V14936 in V40430. ref_add_normalize_rhs V40430.
 have E40428 := List.Forall_inv Rest137.
 have Rest138 := List.Forall_inv_tail Rest137.
 have [T40428 V40428] := dut_add64_node_legacy_value choices phase path te store _ _ E40428 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40428. rewrite ?T40430 in T40428. ref_add_normalize_rhs T40428.
 cbn [DAL.type_of_fexpr] in V40428. unfold DAC.value in V40428.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40428.
 rewrite ?T40430 ?V40430 in V40428. ref_add_normalize_rhs V40428.
 have E26604 := List.Forall_inv Rest138.
 have Rest139 := List.Forall_inv_tail Rest138.
 have [T26604 V26604] := dut_add64_node_legacy_value choices phase path te store _ _ E26604 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T26604. rewrite ?T40429 ?T40428 in T26604. ref_add_normalize_rhs T26604.
 cbn [DAL.type_of_fexpr] in V26604. unfold DAC.value in V26604.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V26604.
 rewrite ?T40429 ?V40429 ?T40428 ?V40428 in V26604. ref_add_normalize_rhs V26604.
 have E40427 := List.Forall_inv Rest139.
 have Rest140 := List.Forall_inv_tail Rest139.
 have [T40427 V40427] := dut_add64_node_legacy_value choices phase path te store _ _ E40427 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40427. rewrite ?T14936 in T40427. ref_add_normalize_rhs T40427.
 cbn [DAL.type_of_fexpr] in V40427. unfold DAC.value in V40427.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40427.
 rewrite ?T14936 ?V14936 in V40427. ref_add_normalize_rhs V40427.
 have E40425 := List.Forall_inv Rest140.
 have Rest141 := List.Forall_inv_tail Rest140.
 have [T40425 V40425] := dut_add64_node_legacy_value choices phase path te store _ _ E40425 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40425. rewrite ?T40427 in T40425. ref_add_normalize_rhs T40425.
 cbn [DAL.type_of_fexpr] in V40425. unfold DAC.value in V40425.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40425.
 rewrite ?T40427 ?V40427 in V40425. ref_add_normalize_rhs V40425.
 have E40426 := List.Forall_inv Rest141.
 have Rest142 := List.Forall_inv_tail Rest141.
 have [T40426 V40426] := dut_add64_node_legacy_value choices phase path te store _ _ E40426 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40426. rewrite ?T14936 in T40426. ref_add_normalize_rhs T40426.
 cbn [DAL.type_of_fexpr] in V40426. unfold DAC.value in V40426.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40426.
 rewrite ?T14936 ?V14936 in V40426. ref_add_normalize_rhs V40426.
 have E40424 := List.Forall_inv Rest142.
 have Rest143 := List.Forall_inv_tail Rest142.
 have [T40424 V40424] := dut_add64_node_legacy_value choices phase path te store _ _ E40424 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40424. rewrite ?T40426 in T40424. ref_add_normalize_rhs T40424.
 cbn [DAL.type_of_fexpr] in V40424. unfold DAC.value in V40424.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40424.
 rewrite ?T40426 ?V40426 in V40424. ref_add_normalize_rhs V40424.
 have E26790 := List.Forall_inv Rest143.
 have Rest144 := List.Forall_inv_tail Rest143.
 have [T26790 V26790] := dut_add64_node_legacy_value choices phase path te store _ _ E26790 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T26790. rewrite ?T40425 ?T40424 in T26790. ref_add_normalize_rhs T26790.
 cbn [DAL.type_of_fexpr] in V26790. unfold DAC.value in V26790.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V26790.
 rewrite ?T40425 ?V40425 ?T40424 ?V40424 in V26790. ref_add_normalize_rhs V26790.
 have E39866 := List.Forall_inv Rest144.
 have Rest145 := List.Forall_inv_tail Rest144.
 have [T39866 V39866] := dut_add64_node_legacy_value choices phase path te store _ _ E39866 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39866. rewrite ?T14936 in T39866. ref_add_normalize_rhs T39866.
 cbn [DAL.type_of_fexpr] in V39866. unfold DAC.value in V39866.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39866.
 rewrite ?T14936 ?V14936 in V39866. ref_add_normalize_rhs V39866.
 have E39865 := List.Forall_inv Rest145.
 have Rest146 := List.Forall_inv_tail Rest145.
 have [T39865 V39865] := dut_add64_node_legacy_value choices phase path te store _ _ E39865 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39865. rewrite ?T39866 in T39865. ref_add_normalize_rhs T39865.
 cbn [DAL.type_of_fexpr] in V39865. unfold DAC.value in V39865.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39865.
 rewrite ?T39866 ?V39866 in V39865. ref_add_normalize_rhs V39865.
 have E26816 := List.Forall_inv Rest146.
 have Rest147 := List.Forall_inv_tail Rest146.
 have [T26816 V26816] := dut_add64_node_legacy_value choices phase path te store _ _ E26816 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T26816. rewrite ?T39865 in T26816. ref_add_normalize_rhs T26816.
 cbn [DAL.type_of_fexpr] in V26816. unfold DAC.value in V26816.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V26816.
 rewrite ?T39865 ?V39865 in V26816. ref_add_normalize_rhs V26816.
 have E40871 := List.Forall_inv Rest147.
 have Rest148 := List.Forall_inv_tail Rest147.
 have [T40871 V40871] := dut_add64_node_legacy_value choices phase path te store _ _ E40871 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40871. rewrite ?T14936 in T40871. ref_add_normalize_rhs T40871.
 cbn [DAL.type_of_fexpr] in V40871. unfold DAC.value in V40871.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40871.
 rewrite ?T14936 ?V14936 in V40871. ref_add_normalize_rhs V40871.
 have E27167 := List.Forall_inv Rest148.
 have Rest149 := List.Forall_inv_tail Rest148.
 have [T27167 V27167] := dut_add64_node_legacy_value choices phase path te store _ _ E27167 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T27167. rewrite ?T40871 in T27167. ref_add_normalize_rhs T27167.
 cbn [DAL.type_of_fexpr] in V27167. unfold DAC.value in V27167.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V27167.
 rewrite ?T40871 ?V40871 in V27167. ref_add_normalize_rhs V27167.
 have E40693 := List.Forall_inv Rest149.
 have Rest150 := List.Forall_inv_tail Rest149.
 have [T40693 V40693] := dut_add64_node_legacy_value choices phase path te store _ _ E40693 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40693. rewrite ?T14936 in T40693. ref_add_normalize_rhs T40693.
 cbn [DAL.type_of_fexpr] in V40693. unfold DAC.value in V40693.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40693.
 rewrite ?T14936 ?V14936 in V40693. ref_add_normalize_rhs V40693.
 have E40691 := List.Forall_inv Rest150.
 have Rest151 := List.Forall_inv_tail Rest150.
 have [T40691 V40691] := dut_add64_node_legacy_value choices phase path te store _ _ E40691 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40691. rewrite ?T40693 in T40691. ref_add_normalize_rhs T40691.
 cbn [DAL.type_of_fexpr] in V40691. unfold DAC.value in V40691.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40691.
 rewrite ?T40693 ?V40693 in V40691. ref_add_normalize_rhs V40691.
 have E40692 := List.Forall_inv Rest151.
 have Rest152 := List.Forall_inv_tail Rest151.
 have [T40692 V40692] := dut_add64_node_legacy_value choices phase path te store _ _ E40692 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40692. rewrite ?T14936 in T40692. ref_add_normalize_rhs T40692.
 cbn [DAL.type_of_fexpr] in V40692. unfold DAC.value in V40692.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40692.
 rewrite ?T14936 ?V14936 in V40692. ref_add_normalize_rhs V40692.
 have E40690 := List.Forall_inv Rest152.
 have Rest153 := List.Forall_inv_tail Rest152.
 have [T40690 V40690] := dut_add64_node_legacy_value choices phase path te store _ _ E40690 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40690. rewrite ?T40692 in T40690. ref_add_normalize_rhs T40690.
 cbn [DAL.type_of_fexpr] in V40690. unfold DAC.value in V40690.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40690.
 rewrite ?T40692 ?V40692 in V40690. ref_add_normalize_rhs V40690.
 have E27790 := List.Forall_inv Rest153.
 have Rest154 := List.Forall_inv_tail Rest153.
 have [T27790 V27790] := dut_add64_node_legacy_value choices phase path te store _ _ E27790 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T27790. rewrite ?T40691 ?T40690 in T27790. ref_add_normalize_rhs T27790.
 cbn [DAL.type_of_fexpr] in V27790. unfold DAC.value in V27790.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V27790.
 rewrite ?T40691 ?V40691 ?T40690 ?V40690 in V27790. ref_add_normalize_rhs V27790.
 have E40512 := List.Forall_inv Rest154.
 have Rest155 := List.Forall_inv_tail Rest154.
 have [T40512 V40512] := dut_add64_node_legacy_value choices phase path te store _ _ E40512 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40512. rewrite ?T14936 in T40512. ref_add_normalize_rhs T40512.
 cbn [DAL.type_of_fexpr] in V40512. unfold DAC.value in V40512.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40512.
 rewrite ?T14936 ?V14936 in V40512. ref_add_normalize_rhs V40512.
 have E28347 := List.Forall_inv Rest155.
 have Rest156 := List.Forall_inv_tail Rest155.
 have [T28347 V28347] := dut_add64_node_legacy_value choices phase path te store _ _ E28347 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T28347. rewrite ?T40512 in T28347. ref_add_normalize_rhs T28347.
 cbn [DAL.type_of_fexpr] in V28347. unfold DAC.value in V28347.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V28347.
 rewrite ?T40512 ?V40512 in V28347. ref_add_normalize_rhs V28347.
 have E40418 := List.Forall_inv Rest156.
 have Rest157 := List.Forall_inv_tail Rest156.
 have [T40418 V40418] := dut_add64_node_legacy_value choices phase path te store _ _ E40418 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40418. rewrite ?T14936 in T40418. ref_add_normalize_rhs T40418.
 cbn [DAL.type_of_fexpr] in V40418. unfold DAC.value in V40418.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40418.
 rewrite ?T14936 ?V14936 in V40418. ref_add_normalize_rhs V40418.
 have E28704 := List.Forall_inv Rest157.
 have Rest158 := List.Forall_inv_tail Rest157.
 have [T28704 V28704] := dut_add64_node_legacy_value choices phase path te store _ _ E28704 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T28704. rewrite ?T40418 in T28704. ref_add_normalize_rhs T28704.
 cbn [DAL.type_of_fexpr] in V28704. unfold DAC.value in V28704.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V28704.
 rewrite ?T40418 ?V40418 in V28704. ref_add_normalize_rhs V28704.
 have E40417 := List.Forall_inv Rest158.
 have Rest159 := List.Forall_inv_tail Rest158.
 have [T40417 V40417] := dut_add64_node_legacy_value choices phase path te store _ _ E40417 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40417. rewrite ?T14936 in T40417. ref_add_normalize_rhs T40417.
 cbn [DAL.type_of_fexpr] in V40417. unfold DAC.value in V40417.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40417.
 rewrite ?T14936 ?V14936 in V40417. ref_add_normalize_rhs V40417.
 have E29060 := List.Forall_inv Rest159.
 have Rest160 := List.Forall_inv_tail Rest159.
 have [T29060 V29060] := dut_add64_node_legacy_value choices phase path te store _ _ E29060 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T29060. rewrite ?T40417 in T29060. ref_add_normalize_rhs T29060.
 cbn [DAL.type_of_fexpr] in V29060. unfold DAC.value in V29060.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V29060.
 rewrite ?T40417 ?V40417 in V29060. ref_add_normalize_rhs V29060.
 have E40416 := List.Forall_inv Rest160.
 have Rest161 := List.Forall_inv_tail Rest160.
 have [T40416 V40416] := dut_add64_node_legacy_value choices phase path te store _ _ E40416 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40416. rewrite ?T14936 in T40416. ref_add_normalize_rhs T40416.
 cbn [DAL.type_of_fexpr] in V40416. unfold DAC.value in V40416.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40416.
 rewrite ?T14936 ?V14936 in V40416. ref_add_normalize_rhs V40416.
 have E29145 := List.Forall_inv Rest161.
 have Rest162 := List.Forall_inv_tail Rest161.
 have [T29145 V29145] := dut_add64_node_legacy_value choices phase path te store _ _ E29145 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T29145. rewrite ?T40416 in T29145. ref_add_normalize_rhs T29145.
 cbn [DAL.type_of_fexpr] in V29145. unfold DAC.value in V29145.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V29145.
 rewrite ?T40416 ?V40416 in V29145. ref_add_normalize_rhs V29145.
 have E40415 := List.Forall_inv Rest162.
 have Rest163 := List.Forall_inv_tail Rest162.
 have [T40415 V40415] := dut_add64_node_legacy_value choices phase path te store _ _ E40415 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40415. rewrite ?T14936 in T40415. ref_add_normalize_rhs T40415.
 cbn [DAL.type_of_fexpr] in V40415. unfold DAC.value in V40415.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40415.
 rewrite ?T14936 ?V14936 in V40415. ref_add_normalize_rhs V40415.
 have E29230 := List.Forall_inv Rest163.
 have Rest164 := List.Forall_inv_tail Rest163.
 have [T29230 V29230] := dut_add64_node_legacy_value choices phase path te store _ _ E29230 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T29230. rewrite ?T40415 in T29230. ref_add_normalize_rhs T29230.
 cbn [DAL.type_of_fexpr] in V29230. unfold DAC.value in V29230.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V29230.
 rewrite ?T40415 ?V40415 in V29230. ref_add_normalize_rhs V29230.
 have E40414 := List.Forall_inv Rest164.
 have Rest165 := List.Forall_inv_tail Rest164.
 have [T40414 V40414] := dut_add64_node_legacy_value choices phase path te store _ _ E40414 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40414. rewrite ?T14936 in T40414. ref_add_normalize_rhs T40414.
 cbn [DAL.type_of_fexpr] in V40414. unfold DAC.value in V40414.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40414.
 rewrite ?T14936 ?V14936 in V40414. ref_add_normalize_rhs V40414.
 have E29314 := List.Forall_inv Rest165.
 have Rest166 := List.Forall_inv_tail Rest165.
 have [T29314 V29314] := dut_add64_node_legacy_value choices phase path te store _ _ E29314 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T29314. rewrite ?T40414 in T29314. ref_add_normalize_rhs T29314.
 cbn [DAL.type_of_fexpr] in V29314. unfold DAC.value in V29314.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V29314.
 rewrite ?T40414 ?V40414 in V29314. ref_add_normalize_rhs V29314.
 have E40413 := List.Forall_inv Rest166.
 have Rest167 := List.Forall_inv_tail Rest166.
 have [T40413 V40413] := dut_add64_node_legacy_value choices phase path te store _ _ E40413 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40413. rewrite ?T14936 in T40413. ref_add_normalize_rhs T40413.
 cbn [DAL.type_of_fexpr] in V40413. unfold DAC.value in V40413.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40413.
 rewrite ?T14936 ?V14936 in V40413. ref_add_normalize_rhs V40413.
 have E29398 := List.Forall_inv Rest167.
 have Rest168 := List.Forall_inv_tail Rest167.
 have [T29398 V29398] := dut_add64_node_legacy_value choices phase path te store _ _ E29398 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T29398. rewrite ?T40413 in T29398. ref_add_normalize_rhs T29398.
 cbn [DAL.type_of_fexpr] in V29398. unfold DAC.value in V29398.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V29398.
 rewrite ?T40413 ?V40413 in V29398. ref_add_normalize_rhs V29398.
 have E40412 := List.Forall_inv Rest168.
 have Rest169 := List.Forall_inv_tail Rest168.
 have [T40412 V40412] := dut_add64_node_legacy_value choices phase path te store _ _ E40412 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40412. rewrite ?T14936 in T40412. ref_add_normalize_rhs T40412.
 cbn [DAL.type_of_fexpr] in V40412. unfold DAC.value in V40412.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40412.
 rewrite ?T14936 ?V14936 in V40412. ref_add_normalize_rhs V40412.
 have E29483 := List.Forall_inv Rest169.
 have Rest170 := List.Forall_inv_tail Rest169.
 have [T29483 V29483] := dut_add64_node_legacy_value choices phase path te store _ _ E29483 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T29483. rewrite ?T40412 in T29483. ref_add_normalize_rhs T29483.
 cbn [DAL.type_of_fexpr] in V29483. unfold DAC.value in V29483.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V29483.
 rewrite ?T40412 ?V40412 in V29483. ref_add_normalize_rhs V29483.
 have E40411 := List.Forall_inv Rest170.
 have Rest171 := List.Forall_inv_tail Rest170.
 have [T40411 V40411] := dut_add64_node_legacy_value choices phase path te store _ _ E40411 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40411. rewrite ?T14936 in T40411. ref_add_normalize_rhs T40411.
 cbn [DAL.type_of_fexpr] in V40411. unfold DAC.value in V40411.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40411.
 rewrite ?T14936 ?V14936 in V40411. ref_add_normalize_rhs V40411.
 have E29563 := List.Forall_inv Rest171.
 have Rest172 := List.Forall_inv_tail Rest171.
 have [T29563 V29563] := dut_add64_node_legacy_value choices phase path te store _ _ E29563 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T29563. rewrite ?T40411 in T29563. ref_add_normalize_rhs T29563.
 cbn [DAL.type_of_fexpr] in V29563. unfold DAC.value in V29563.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V29563.
 rewrite ?T40411 ?V40411 in V29563. ref_add_normalize_rhs V29563.
 have E40410 := List.Forall_inv Rest172.
 have Rest173 := List.Forall_inv_tail Rest172.
 have [T40410 V40410] := dut_add64_node_legacy_value choices phase path te store _ _ E40410 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40410. rewrite ?T14936 in T40410. ref_add_normalize_rhs T40410.
 cbn [DAL.type_of_fexpr] in V40410. unfold DAC.value in V40410.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40410.
 rewrite ?T14936 ?V14936 in V40410. ref_add_normalize_rhs V40410.
 have E29641 := List.Forall_inv Rest173.
 have Rest174 := List.Forall_inv_tail Rest173.
 have [T29641 V29641] := dut_add64_node_legacy_value choices phase path te store _ _ E29641 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T29641. rewrite ?T40410 in T29641. ref_add_normalize_rhs T29641.
 cbn [DAL.type_of_fexpr] in V29641. unfold DAC.value in V29641.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V29641.
 rewrite ?T40410 ?V40410 in V29641. ref_add_normalize_rhs V29641.
 have E40409 := List.Forall_inv Rest174.
 have Rest175 := List.Forall_inv_tail Rest174.
 have [T40409 V40409] := dut_add64_node_legacy_value choices phase path te store _ _ E40409 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40409. rewrite ?T14936 in T40409. ref_add_normalize_rhs T40409.
 cbn [DAL.type_of_fexpr] in V40409. unfold DAC.value in V40409.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40409.
 rewrite ?T14936 ?V14936 in V40409. ref_add_normalize_rhs V40409.
 have E29719 := List.Forall_inv Rest175.
 have Rest176 := List.Forall_inv_tail Rest175.
 have [T29719 V29719] := dut_add64_node_legacy_value choices phase path te store _ _ E29719 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T29719. rewrite ?T40409 in T29719. ref_add_normalize_rhs T29719.
 cbn [DAL.type_of_fexpr] in V29719. unfold DAC.value in V29719.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V29719.
 rewrite ?T40409 ?V40409 in V29719. ref_add_normalize_rhs V29719.
 have E40408 := List.Forall_inv Rest176.
 have Rest177 := List.Forall_inv_tail Rest176.
 have [T40408 V40408] := dut_add64_node_legacy_value choices phase path te store _ _ E40408 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40408. rewrite ?T14936 in T40408. ref_add_normalize_rhs T40408.
 cbn [DAL.type_of_fexpr] in V40408. unfold DAC.value in V40408.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40408.
 rewrite ?T14936 ?V14936 in V40408. ref_add_normalize_rhs V40408.
 have E29801 := List.Forall_inv Rest177.
 have Rest178 := List.Forall_inv_tail Rest177.
 have [T29801 V29801] := dut_add64_node_legacy_value choices phase path te store _ _ E29801 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T29801. rewrite ?T40408 in T29801. ref_add_normalize_rhs T29801.
 cbn [DAL.type_of_fexpr] in V29801. unfold DAC.value in V29801.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V29801.
 rewrite ?T40408 ?V40408 in V29801. ref_add_normalize_rhs V29801.
 have E40407 := List.Forall_inv Rest178.
 have Rest179 := List.Forall_inv_tail Rest178.
 have [T40407 V40407] := dut_add64_node_legacy_value choices phase path te store _ _ E40407 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40407. rewrite ?T14936 in T40407. ref_add_normalize_rhs T40407.
 cbn [DAL.type_of_fexpr] in V40407. unfold DAC.value in V40407.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40407.
 rewrite ?T14936 ?V14936 in V40407. ref_add_normalize_rhs V40407.
 have E29881 := List.Forall_inv Rest179.
 have Rest180 := List.Forall_inv_tail Rest179.
 have [T29881 V29881] := dut_add64_node_legacy_value choices phase path te store _ _ E29881 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T29881. rewrite ?T40407 in T29881. ref_add_normalize_rhs T29881.
 cbn [DAL.type_of_fexpr] in V29881. unfold DAC.value in V29881.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V29881.
 rewrite ?T40407 ?V40407 in V29881. ref_add_normalize_rhs V29881.
 have E40406 := List.Forall_inv Rest180.
 have Rest181 := List.Forall_inv_tail Rest180.
 have [T40406 V40406] := dut_add64_node_legacy_value choices phase path te store _ _ E40406 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40406. rewrite ?T14936 in T40406. ref_add_normalize_rhs T40406.
 cbn [DAL.type_of_fexpr] in V40406. unfold DAC.value in V40406.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40406.
 rewrite ?T14936 ?V14936 in V40406. ref_add_normalize_rhs V40406.
 have E29962 := List.Forall_inv Rest181.
 have Rest182 := List.Forall_inv_tail Rest181.
 have [T29962 V29962] := dut_add64_node_legacy_value choices phase path te store _ _ E29962 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T29962. rewrite ?T40406 in T29962. ref_add_normalize_rhs T29962.
 cbn [DAL.type_of_fexpr] in V29962. unfold DAC.value in V29962.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V29962.
 rewrite ?T40406 ?V40406 in V29962. ref_add_normalize_rhs V29962.
 have E40405 := List.Forall_inv Rest182.
 have Rest183 := List.Forall_inv_tail Rest182.
 have [T40405 V40405] := dut_add64_node_legacy_value choices phase path te store _ _ E40405 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40405. rewrite ?T14936 in T40405. ref_add_normalize_rhs T40405.
 cbn [DAL.type_of_fexpr] in V40405. unfold DAC.value in V40405.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40405.
 rewrite ?T14936 ?V14936 in V40405. ref_add_normalize_rhs V40405.
 have E30039 := List.Forall_inv Rest183.
 have Rest184 := List.Forall_inv_tail Rest183.
 have [T30039 V30039] := dut_add64_node_legacy_value choices phase path te store _ _ E30039 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T30039. rewrite ?T40405 in T30039. ref_add_normalize_rhs T30039.
 cbn [DAL.type_of_fexpr] in V30039. unfold DAC.value in V30039.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V30039.
 rewrite ?T40405 ?V40405 in V30039. ref_add_normalize_rhs V30039.
 have E40404 := List.Forall_inv Rest184.
 have Rest185 := List.Forall_inv_tail Rest184.
 have [T40404 V40404] := dut_add64_node_legacy_value choices phase path te store _ _ E40404 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40404. rewrite ?T14936 in T40404. ref_add_normalize_rhs T40404.
 cbn [DAL.type_of_fexpr] in V40404. unfold DAC.value in V40404.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40404.
 rewrite ?T14936 ?V14936 in V40404. ref_add_normalize_rhs V40404.
 have E30114 := List.Forall_inv Rest185.
 have Rest186 := List.Forall_inv_tail Rest185.
 have [T30114 V30114] := dut_add64_node_legacy_value choices phase path te store _ _ E30114 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T30114. rewrite ?T40404 in T30114. ref_add_normalize_rhs T30114.
 cbn [DAL.type_of_fexpr] in V30114. unfold DAC.value in V30114.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V30114.
 rewrite ?T40404 ?V40404 in V30114. ref_add_normalize_rhs V30114.
 have E40403 := List.Forall_inv Rest186.
 have Rest187 := List.Forall_inv_tail Rest186.
 have [T40403 V40403] := dut_add64_node_legacy_value choices phase path te store _ _ E40403 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40403. rewrite ?T14936 in T40403. ref_add_normalize_rhs T40403.
 cbn [DAL.type_of_fexpr] in V40403. unfold DAC.value in V40403.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40403.
 rewrite ?T14936 ?V14936 in V40403. ref_add_normalize_rhs V40403.
 have E30189 := List.Forall_inv Rest187.
 have Rest188 := List.Forall_inv_tail Rest187.
 have [T30189 V30189] := dut_add64_node_legacy_value choices phase path te store _ _ E30189 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T30189. rewrite ?T40403 in T30189. ref_add_normalize_rhs T30189.
 cbn [DAL.type_of_fexpr] in V30189. unfold DAC.value in V30189.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V30189.
 rewrite ?T40403 ?V40403 in V30189. ref_add_normalize_rhs V30189.
 have E40396 := List.Forall_inv Rest188.
 have Rest189 := List.Forall_inv_tail Rest188.
 have [T40396 V40396] := dut_add64_node_legacy_value choices phase path te store _ _ E40396 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40396. rewrite ?T14936 in T40396. ref_add_normalize_rhs T40396.
 cbn [DAL.type_of_fexpr] in V40396. unfold DAC.value in V40396.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40396.
 rewrite ?T14936 ?V14936 in V40396. ref_add_normalize_rhs V40396.
 have E31021 := List.Forall_inv Rest189.
 have Rest190 := List.Forall_inv_tail Rest189.
 have [T31021 V31021] := dut_add64_node_legacy_value choices phase path te store _ _ E31021 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T31021. rewrite ?T40396 in T31021. ref_add_normalize_rhs T31021.
 cbn [DAL.type_of_fexpr] in V31021. unfold DAC.value in V31021.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V31021.
 rewrite ?T40396 ?V40396 in V31021. ref_add_normalize_rhs V31021.
 have E40395 := List.Forall_inv Rest190.
 have Rest191 := List.Forall_inv_tail Rest190.
 have [T40395 V40395] := dut_add64_node_legacy_value choices phase path te store _ _ E40395 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40395. rewrite ?T14936 in T40395. ref_add_normalize_rhs T40395.
 cbn [DAL.type_of_fexpr] in V40395. unfold DAC.value in V40395.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40395.
 rewrite ?T14936 ?V14936 in V40395. ref_add_normalize_rhs V40395.
 have E31377 := List.Forall_inv Rest191.
 have Rest192 := List.Forall_inv_tail Rest191.
 have [T31377 V31377] := dut_add64_node_legacy_value choices phase path te store _ _ E31377 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T31377. rewrite ?T40395 in T31377. ref_add_normalize_rhs T31377.
 cbn [DAL.type_of_fexpr] in V31377. unfold DAC.value in V31377.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V31377.
 rewrite ?T40395 ?V40395 in V31377. ref_add_normalize_rhs V31377.
 have E40394 := List.Forall_inv Rest192.
 have Rest193 := List.Forall_inv_tail Rest192.
 have [T40394 V40394] := dut_add64_node_legacy_value choices phase path te store _ _ E40394 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40394. rewrite ?T14936 in T40394. ref_add_normalize_rhs T40394.
 cbn [DAL.type_of_fexpr] in V40394. unfold DAC.value in V40394.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40394.
 rewrite ?T14936 ?V14936 in V40394. ref_add_normalize_rhs V40394.
 have E31682 := List.Forall_inv Rest193.
 have Rest194 := List.Forall_inv_tail Rest193.
 have [T31682 V31682] := dut_add64_node_legacy_value choices phase path te store _ _ E31682 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T31682. rewrite ?T40394 in T31682. ref_add_normalize_rhs T31682.
 cbn [DAL.type_of_fexpr] in V31682. unfold DAC.value in V31682.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V31682.
 rewrite ?T40394 ?V40394 in V31682. ref_add_normalize_rhs V31682.
 have E40393 := List.Forall_inv Rest194.
 have Rest195 := List.Forall_inv_tail Rest194.
 have [T40393 V40393] := dut_add64_node_legacy_value choices phase path te store _ _ E40393 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40393. rewrite ?T14936 in T40393. ref_add_normalize_rhs T40393.
 cbn [DAL.type_of_fexpr] in V40393. unfold DAC.value in V40393.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40393.
 rewrite ?T14936 ?V14936 in V40393. ref_add_normalize_rhs V40393.
 have E32041 := List.Forall_inv Rest195.
 have Rest196 := List.Forall_inv_tail Rest195.
 have [T32041 V32041] := dut_add64_node_legacy_value choices phase path te store _ _ E32041 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T32041. rewrite ?T40393 in T32041. ref_add_normalize_rhs T32041.
 cbn [DAL.type_of_fexpr] in V32041. unfold DAC.value in V32041.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V32041.
 rewrite ?T40393 ?V40393 in V32041. ref_add_normalize_rhs V32041.
 have E40392 := List.Forall_inv Rest196.
 have Rest197 := List.Forall_inv_tail Rest196.
 have [T40392 V40392] := dut_add64_node_legacy_value choices phase path te store _ _ E40392 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40392. rewrite ?T14936 in T40392. ref_add_normalize_rhs T40392.
 cbn [DAL.type_of_fexpr] in V40392. unfold DAC.value in V40392.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40392.
 rewrite ?T14936 ?V14936 in V40392. ref_add_normalize_rhs V40392.
 have E32400 := List.Forall_inv Rest197.
 have Rest198 := List.Forall_inv_tail Rest197.
 have [T32400 V32400] := dut_add64_node_legacy_value choices phase path te store _ _ E32400 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T32400. rewrite ?T40392 in T32400. ref_add_normalize_rhs T32400.
 cbn [DAL.type_of_fexpr] in V32400. unfold DAC.value in V32400.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V32400.
 rewrite ?T40392 ?V40392 in V32400. ref_add_normalize_rhs V32400.
 have E40385 := List.Forall_inv Rest198.
 have Rest199 := List.Forall_inv_tail Rest198.
 have [T40385 V40385] := dut_add64_node_legacy_value choices phase path te store _ _ E40385 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40385. rewrite ?T14936 in T40385. ref_add_normalize_rhs T40385.
 cbn [DAL.type_of_fexpr] in V40385. unfold DAC.value in V40385.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40385.
 rewrite ?T14936 ?V14936 in V40385. ref_add_normalize_rhs V40385.
 have E32893 := List.Forall_inv Rest199.
 have Rest200 := List.Forall_inv_tail Rest199.
 have [T32893 V32893] := dut_add64_node_legacy_value choices phase path te store _ _ E32893 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T32893. rewrite ?T40385 in T32893. ref_add_normalize_rhs T32893.
 cbn [DAL.type_of_fexpr] in V32893. unfold DAC.value in V32893.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V32893.
 rewrite ?T40385 ?V40385 in V32893. ref_add_normalize_rhs V32893.
 have E39657 := List.Forall_inv Rest200.
 have Rest201 := List.Forall_inv_tail Rest200.
 have [T39657 V39657] := dut_add64_node_legacy_value choices phase path te store _ _ E39657 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T39657. rewrite ?T14936 in T39657. ref_add_normalize_rhs T39657.
 cbn [DAL.type_of_fexpr] in V39657. unfold DAC.value in V39657.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V39657.
 rewrite ?T14936 ?V14936 in V39657. ref_add_normalize_rhs V39657.
 have E33018 := List.Forall_inv Rest201.
 have Rest202 := List.Forall_inv_tail Rest201.
 have [T33018 V33018] := dut_add64_node_legacy_value choices phase path te store _ _ E33018 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T33018. rewrite ?T39657 in T33018. ref_add_normalize_rhs T33018.
 cbn [DAL.type_of_fexpr] in V33018. unfold DAC.value in V33018.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V33018.
 rewrite ?T39657 ?V39657 in V33018. ref_add_normalize_rhs V33018.
 have E40384 := List.Forall_inv Rest202.
 have Rest203 := List.Forall_inv_tail Rest202.
 have [T40384 V40384] := dut_add64_node_legacy_value choices phase path te store _ _ E40384 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40384. rewrite ?T14936 in T40384. ref_add_normalize_rhs T40384.
 cbn [DAL.type_of_fexpr] in V40384. unfold DAC.value in V40384.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40384.
 rewrite ?T14936 ?V14936 in V40384. ref_add_normalize_rhs V40384.
 have E33131 := List.Forall_inv Rest203.
 have Rest204 := List.Forall_inv_tail Rest203.
 have [T33131 V33131] := dut_add64_node_legacy_value choices phase path te store _ _ E33131 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T33131. rewrite ?T40384 in T33131. ref_add_normalize_rhs T33131.
 cbn [DAL.type_of_fexpr] in V33131. unfold DAC.value in V33131.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V33131.
 rewrite ?T40384 ?V40384 in V33131. ref_add_normalize_rhs V33131.
 have E40383 := List.Forall_inv Rest204.
 have Rest205 := List.Forall_inv_tail Rest204.
 have [T40383 V40383] := dut_add64_node_legacy_value choices phase path te store _ _ E40383 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40383. rewrite ?T14936 in T40383. ref_add_normalize_rhs T40383.
 cbn [DAL.type_of_fexpr] in V40383. unfold DAC.value in V40383.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40383.
 rewrite ?T14936 ?V14936 in V40383. ref_add_normalize_rhs V40383.
 have E33211 := List.Forall_inv Rest205.
 have Rest206 := List.Forall_inv_tail Rest205.
 have [T33211 V33211] := dut_add64_node_legacy_value choices phase path te store _ _ E33211 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T33211. rewrite ?T40383 in T33211. ref_add_normalize_rhs T33211.
 cbn [DAL.type_of_fexpr] in V33211. unfold DAC.value in V33211.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V33211.
 rewrite ?T40383 ?V40383 in V33211. ref_add_normalize_rhs V33211.
 have E40382 := List.Forall_inv Rest206.
 have Rest207 := List.Forall_inv_tail Rest206.
 have [T40382 V40382] := dut_add64_node_legacy_value choices phase path te store _ _ E40382 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40382. rewrite ?T14936 in T40382. ref_add_normalize_rhs T40382.
 cbn [DAL.type_of_fexpr] in V40382. unfold DAC.value in V40382.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40382.
 rewrite ?T14936 ?V14936 in V40382. ref_add_normalize_rhs V40382.
 have E33289 := List.Forall_inv Rest207.
 have Rest208 := List.Forall_inv_tail Rest207.
 have [T33289 V33289] := dut_add64_node_legacy_value choices phase path te store _ _ E33289 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T33289. rewrite ?T40382 in T33289. ref_add_normalize_rhs T33289.
 cbn [DAL.type_of_fexpr] in V33289. unfold DAC.value in V33289.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V33289.
 rewrite ?T40382 ?V40382 in V33289. ref_add_normalize_rhs V33289.
 have E40381 := List.Forall_inv Rest208.
 have Rest209 := List.Forall_inv_tail Rest208.
 have [T40381 V40381] := dut_add64_node_legacy_value choices phase path te store _ _ E40381 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40381. rewrite ?T14936 in T40381. ref_add_normalize_rhs T40381.
 cbn [DAL.type_of_fexpr] in V40381. unfold DAC.value in V40381.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40381.
 rewrite ?T14936 ?V14936 in V40381. ref_add_normalize_rhs V40381.
 have E33367 := List.Forall_inv Rest209.
 have Rest210 := List.Forall_inv_tail Rest209.
 have [T33367 V33367] := dut_add64_node_legacy_value choices phase path te store _ _ E33367 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T33367. rewrite ?T40381 in T33367. ref_add_normalize_rhs T33367.
 cbn [DAL.type_of_fexpr] in V33367. unfold DAC.value in V33367.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V33367.
 rewrite ?T40381 ?V40381 in V33367. ref_add_normalize_rhs V33367.
 have E40380 := List.Forall_inv Rest210.
 have Rest211 := List.Forall_inv_tail Rest210.
 have [T40380 V40380] := dut_add64_node_legacy_value choices phase path te store _ _ E40380 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40380. rewrite ?T14936 in T40380. ref_add_normalize_rhs T40380.
 cbn [DAL.type_of_fexpr] in V40380. unfold DAC.value in V40380.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40380.
 rewrite ?T14936 ?V14936 in V40380. ref_add_normalize_rhs V40380.
 have E33445 := List.Forall_inv Rest211.
 have Rest212 := List.Forall_inv_tail Rest211.
 have [T33445 V33445] := dut_add64_node_legacy_value choices phase path te store _ _ E33445 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T33445. rewrite ?T40380 in T33445. ref_add_normalize_rhs T33445.
 cbn [DAL.type_of_fexpr] in V33445. unfold DAC.value in V33445.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V33445.
 rewrite ?T40380 ?V40380 in V33445. ref_add_normalize_rhs V33445.
 have E40379 := List.Forall_inv Rest212.
 have Rest213 := List.Forall_inv_tail Rest212.
 have [T40379 V40379] := dut_add64_node_legacy_value choices phase path te store _ _ E40379 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40379. rewrite ?T14936 in T40379. ref_add_normalize_rhs T40379.
 cbn [DAL.type_of_fexpr] in V40379. unfold DAC.value in V40379.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40379.
 rewrite ?T14936 ?V14936 in V40379. ref_add_normalize_rhs V40379.
 have E33522 := List.Forall_inv Rest213.
 have Rest214 := List.Forall_inv_tail Rest213.
 have [T33522 V33522] := dut_add64_node_legacy_value choices phase path te store _ _ E33522 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T33522. rewrite ?T40379 in T33522. ref_add_normalize_rhs T33522.
 cbn [DAL.type_of_fexpr] in V33522. unfold DAC.value in V33522.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V33522.
 rewrite ?T40379 ?V40379 in V33522. ref_add_normalize_rhs V33522.
 have E40378 := List.Forall_inv Rest214.
 have Rest215 := List.Forall_inv_tail Rest214.
 have [T40378 V40378] := dut_add64_node_legacy_value choices phase path te store _ _ E40378 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40378. rewrite ?T14936 in T40378. ref_add_normalize_rhs T40378.
 cbn [DAL.type_of_fexpr] in V40378. unfold DAC.value in V40378.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40378.
 rewrite ?T14936 ?V14936 in V40378. ref_add_normalize_rhs V40378.
 have E33599 := List.Forall_inv Rest215.
 have Rest216 := List.Forall_inv_tail Rest215.
 have [T33599 V33599] := dut_add64_node_legacy_value choices phase path te store _ _ E33599 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T33599. rewrite ?T40378 in T33599. ref_add_normalize_rhs T33599.
 cbn [DAL.type_of_fexpr] in V33599. unfold DAC.value in V33599.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V33599.
 rewrite ?T40378 ?V40378 in V33599. ref_add_normalize_rhs V33599.
 have E40377 := List.Forall_inv Rest216.
 have Rest217 := List.Forall_inv_tail Rest216.
 have [T40377 V40377] := dut_add64_node_legacy_value choices phase path te store _ _ E40377 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40377. rewrite ?T14936 in T40377. ref_add_normalize_rhs T40377.
 cbn [DAL.type_of_fexpr] in V40377. unfold DAC.value in V40377.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40377.
 rewrite ?T14936 ?V14936 in V40377. ref_add_normalize_rhs V40377.
 have E33676 := List.Forall_inv Rest217.
 have Rest218 := List.Forall_inv_tail Rest217.
 have [T33676 V33676] := dut_add64_node_legacy_value choices phase path te store _ _ E33676 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T33676. rewrite ?T40377 in T33676. ref_add_normalize_rhs T33676.
 cbn [DAL.type_of_fexpr] in V33676. unfold DAC.value in V33676.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V33676.
 rewrite ?T40377 ?V40377 in V33676. ref_add_normalize_rhs V33676.
 have E40376 := List.Forall_inv Rest218.
 have Rest219 := List.Forall_inv_tail Rest218.
 have [T40376 V40376] := dut_add64_node_legacy_value choices phase path te store _ _ E40376 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40376. rewrite ?T14936 in T40376. ref_add_normalize_rhs T40376.
 cbn [DAL.type_of_fexpr] in V40376. unfold DAC.value in V40376.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40376.
 rewrite ?T14936 ?V14936 in V40376. ref_add_normalize_rhs V40376.
 have E33754 := List.Forall_inv Rest219.
 have Rest220 := List.Forall_inv_tail Rest219.
 have [T33754 V33754] := dut_add64_node_legacy_value choices phase path te store _ _ E33754 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T33754. rewrite ?T40376 in T33754. ref_add_normalize_rhs T33754.
 cbn [DAL.type_of_fexpr] in V33754. unfold DAC.value in V33754.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V33754.
 rewrite ?T40376 ?V40376 in V33754. ref_add_normalize_rhs V33754.
 have E40375 := List.Forall_inv Rest220.
 have Rest221 := List.Forall_inv_tail Rest220.
 have [T40375 V40375] := dut_add64_node_legacy_value choices phase path te store _ _ E40375 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40375. rewrite ?T14936 in T40375. ref_add_normalize_rhs T40375.
 cbn [DAL.type_of_fexpr] in V40375. unfold DAC.value in V40375.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40375.
 rewrite ?T14936 ?V14936 in V40375. ref_add_normalize_rhs V40375.
 have E33834 := List.Forall_inv Rest221.
 have Rest222 := List.Forall_inv_tail Rest221.
 have [T33834 V33834] := dut_add64_node_legacy_value choices phase path te store _ _ E33834 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T33834. rewrite ?T40375 in T33834. ref_add_normalize_rhs T33834.
 cbn [DAL.type_of_fexpr] in V33834. unfold DAC.value in V33834.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V33834.
 rewrite ?T40375 ?V40375 in V33834. ref_add_normalize_rhs V33834.
 split; first exact V15276.
 split; first exact V16207.
 split; first exact V17133.
 split; first exact V18066.
 split; first exact V18992.
 split; first exact V19917.
 split; first exact V22386.
 split; first exact V22472.
 split; first exact V22568.
 split; first exact V22654.
 split; first exact V22754.
 split; first exact V22838.
 split; first exact V22919.
 split; first exact V23013.
 split; first exact V23094.
 split; first exact V23191.
 split; first exact V23269.
 split; first exact V23352.
 split; first exact V23433.
 split; first exact V23511.
 split; first exact V23665.
 split; first exact V23817.
 split; first exact V24204.
 split; first exact V24778.
 split; first exact V25100.
 split; first exact V25246.
 split; first exact V25391.
 split; first exact V25536.
 split; first exact V25679.
 split; first exact V25755.
 split; first exact V25830.
 split; first exact V25944.
 split; first exact V26061.
 split; first exact V26176.
 split; first exact V26257.
 split; first exact V26383.
 split; first exact V26510.
 split; first exact V26604.
 split; first exact V26790.
 split; first exact V26816.
 split; first exact V27167.
 split; first exact V27790.
 split; first exact V28347.
 split; first exact V28704.
 split; first exact V29060.
 split; first exact V29145.
 split; first exact V29230.
 split; first exact V29314.
 split; first exact V29398.
 split; first exact V29483.
 split; first exact V29563.
 split; first exact V29641.
 split; first exact V29719.
 split; first exact V29801.
 split; first exact V29881.
 split; first exact V29962.
 split; first exact V30039.
 split; first exact V30114.
 split; first exact V30189.
 split; first exact V31021.
 split; first exact V31377.
 split; first exact V31682.
 split; first exact V32041.
 split; first exact V32400.
 split; first exact V32893.
 split; first exact V33018.
 split; first exact V33131.
 split; first exact V33211.
 split; first exact V33289.
 split; first exact V33367.
 split; first exact V33445.
 split; first exact V33522.
 split; first exact V33599.
 split; first exact V33676.
 split; first exact V33754.
 exact V33834.
Qed.
Print Assumptions reference_add_x1_x2_x3_path_decodes_compact.
