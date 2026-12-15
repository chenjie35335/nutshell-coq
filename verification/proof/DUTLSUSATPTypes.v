From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates DUTLSUSATPBindings.
Module DUTLSUSATPTypes.


Definition nodes : seq NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.stmt := [::lo_module_0_stmt_19284;lo_module_0_stmt_19070;lo_module_0_stmt_19124;lo_module_0_stmt_19125;lo_module_0_stmt_19068;lo_module_0_stmt_19127;lo_module_0_stmt_19128;lo_module_0_stmt_19129;lo_module_0_stmt_19115;lo_module_0_stmt_19131;lo_module_0_stmt_19132;lo_module_0_stmt_19133;lo_module_0_stmt_19109;lo_module_0_stmt_19135;lo_module_0_stmt_19136;lo_module_0_stmt_19137;lo_module_0_stmt_19037;lo_module_0_stmt_19139;lo_module_0_stmt_19140;lo_module_0_stmt_19141;lo_module_0_stmt_19076;lo_module_0_stmt_19143;lo_module_0_stmt_19144;lo_module_0_stmt_19145;lo_module_0_stmt_19033;lo_module_0_stmt_19147;lo_module_0_stmt_19148;lo_module_0_stmt_19149;lo_module_0_stmt_19039;lo_module_0_stmt_19151;lo_module_0_stmt_19152;lo_module_0_stmt_19153;lo_module_0_stmt_19089;lo_module_0_stmt_19155;lo_module_0_stmt_19156;lo_module_0_stmt_19157;lo_module_0_stmt_19083;lo_module_0_stmt_19159;lo_module_0_stmt_19160;lo_module_0_stmt_19161;lo_module_0_stmt_19069;lo_module_0_stmt_19163;lo_module_0_stmt_19164;lo_module_0_stmt_19165;lo_module_0_stmt_19167;lo_module_0_stmt_19168;lo_module_0_stmt_19169;lo_module_0_stmt_18940;lo_module_0_stmt_19060;lo_module_0_stmt_18939;lo_module_0_stmt_19061;lo_module_0_stmt_19062;lo_module_0_stmt_18938;lo_module_0_stmt_19063;lo_module_0_stmt_19064;lo_module_0_stmt_18937;lo_module_0_stmt_19055;lo_module_0_stmt_18936;lo_module_0_stmt_19056;lo_module_0_stmt_19057;lo_module_0_stmt_18935;lo_module_0_stmt_19058;lo_module_0_stmt_19059;lo_module_0_stmt_19065;lo_module_0_stmt_18934;lo_module_0_stmt_19049;lo_module_0_stmt_18933;lo_module_0_stmt_19050;lo_module_0_stmt_19051;lo_module_0_stmt_18932;lo_module_0_stmt_19052;lo_module_0_stmt_19053;lo_module_0_stmt_18931;lo_module_0_stmt_19044;lo_module_0_stmt_18930;lo_module_0_stmt_19045;lo_module_0_stmt_19046;lo_module_0_stmt_18929;lo_module_0_stmt_19047;lo_module_0_stmt_19048;lo_module_0_stmt_19054;lo_module_0_stmt_19066;lo_module_0_stmt_19171;lo_module_0_stmt_19172;lo_module_0_stmt_19173;lo_module_0_stmt_18997;lo_module_0_stmt_19175;lo_module_0_stmt_19176;lo_module_0_stmt_19177;lo_module_0_stmt_19081;lo_module_0_stmt_19179;lo_module_0_stmt_19180;lo_module_0_stmt_19181;lo_module_0_stmt_19079;lo_module_0_stmt_19183;lo_module_0_stmt_19184;lo_module_0_stmt_19185;lo_module_0_stmt_19020;lo_module_0_stmt_19187;lo_module_0_stmt_19188;lo_module_0_stmt_19189;lo_module_0_stmt_19119;lo_module_0_stmt_19191;lo_module_0_stmt_19192;lo_module_0_stmt_19193;lo_module_0_stmt_19043;lo_module_0_stmt_19195;lo_module_0_stmt_19196;lo_module_0_stmt_19197;lo_module_0_stmt_19075;lo_module_0_stmt_19199;lo_module_0_stmt_19200;lo_module_0_stmt_19201;lo_module_0_stmt_19073;lo_module_0_stmt_19203;lo_module_0_stmt_19204;lo_module_0_stmt_19205;lo_module_0_stmt_19018;lo_module_0_stmt_19207;lo_module_0_stmt_19208;lo_module_0_stmt_19209;lo_module_0_stmt_19113;lo_module_0_stmt_19211;lo_module_0_stmt_19212;lo_module_0_stmt_19213;lo_module_0_stmt_19099;lo_module_0_stmt_19100;lo_module_0_stmt_19097;lo_module_0_stmt_19098;lo_module_0_stmt_19101;lo_module_0_stmt_19094;lo_module_0_stmt_19095;lo_module_0_stmt_19092;lo_module_0_stmt_19093;lo_module_0_stmt_19096;lo_module_0_stmt_19102;lo_module_0_stmt_19103;lo_module_0_stmt_19215;lo_module_0_stmt_19216;lo_module_0_stmt_19217;lo_module_0_stmt_19022;lo_module_0_stmt_19219;lo_module_0_stmt_19220;lo_module_0_stmt_19221;lo_module_0_stmt_19111;lo_module_0_stmt_19223;lo_module_0_stmt_19224;lo_module_0_stmt_19225;lo_module_0_stmt_19077;lo_module_0_stmt_19227;lo_module_0_stmt_19228;lo_module_0_stmt_19229;lo_module_0_stmt_19117;lo_module_0_stmt_19231;lo_module_0_stmt_19232;lo_module_0_stmt_19233;lo_module_0_stmt_19071;lo_module_0_stmt_19235;lo_module_0_stmt_19236;lo_module_0_stmt_19237;lo_module_0_stmt_19107;lo_module_0_stmt_19239;lo_module_0_stmt_19240;lo_module_0_stmt_19241;lo_module_0_stmt_19085;lo_module_0_stmt_19243;lo_module_0_stmt_19244;lo_module_0_stmt_19245;lo_module_0_stmt_19072;lo_module_0_stmt_19247;lo_module_0_stmt_19248;lo_module_0_stmt_19249;lo_module_0_stmt_19087;lo_module_0_stmt_19251;lo_module_0_stmt_19252;lo_module_0_stmt_19253;lo_module_0_stmt_19091;lo_module_0_stmt_19255;lo_module_0_stmt_19256;lo_module_0_stmt_19257;lo_module_0_stmt_19035;lo_module_0_stmt_19259;lo_module_0_stmt_19260;lo_module_0_stmt_19261;lo_module_0_stmt_19105;lo_module_0_stmt_19263;lo_module_0_stmt_19264;lo_module_0_stmt_19265;lo_module_0_stmt_19041;lo_module_0_stmt_19267;lo_module_0_stmt_19268;lo_module_0_stmt_19269;lo_module_0_stmt_19270;lo_module_0_stmt_19271;lo_module_0_stmt_19272;lo_module_0_stmt_19285;lo_module_0_stmt_19290;lo_module_0_stmt_19273;lo_module_0_stmt_19274;lo_module_0_stmt_19286;lo_module_0_stmt_19291;lo_module_0_stmt_19121;lo_module_0_stmt_19122;lo_module_0_stmt_19287;lo_module_0_stmt_19292;lo_module_0_stmt_19275;lo_module_0_stmt_19288;lo_module_0_stmt_19293;lo_module_0_stmt_19276;lo_module_0_stmt_19277;lo_module_0_stmt_19289;lo_module_0_stmt_19294;lo_module_0_stmt_19295;lo_module_0_stmt_19067;lo_module_0_stmt_19333;lo_module_0_stmt_19334;lo_module_0_stmt_19335;lo_module_0_stmt_19336;lo_module_0_stmt_19337;lo_module_0_stmt_19309;lo_module_0_stmt_19310;lo_module_0_stmt_19311;lo_module_0_stmt_19301;lo_module_0_stmt_19307;lo_module_0_stmt_19308;lo_module_0_stmt_19312;lo_module_0_stmt_19313;lo_module_0_stmt_19314;lo_module_0_stmt_19315;lo_module_0_stmt_19329;lo_module_0_stmt_19330;lo_module_0_stmt_19331;lo_module_0_stmt_19332;lo_module_0_stmt_21643;lo_module_0_stmt_21644;lo_module_0_stmt_21645;lo_module_0_stmt_21646;lo_module_0_stmt_21672;lo_module_0_stmt_61395;lo_module_0_stmt_63935].
Definition targets_1:seq VarOrder.T := [::44281%num;43579%num;44280%num;43578%num;44279%num;43595%num;44285%num;43583%num;44284%num;43582%num;44283%num;43581%num;44291%num;43589%num;44290%num;43588%num;44289%num;43587%num;44295%num;43593%num;44294%num;43592%num;44293%num;43591%num;44045%num;44042%num;44044%num;44047%num;44046%num;44043%num;44041%num;44040%num;44039%num;43314%num;44026%num;43804%num;44025%num;44020%num;41814%num;41813%num;41812%num;41788%num;41542%num].
Lemma type_certificate_1:check_type_targets targets_1(Fuint 1)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_2:seq VarOrder.T := [::44278%num;44282%num;44288%num;44292%num;44268%num;44269%num;44272%num;44273%num].
Lemma type_certificate_2:check_type_targets targets_2(Fuint 2)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_3:seq VarOrder.T := [::44277%num;44276%num;44287%num;44286%num;44267%num;44266%num;44271%num;44270%num].
Lemma type_certificate_3:check_type_targets targets_3(Fuint 3)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_5:seq VarOrder.T := [::44263%num].
Lemma type_certificate_5:check_type_targets targets_5(Fuint 5)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_6:seq VarOrder.T := [::44275%num;44274%num;44265%num;44264%num].
Lemma type_certificate_6:check_type_targets targets_6(Fuint 6)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_12:seq VarOrder.T := [::44205%num;44203%num;44201%num;44150%num].
Lemma type_certificate_12:check_type_targets targets_12(Fuint 12)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_64:seq VarOrder.T := [::44064%num;44262%num;44260%num;44256%num;44259%num;44257%num;44255%num;44251%num;44254%num;44252%num;44250%num;44246%num;44249%num;44247%num;44245%num;44241%num;44244%num;44242%num;44240%num;44236%num;44239%num;44237%num;44235%num;44231%num;44234%num;44232%num;44230%num;44226%num;44229%num;44227%num;44225%num;44221%num;44224%num;44222%num;44220%num;44216%num;44219%num;44217%num;44215%num;44211%num;44214%num;44212%num;44210%num;44207%num;44208%num;44206%num;44202%num;44197%num;44200%num;44198%num;44196%num;44192%num;44195%num;44193%num;44191%num;44187%num;44190%num;44188%num;44186%num;44182%num;44185%num;44183%num;44181%num;44177%num;44180%num;44178%num;44176%num;44172%num;44175%num;44173%num;44171%num;44167%num;44170%num;44168%num;44166%num;44162%num;44165%num;44163%num;44161%num;44157%num;44160%num;44158%num;44156%num;44152%num;44155%num;44153%num;44151%num;44146%num;44149%num;44147%num;44145%num;44141%num;44144%num;44142%num;44140%num;44136%num;44139%num;44137%num;44135%num;44131%num;44134%num;44132%num;44130%num;44126%num;44129%num;44127%num;44125%num;44121%num;44124%num;44122%num;44120%num;44116%num;44119%num;44117%num;44115%num;44111%num;44114%num;44112%num;44110%num;44106%num;44109%num;44107%num;44105%num;44101%num;44104%num;44102%num;44100%num;44096%num;44099%num;44097%num;44095%num;44091%num;44094%num;44092%num;44090%num;44086%num;44089%num;44087%num;44085%num;44081%num;44084%num;44082%num;44080%num;44079%num;44078%num;42046%num;44073%num;44063%num;44062%num;44077%num;44071%num;44061%num;44060%num;44069%num;44059%num;44058%num;44067%num;44057%num;44056%num;44076%num;44065%num;44055%num;44054%num;43706%num;44024%num;44022%num;44023%num;44021%num;44019%num;41971%num;3602%num;66%num].
Lemma type_certificate_64:check_type_targets targets_64(Fuint 64)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires.
Proof.
 unfold frontier_type_facts,NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires.
 repeat (apply List.Forall_cons; [apply NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type; cbn [NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.statements.
 { cbn[nodes List.In]in Member. cbn[NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.statements List.In];tauto. }
 have Pending:=NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type_1 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_1 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires nodes targets_1(Fuint 1)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_1.
Qed.
Theorem node_type_2 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_2 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires nodes targets_2(Fuint 2)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_2.
Qed.
Theorem node_type_3 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_3 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires nodes targets_3(Fuint 3)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_3.
Qed.
Theorem node_type_5 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_5 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires nodes targets_5(Fuint 5)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_5.
Qed.
Theorem node_type_6 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_6 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires nodes targets_6(Fuint 6)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_6.
Qed.
Theorem node_type_12 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_12 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires nodes targets_12(Fuint 12)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_12.
Qed.
Theorem node_type_64 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_64 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUSATPBindings.DUTLSUSATPBindings.wires nodes targets_64(Fuint 64)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_64.
Qed.
End DUTLSUSATPTypes.
