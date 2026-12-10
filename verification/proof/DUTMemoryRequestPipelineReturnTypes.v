From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates DUTMemoryRequestPipelineReturnBindings.
Module DUTMemoryRequestPipelineReturnTypes.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module B := DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.
Definition nodes : seq V.C.stmt := [::lo_module_0_stmt_59704;lo_module_0_stmt_59929;lo_module_0_stmt_59621;lo_module_0_stmt_59622;lo_module_0_stmt_59690;lo_module_0_stmt_59692;lo_module_0_stmt_59693;lo_module_0_stmt_59691;lo_module_0_stmt_59694;lo_module_0_stmt_59695;lo_module_0_stmt_59696;lo_module_0_stmt_59697;lo_module_0_stmt_59698;lo_module_0_stmt_59699;lo_module_0_stmt_59700;lo_module_0_stmt_59701;lo_module_0_stmt_59702;lo_module_0_stmt_59705;lo_module_0_stmt_59688;lo_module_0_stmt_59706;lo_module_0_stmt_59707;lo_module_0_stmt_59708;lo_module_0_stmt_59709;lo_module_0_stmt_59710;lo_module_0_stmt_59711;lo_module_0_stmt_59712;lo_module_0_stmt_59713;lo_module_0_stmt_59714;lo_module_0_stmt_59715;lo_module_0_stmt_59716;lo_module_0_stmt_59717;lo_module_0_stmt_59685;lo_module_0_stmt_59718;lo_module_0_stmt_59687;lo_module_0_stmt_59719;lo_module_0_stmt_59720;lo_module_0_stmt_59721;lo_module_0_stmt_59722;lo_module_0_stmt_59723;lo_module_0_stmt_59724;lo_module_0_stmt_59725;lo_module_0_stmt_59726;lo_module_0_stmt_59727;lo_module_0_stmt_59728;lo_module_0_stmt_59729;lo_module_0_stmt_59730;lo_module_0_stmt_59731;lo_module_0_stmt_59732;lo_module_0_stmt_59733;lo_module_0_stmt_59734;lo_module_0_stmt_59735;lo_module_0_stmt_59736;lo_module_0_stmt_59738;lo_module_0_stmt_59764;lo_module_0_stmt_59765;lo_module_0_stmt_59766;lo_module_0_stmt_59767;lo_module_0_stmt_59768;lo_module_0_stmt_59769;lo_module_0_stmt_59771;lo_module_0_stmt_59772;lo_module_0_stmt_59773;lo_module_0_stmt_59774;lo_module_0_stmt_59775;lo_module_0_stmt_59776;lo_module_0_stmt_59777;lo_module_0_stmt_59778;lo_module_0_stmt_59779;lo_module_0_stmt_59780;lo_module_0_stmt_59781;lo_module_0_stmt_59782;lo_module_0_stmt_59783;lo_module_0_stmt_59784;lo_module_0_stmt_59785;lo_module_0_stmt_59786;lo_module_0_stmt_59787;lo_module_0_stmt_59788;lo_module_0_stmt_59789;lo_module_0_stmt_59790;lo_module_0_stmt_59791;lo_module_0_stmt_59792;lo_module_0_stmt_59793;lo_module_0_stmt_59794;lo_module_0_stmt_59795;lo_module_0_stmt_59796;lo_module_0_stmt_59797;lo_module_0_stmt_59798;lo_module_0_stmt_59799;lo_module_0_stmt_59800;lo_module_0_stmt_59801;lo_module_0_stmt_59802;lo_module_0_stmt_59803;lo_module_0_stmt_59804;lo_module_0_stmt_59805;lo_module_0_stmt_59806;lo_module_0_stmt_59807;lo_module_0_stmt_59808;lo_module_0_stmt_59809;lo_module_0_stmt_59810;lo_module_0_stmt_59811;lo_module_0_stmt_59812;lo_module_0_stmt_59813;lo_module_0_stmt_59814;lo_module_0_stmt_59815;lo_module_0_stmt_59816;lo_module_0_stmt_59817;lo_module_0_stmt_59818;lo_module_0_stmt_59819;lo_module_0_stmt_59820;lo_module_0_stmt_59821;lo_module_0_stmt_59822;lo_module_0_stmt_59823;lo_module_0_stmt_59824;lo_module_0_stmt_59825;lo_module_0_stmt_59826;lo_module_0_stmt_59827;lo_module_0_stmt_59828;lo_module_0_stmt_59829;lo_module_0_stmt_59830;lo_module_0_stmt_59831;lo_module_0_stmt_59832;lo_module_0_stmt_59833;lo_module_0_stmt_59834;lo_module_0_stmt_59835;lo_module_0_stmt_59836;lo_module_0_stmt_59686;lo_module_0_stmt_59837;lo_module_0_stmt_59838;lo_module_0_stmt_59839;lo_module_0_stmt_59840;lo_module_0_stmt_59841;lo_module_0_stmt_59842;lo_module_0_stmt_59843;lo_module_0_stmt_59844;lo_module_0_stmt_59845;lo_module_0_stmt_59846;lo_module_0_stmt_59847;lo_module_0_stmt_59848;lo_module_0_stmt_59849;lo_module_0_stmt_59850;lo_module_0_stmt_59851;lo_module_0_stmt_59852;lo_module_0_stmt_59853;lo_module_0_stmt_59854;lo_module_0_stmt_59855;lo_module_0_stmt_59856;lo_module_0_stmt_59857;lo_module_0_stmt_59858;lo_module_0_stmt_59859;lo_module_0_stmt_59860;lo_module_0_stmt_59861;lo_module_0_stmt_59862;lo_module_0_stmt_59863;lo_module_0_stmt_59864;lo_module_0_stmt_59865;lo_module_0_stmt_59866;lo_module_0_stmt_59867;lo_module_0_stmt_59868;lo_module_0_stmt_59869;lo_module_0_stmt_59870;lo_module_0_stmt_59871;lo_module_0_stmt_59930;lo_module_0_stmt_59623;lo_module_0_stmt_59624;lo_module_0_stmt_59625;lo_module_0_stmt_59931;lo_module_0_stmt_59932;lo_module_0_stmt_59936;lo_module_0_stmt_59941;lo_module_0_stmt_59946;lo_module_0_stmt_59947;lo_module_0_stmt_59948;lo_module_0_stmt_59990;lo_module_0_stmt_59951;lo_module_0_stmt_59993;lo_module_0_stmt_59994;lo_module_0_stmt_59952;lo_module_0_stmt_59995;lo_module_0_stmt_59996;lo_module_0_stmt_59997;lo_module_0_stmt_59998;lo_module_0_stmt_59999;lo_module_0_stmt_60017;lo_module_0_stmt_60018;lo_module_0_stmt_60026;lo_module_0_stmt_60037;lo_module_0_stmt_60043;lo_module_0_stmt_60059;lo_module_0_stmt_60067;lo_module_0_stmt_60068;lo_module_0_stmt_60069;lo_module_0_stmt_60070;lo_module_0_stmt_60071;lo_module_0_stmt_60072;lo_module_0_stmt_60073;lo_module_0_stmt_60074;lo_module_0_stmt_60075;lo_module_0_stmt_60078;lo_module_0_stmt_60079;lo_module_0_stmt_60080;lo_module_0_stmt_60083;lo_module_0_stmt_60091;lo_module_0_stmt_60101;lo_module_0_stmt_60115].
Definition targets_1:seq VarOrder.T := [::5017%num;5210%num;5440%num;4936%num;5388%num;4909%num;5384%num;5387%num;4910%num;5386%num;5385%num;5383%num;5382%num;5381%num;4935%num;5380%num;5243%num;5378%num;5379%num;4911%num;5377%num;5376%num;5375%num;5369%num;5374%num;5372%num;5373%num;5371%num;5370%num;5368%num;5224%num;5367%num;4918%num;5366%num;4916%num;5365%num;5364%num;5272%num;5359%num;5363%num;5361%num;5362%num;5360%num;5358%num;5357%num;5356%num;5258%num;5355%num;5280%num;5042%num;5059%num;5093%num;5005%num;5339%num;5152%num;5338%num;5150%num;5337%num;5334%num;5336%num;5335%num;5333%num;5109%num;5332%num;5151%num;5329%num;5330%num;5331%num;5149%num;5328%num;5167%num;5327%num;5325%num;5326%num;5324%num;5323%num;5322%num;5321%num;5286%num;5116%num;5319%num;5320%num;5144%num;5318%num;5317%num;5316%num;5310%num;5315%num;5313%num;5314%num;5312%num;5311%num;5309%num;5164%num;5308%num;5307%num;5306%num;5301%num;5305%num;5303%num;5304%num;5302%num;5300%num;5296%num;5299%num;5298%num;5297%num;5295%num;5132%num;5294%num;5292%num;5293%num;5291%num;5290%num;5289%num;5288%num;5287%num;5285%num;5284%num;5283%num;5282%num;5281%num;5279%num;5278%num;4301%num;5277%num;4915%num;5276%num;5275%num;5274%num;5273%num;5263%num;5267%num;5271%num;5269%num;5270%num;5268%num;5266%num;5265%num;5264%num;5262%num;5249%num;5261%num;5260%num;5255%num;5259%num;5257%num;5256%num;5254%num;5253%num;5252%num;5251%num;5250%num;5248%num;5247%num;4299%num;5246%num;5245%num;5244%num;5242%num;4947%num;5199%num;5439%num;5438%num;4950%num;5209%num;5204%num;5197%num;5163%num;5142%num;5159%num;5162%num;5143%num;5161%num;5160%num;5158%num;5134%num;5076%num;5091%num;5082%num;5089%num;5088%num;5087%num;5086%num].
Lemma type_certificate_1:check_type_targets targets_1(Fuint 1)(propagate_node_types nodes(frontier_type_table B.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_3:seq VarOrder.T := [::5203%num;5039%num;5196%num;5057%num;5115%num;5133%num;5126%num;5114%num;5107%num;5099%num;5070%num;5090%num;5080%num;5085%num;5084%num;5079%num;5069%num;5056%num;5038%num;4297%num].
Lemma type_certificate_3:check_type_targets targets_3(Fuint 3)(propagate_node_types nodes(frontier_type_table B.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts V.C.pending V.C.reg_ids V.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:V.edge_view choices phase previous inputs states) :
 frontier_type_facts (V.view_types view) B.wires.
Proof.
 unfold frontier_type_facts,B.wires.
 repeat (apply List.Forall_cons; [apply B.wire_type; cbn [B.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:V.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (V.view_types view)
 (V.C.current_values (V.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st B.statements.
 { cbn[nodes List.In]in Member. cbn[B.statements List.In];tauto. }
 have Pending:=B.member_pending st Included.
 destruct st; try discriminate Tag. exact (V.view_nodes view _ _ Pending).
Qed.
Theorem node_type_1 choices phase previous inputs states(view:V.edge_view choices phase previous inputs states)id :List.In id targets_1 ->TE.vtyp id(V.view_types view)=Fuint 1.
Proof.
 apply(checked_type_targets_sound B.wires nodes targets_1(Fuint 1)(V.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](V.view_types view)(V.C.current_values(V.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_1.
Qed.
Theorem node_type_3 choices phase previous inputs states(view:V.edge_view choices phase previous inputs states)id :List.In id targets_3 ->TE.vtyp id(V.view_types view)=Fuint 3.
Proof.
 apply(checked_type_targets_sound B.wires nodes targets_3(Fuint 3)(V.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](V.view_types view)(V.C.current_values(V.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_3.
Qed.
End DUTMemoryRequestPipelineReturnTypes.
