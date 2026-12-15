From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualFlatEdgeView TypeFlowCertificates DUTFrontendOpcodeBindings.
Module DUTFrontendOpcodeTypes.


Definition nodes : seq NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.stmt := NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.bool_nodes.
Definition targets : seq VarOrder.T := [::47210%num;47208%num;47206%num;47204%num;47202%num;47200%num;47198%num;47196%num;47194%num;47192%num;47190%num;47188%num;47186%num;47184%num;47182%num;47180%num;47178%num;47176%num;47174%num;47172%num;47170%num;47168%num;47166%num;47164%num;47162%num;47160%num;47158%num;47156%num;47154%num;47152%num;47150%num;47148%num;47145%num;47128%num;47141%num;47140%num;47139%num;47138%num;47130%num;47134%num;47133%num;47132%num;47131%num;47129%num;47127%num;46972%num;47074%num;47073%num;47072%num;47071%num;47070%num;47069%num;47068%num;47067%num;47066%num;47065%num;47064%num;47063%num;47062%num;47061%num;47060%num;47059%num;47058%num;47057%num;47056%num;47055%num;47054%num;47053%num;47052%num;47051%num;47050%num;47049%num;47048%num;47047%num;47046%num;47045%num;47044%num;47043%num;47042%num;47041%num;47040%num;47039%num;47038%num;47037%num;47036%num;47035%num;47034%num;47033%num;47032%num;47031%num;47030%num;47029%num;47028%num;47027%num;47026%num;47025%num;47024%num;47023%num;47022%num;47021%num;47020%num;47019%num;47018%num;47017%num;47016%num;47015%num;47014%num;47013%num;47012%num;47011%num;47010%num;47009%num;47008%num;47007%num;47006%num;47005%num;47004%num;47003%num;47002%num;47001%num;47000%num;46999%num;46998%num;46997%num;46996%num;46995%num;46994%num;46993%num;46992%num;46991%num;46990%num;46989%num;46988%num;46987%num;46986%num;46985%num;46984%num;46983%num;46982%num;46981%num;46980%num;46979%num;46978%num;46977%num;46976%num;46975%num;46974%num;46973%num;46971%num;46966%num;46968%num;46967%num;46965%num;46927%num;46951%num;46950%num;46949%num;46948%num;46947%num;46946%num;46945%num;46944%num;46943%num;46942%num;46941%num;46940%num;46939%num;46938%num;46937%num;46936%num;46935%num;46934%num;46933%num;46932%num;46931%num;46930%num;46929%num;46928%num;46926%num;46751%num;46923%num;46922%num;46813%num;46812%num;46811%num;46810%num;46809%num;46808%num;46807%num;46806%num;46805%num;46916%num;46804%num;46803%num;46913%num;46912%num;46802%num;46801%num;46909%num;46908%num;46800%num;46799%num;46798%num;46797%num;46796%num;46795%num;46903%num;46902%num;46794%num;46793%num;46891%num;46898%num;46897%num;46893%num;46892%num;46890%num;46792%num;46791%num;46882%num;46884%num;46883%num;46881%num;46790%num;46789%num;46876%num;46875%num;46788%num;46787%num;46872%num;46871%num;46786%num;46785%num;46862%num;46864%num;46865%num;46863%num;46861%num;46784%num;46783%num;46855%num;46856%num;46854%num;46782%num;46781%num;46848%num;46849%num;46847%num;46780%num;46779%num;46778%num;46777%num;46840%num;46842%num;46841%num;46839%num;46776%num;46775%num;46833%num;46835%num;46834%num;46832%num;46774%num;46773%num;46772%num;46771%num;46770%num;46769%num;46768%num;46767%num;46766%num;46765%num;46825%num;46824%num;46764%num;46763%num;46762%num;46761%num;46760%num;46759%num;46758%num;46757%num;46818%num;46817%num;46756%num;46755%num;46754%num;46753%num;46752%num;46750%num;46224%num].
Lemma type_certificate : check_type_targets targets (Fuint 1)
 (propagate_node_types nodes (frontier_type_table NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.wires.
Proof.
 unfold frontier_type_facts,NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.wires.
 repeat (apply List.Forall_cons; [apply NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.wire_type; cbn [NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statements.
 { change (List.In st (nodes ++ NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.support_nodes)). apply List.in_or_app. left. exact Member. }
 have Pending:=NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply (checked_type_targets_sound NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.wires nodes targets (Fuint 1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (frontiers choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) nodes (equations choices phase previous inputs states view)).
 - exact type_certificate.
Qed.
Print Assumptions node_type.
Lemma node_type_by_index choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) index :
 index < size targets -> TE.vtyp (nth 0%num targets index) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. intros Bound. apply (node_type choices phase previous inputs states view). exact (nth_list_member VarOrder.T 0%num targets index Bound). Qed.
End DUTFrontendOpcodeTypes.
