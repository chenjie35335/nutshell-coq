From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot FixedCSRTypePath.
Module CSRPortPCFetchTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::81607%num;81609%num;81613%num;81802%num;82729%num;82731%num;82842%num;82845%num;82959%num;82962%num;83076%num;83079%num;83193%num;83196%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_14146;lo_module_0_stmt_14147;lo_module_0_stmt_14148;lo_module_0_stmt_14149;lo_module_0_stmt_14150;lo_module_0_stmt_14151;lo_module_0_stmt_14152;lo_module_0_stmt_14153;lo_module_0_stmt_13782;lo_module_0_stmt_13787;lo_module_0_stmt_13791;lo_module_0_stmt_13790;lo_module_0_stmt_13789;lo_module_0_stmt_13788;lo_module_0_stmt_13786;lo_module_0_stmt_13785;lo_module_0_stmt_13784;lo_module_0_stmt_13783;lo_module_0_stmt_14306;lo_module_0_stmt_14462;lo_module_0_stmt_13980;lo_module_0_stmt_14307;lo_module_0_stmt_14463;lo_module_0_stmt_13984;lo_module_0_stmt_14345;lo_module_0_stmt_14501;lo_module_0_stmt_13981;lo_module_0_stmt_14346;lo_module_0_stmt_14502;lo_module_0_stmt_13985;lo_module_0_stmt_14384;lo_module_0_stmt_14540;lo_module_0_stmt_13982;lo_module_0_stmt_14385;lo_module_0_stmt_14541;lo_module_0_stmt_13986;lo_module_0_stmt_14423;lo_module_0_stmt_14579;lo_module_0_stmt_13983;lo_module_0_stmt_14424;lo_module_0_stmt_14580;lo_module_0_stmt_13987;lo_module_0_stmt_13775;lo_module_0_stmt_13975].
Definition positions : seq nat := [::14146;14147;14148;14149;14150;14151;14152;14153;13782;13787;13791;13790;13789;13788;13786;13785;13784;13783;14306;14462;13980;14307;14463;13984;14345;14501;13981;14346;14502;13985;14384;14540;13982;14385;14541;13986;14423;14579;13983;14424;14580;13987;13775;13975].
Definition required : seq (VarOrder.T * nat) := [::(83196%num,39);(83193%num,39);(83079%num,39);(83076%num,39);(82962%num,39);(82959%num,39);(82845%num,39);(82842%num,39);(83280%num,39);(83279%num,39);(83556%num,39);(83557%num,39);(83558%num,39);(83553%num,39);(83554%num,39);(83555%num,39);(83768%num,39);(83767%num,39);(81609%num,39);(81607%num,39);(83716%num,39);(83717%num,39);(83718%num,39);(83719%num,39);(83720%num,39);(83721%num,39);(83722%num,39);(83723%num,39);(83195%num,39);(83194%num,39);(83192%num,39);(83191%num,39);(83078%num,39);(83077%num,39);(83075%num,39);(83074%num,39);(82961%num,39);(82960%num,39);(82958%num,39);(82957%num,39);(82844%num,39);(82843%num,39);(82841%num,39);(82840%num,39);(82729%num,2);(82731%num,2);(83564%num,1)].
Lemma locations : select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma no_nodes : all (fun v=>S.lookup v S.table == None) leaves.
Proof. vm_compute. reflexivity. Qed.
Lemma ready : T.ready leaves ss = true.
Proof. vm_compute. reflexivity. Qed.
Lemma verified : let te := T.infer S.base ss in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma available : let ids := T.outputs leaves ss in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp T.infer T.outputs ss leaves positions required.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma widths {choices phase states state te} (snap:S.snapshot choices phase states state te) i w :
 (i,w) \in required -> TE.vtyp i te = Fuint w.
Proof.
 move=> H. have M : List.In (i,w) required.
 { move: H. generalize required. elim=> [|p ps IH] //=. rewrite inE.
   move/orP=> [/eqP ->|H]; [by left|right; exact (IH H)]. }
 have Nodes v e : List.In (@Snode VarOrder.T v e) ss -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> Incl. exact (proj1 (S.nodes snap _ _ (member _ Incl))). }
 have Base : T.agrees leaves te S.base.
 { move=> v H0. exact (S.frame snap v (eqP (N.all_list_member _ _ _ _ no_nodes H0))). }
 have Ag := T.infer_sound te ss leaves S.base Nodes ready Base.
 have Av := N.all_list_member _ _ _ _ available M.
 have Verified := N.all_list_member _ _ _ _ verified M.
 rewrite (Ag i (T.available _ _ Av)). exact (eqP Verified).
Qed.
Print Assumptions widths.
End CSRPortPCFetchTypes.
