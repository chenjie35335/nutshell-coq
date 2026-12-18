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
Module CSRPortModeTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::(11535%num);(11536%num);(10395%num);(12591%num);(76658%num);(76599%num);(11524%num)].
Definition positions : seq nat := [::26155;88806;89427;89428;89158;21410;21100;21141;21142;21143;20977;21086;21087;21088;21214;21338;21490;85366;85402;85363;85438;85441;85447;85486;85444;85525;85528;85531;59507;59749;59750;54208;54266;54267;54268;59482;59489;59751;59758;85535;85619;85627;21091;26245;37100;20966;59496].
Definition ss : seq C.stmt := [::lo_module_0_stmt_26155;lo_module_0_stmt_88806;lo_module_0_stmt_89427;lo_module_0_stmt_89428;lo_module_0_stmt_89158;lo_module_0_stmt_21410;lo_module_0_stmt_21100;lo_module_0_stmt_21141;lo_module_0_stmt_21142;lo_module_0_stmt_21143;lo_module_0_stmt_20977;lo_module_0_stmt_21086;lo_module_0_stmt_21087;lo_module_0_stmt_21088;lo_module_0_stmt_21214;lo_module_0_stmt_21338;lo_module_0_stmt_21490;lo_module_0_stmt_85366;lo_module_0_stmt_85402;lo_module_0_stmt_85363;lo_module_0_stmt_85438;lo_module_0_stmt_85441;lo_module_0_stmt_85447;lo_module_0_stmt_85486;lo_module_0_stmt_85444;lo_module_0_stmt_85525;lo_module_0_stmt_85528;lo_module_0_stmt_85531;lo_module_0_stmt_59507;lo_module_0_stmt_59749;lo_module_0_stmt_59750;lo_module_0_stmt_54208;lo_module_0_stmt_54266;lo_module_0_stmt_54267;lo_module_0_stmt_54268;lo_module_0_stmt_59482;lo_module_0_stmt_59489;lo_module_0_stmt_59751;lo_module_0_stmt_59758;lo_module_0_stmt_85535;lo_module_0_stmt_85619;lo_module_0_stmt_85627;lo_module_0_stmt_21091;lo_module_0_stmt_26245;lo_module_0_stmt_37100;lo_module_0_stmt_20966;lo_module_0_stmt_59496].
Definition required : seq (VarOrder.T * nat) := [::((11535%num),2);((11536%num),2);((10395%num),2);((12591%num),2);((76658%num),2);((76599%num),64);((11524%num),64);((19164%num),2);((13501%num),2);((13500%num),2);((12085%num),2);((12084%num),2);((77905%num),2);((78229%num),1);((78228%num),1);((78227%num),1);((78135%num),2);((78238%num),2);((78237%num),2);((78236%num),2);((78134%num),2);((78034%num),2);((77904%num),2);((76657%num),2);((19453%num),1);((19458%num),1);((19457%num),1);((19452%num),1);((19325%num),1);((19332%num),2);((19338%num),2);((19337%num),2);((19331%num),2);((19324%num),2);((19317%num),2);((45133%num),2);((45132%num),2);((45131%num),2);((50422%num),1);((50421%num),1);((50420%num),1);((45357%num),2);((45349%num),2);((45122%num),2);((45123%num),2);((19316%num),2);((19165%num),2);((19154%num),2);((13771%num),2);((78231%num),64);((21061%num),64);((50424%num),64);((78331%num),64);((45339%num),64)].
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
Local Transparent required.
Lemma t11535 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 11535%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t11536 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 11536%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t10395 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 10395%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t12591 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 12591%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76658 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76658%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76599 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76599%num te = Fuint 64.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t11524 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 11524%num te = Fuint 64.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19164 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19164%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t13501 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 13501%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t13500 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 13500%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t12085 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 12085%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t12084 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 12084%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t77905 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 77905%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78229 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78229%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78228 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78228%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78227 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78227%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78135 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78135%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78238 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78238%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78237 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78237%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78236 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78236%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78134 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78134%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78034 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78034%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t77904 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 77904%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76657 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76657%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19453 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19453%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19458 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19458%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19457 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19457%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19452 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19452%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19325 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19325%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19332 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19332%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19338 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19338%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19337 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19337%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19331 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19331%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19324 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19324%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19317 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19317%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t45133 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 45133%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t45132 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 45132%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t45131 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 45131%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t50422 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 50422%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t50421 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 50421%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t50420 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 50420%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t45357 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 45357%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t45349 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 45349%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t45122 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 45122%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t45123 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 45123%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19316 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19316%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19165 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19165%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t19154 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 19154%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t13771 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 13771%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78231 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78231%num te = Fuint 64.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t21061 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 21061%num te = Fuint 64.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t50424 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 50424%num te = Fuint 64.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78331 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78331%num te = Fuint 64.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t45339 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 45339%num te = Fuint 64.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
End CSRPortModeTypes.
