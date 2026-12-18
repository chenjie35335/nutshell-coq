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
Module CSRPortIFURouteTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::156%num;162%num;168%num;170%num;187%num;188%num;190%num;204%num;205%num;5709%num;5758%num;5782%num;5783%num;5842%num;5858%num;5859%num;5865%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_96675;lo_module_0_stmt_96665;lo_module_0_stmt_96676;lo_module_0_stmt_96639;lo_module_0_stmt_96640;lo_module_0_stmt_96641;lo_module_0_stmt_96642;lo_module_0_stmt_96643;lo_module_0_stmt_96663;lo_module_0_stmt_96666;lo_module_0_stmt_96674;lo_module_0_stmt_95966;lo_module_0_stmt_95967;lo_module_0_stmt_95968;lo_module_0_stmt_96677;lo_module_0_stmt_96956;lo_module_0_stmt_96650].
Definition positions : seq nat := [::96675;96665;96676;96639;96640;96641;96642;96643;96663;96666;96674;95966;95967;95968;96677;96956;96650].
Definition required : seq (VarOrder.T * nat) := [::(5757%num,1);(5758%num,1);(5859%num,1);(5865%num,1);(5851%num,1);(5846%num,1);(5847%num,1);(5848%num,1);(5849%num,1);(162%num,1);(190%num,1);(5782%num,1);(5783%num,1);(6636%num,1);(6635%num,1);(6018%num,1);(5797%num,1);(156%num,1);(187%num,1);(188%num,1);(204%num,1);(5630%num,1);(5709%num,1);(5860%num,1);(5858%num,1);(5845%num,1);(205%num,1);(170%num,1)].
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
End CSRPortIFURouteTypes.
