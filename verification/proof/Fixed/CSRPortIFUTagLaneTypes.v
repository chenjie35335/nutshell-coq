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
Module CSRPortIFUTagLaneTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::81543%num;81613%num;81802%num;82729%num;82731%num;82746%num;82863%num;82980%num;83097%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_13947;lo_module_0_stmt_14278;lo_module_0_stmt_14279;lo_module_0_stmt_14280;lo_module_0_stmt_14281;lo_module_0_stmt_13951;lo_module_0_stmt_13950;lo_module_0_stmt_13949;lo_module_0_stmt_13948;lo_module_0_stmt_14339;lo_module_0_stmt_14495;lo_module_0_stmt_14112;lo_module_0_stmt_14378;lo_module_0_stmt_14534;lo_module_0_stmt_14113;lo_module_0_stmt_14417;lo_module_0_stmt_14573;lo_module_0_stmt_14114;lo_module_0_stmt_14456;lo_module_0_stmt_14612;lo_module_0_stmt_14115;lo_module_0_stmt_13775;lo_module_0_stmt_13975].
Definition positions : seq nat := [::13947;14278;14279;14280;14281;13951;13950;13949;13948;14339;14495;14112;14378;14534;14113;14417;14573;14114;14456;14612;14115;13775;13975].
Definition required : seq (VarOrder.T * nat) := [::(81543%num,4);(83735%num,4);(83247%num,4);(83457%num,4);(83458%num,4);(83459%num,4);(83588%num,4);(83589%num,4);(83590%num,4);(83591%num,4);(83097%num,4);(83096%num,4);(83095%num,4);(82980%num,4);(82979%num,4);(82978%num,4);(82863%num,4);(82862%num,4);(82861%num,4);(82746%num,4);(82745%num,4);(82744%num,4);(82729%num,2);(82731%num,2);(83564%num,1)].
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
End CSRPortIFUTagLaneTypes.
