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
Module CSRPortPCIBFGoTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::81441%num;81704%num;81785%num;86760%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_9713;lo_module_0_stmt_9715;lo_module_0_stmt_9736;lo_module_0_stmt_9734;lo_module_0_stmt_9735;lo_module_0_stmt_9737;lo_module_0_stmt_9738;lo_module_0_stmt_9739;lo_module_0_stmt_9740;lo_module_0_stmt_9741;lo_module_0_stmt_9742;lo_module_0_stmt_9743;lo_module_0_stmt_9744;lo_module_0_stmt_9745;lo_module_0_stmt_9746;lo_module_0_stmt_9747;lo_module_0_stmt_9748;lo_module_0_stmt_9749;lo_module_0_stmt_9750;lo_module_0_stmt_9751;lo_module_0_stmt_9752;lo_module_0_stmt_9753;lo_module_0_stmt_9754;lo_module_0_stmt_9755;lo_module_0_stmt_9756;lo_module_0_stmt_9757;lo_module_0_stmt_9758;lo_module_0_stmt_9759;lo_module_0_stmt_9760;lo_module_0_stmt_9761;lo_module_0_stmt_9762;lo_module_0_stmt_9763;lo_module_0_stmt_9764;lo_module_0_stmt_9765;lo_module_0_stmt_9766;lo_module_0_stmt_9767;lo_module_0_stmt_9768;lo_module_0_stmt_9769;lo_module_0_stmt_9770;lo_module_0_stmt_9771;lo_module_0_stmt_9772;lo_module_0_stmt_9830;lo_module_0_stmt_9873;lo_module_0_stmt_9912;lo_module_0_stmt_9916;lo_module_0_stmt_9920;lo_module_0_stmt_9929;lo_module_0_stmt_9938;lo_module_0_stmt_9959].
Definition positions : seq nat := [::9713;9715;9736;9734;9735;9737;9738;9739;9740;9741;9742;9743;9744;9745;9746;9747;9748;9749;9750;9751;9752;9753;9754;9755;9756;9757;9758;9759;9760;9761;9762;9763;9764;9765;9766;9767;9768;9769;9770;9771;9772;9830;9873;9912;9916;9920;9929;9938;9959].
Definition required : seq (VarOrder.T * nat) := [::(86829%num,1);(86844%num,1);(86828%num,1);(86843%num,1);(86810%num,1);(86788%num,1);(86787%num,1);(81785%num,1);(81441%num,1);(81704%num,1)].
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
End CSRPortPCIBFGoTypes.
