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
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedCSRReadPorts FixedCSRWidths CheckerSnapshot.
Module CSRPortTrapXL.
Module S := CheckerSnapshot.CheckerSnapshot.
Module W := FixedCSRWidths.FixedCSRWidths.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Import FixedCSRReadPorts.FixedCSRReadPorts.
Definition rv64 s := extract 63 62 (low 64 (Store.acc 20533%num s))=[::false;true].
Definition misa (f:bool) := if f then 19526%num else 19446%num.
Definition top (f:bool) := if f then 50235%num else 45145%num.
Definition is32 (f:bool) := if f then 19449%num else 19328%num.
Definition is64 (f:bool) := if f then 19455%num else 19334%num.
Definition nodes (f:bool) := if f then [::lo_module_0_stmt_54417;lo_module_0_stmt_54419;lo_module_0_stmt_54418;lo_module_0_stmt_54420;lo_module_0_stmt_54421;lo_module_0_stmt_54422;lo_module_0_stmt_54423] else [::lo_module_0_stmt_59735;lo_module_0_stmt_59737;lo_module_0_stmt_59736;lo_module_0_stmt_59738;lo_module_0_stmt_59739;lo_module_0_stmt_59740;lo_module_0_stmt_59741].
Definition positions (f:bool) := if f then [::54415;54416;54417;54419;54418;54420;54421;54422;54423] else [::59733;59734;59735;59737;59736;59738;59739;59740;59741].
Definition seed f := [::(top f,(Fuint 2,[::false;true]))].
Definition hi x := @Eprim_unop VarOrder.T (Uextr 63 62) (Eref x).
Definition chain f := @Snode VarOrder.T (misa f) (@Eref VarOrder.T 20533%num) ::
 @Snode VarOrder.T (top f) (hi (misa f)) :: nodes f.
Definition is_node (st:C.stmt) := if st is Snode _ _ then true else false.
Lemma valid f :
 all is_node (nodes f) &&
 (V.check_value_target (is32 f) [::false] (V.run_value_flow (seed f) (nodes f)) &&
  V.check_value_target (is64 f) [::true] (V.run_value_flow (seed f) (nodes f))).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma locations f : select (positions f) = chain f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma bounds f : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp positions S.table nodes.
Lemma member f st : List.In st (chain f) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations f). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions f)).
 move=> i X. exact (N.all_list_member _ _ _ _ (bounds f) X).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem actual f : rv64 s ->
 Store.acc (is32 f) s=[::false] /\ Store.acc (is64 f) s=[::true].
Proof.
 move=> Mode. have [K /andP [Narrow Wide]]:=andP (valid f).
 have A:=S.nodes snap _ _ (member f (@Snode VarOrder.T (misa f) (@Eref VarOrder.T 20533%num)) ltac:(by left)).
 have B:=S.nodes snap _ _ (member f (@Snode VarOrder.T (top f) (hi (misa f))) ltac:(right;by left)).
 have [_ Av]:=node_legacy _ _ _ _ _ _ _ A Logic.eq_refl.
 change (Store.acc (misa f) s=C.fit (TE.vtyp 20533%num te) (Store.acc 20533%num s)) in Av.
 rewrite (W.widths snap 20533%num 64 Logic.eq_refl) fit_uint_low in Av.
 have Ty:TE.vtyp (top f) te=Fuint 2:=proj1 B.
 have Val:=slice _ _ _ _ _ _ _ _ B. unfold rv64 in Mode. rewrite Av Mode in Val.
 have Facts:V.frontier_facts te s (seed f).
 { constructor; last constructor. split; [exact Ty|exact Val]. }
 have Eqns:List.Forall (V.actual_node_equation choices phase [::] te s) (nodes f).
 { apply List.Forall_forall. move=> st H. have Tag:=N.all_list_member _ _ _ _ K H.
   have Mem:=member f st ltac:(do 2 right;exact H).
   destruct st;try discriminate. exact (S.nodes snap _ _ Mem). }
 exact (conj (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eqns Narrow)
  (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eqns Wide)).
Qed.
End Runtime.
Print Assumptions actual.
End CSRPortTrapXL.
