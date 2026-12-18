From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
From NutFixed Require Import CSRPortDecoderFault ActualEdgeSnapshot.
Module CSRPortAccessOrigin.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortDecoderFault.CSRPortDecoderFault.
Definition pc (p:bool):=if p then 83857%num else 83812%num.
Definition vm (p:bool):=if p then 83818%num else 83773%num.
Definition hi (p:bool):=if p then 85428%num else 84043%num.
Definition upper (p:bool):=if p then 85426%num else 84041%num.
Definition translated (p:bool):=if p then 85427%num else 84042%num.
Definition direct (p:bool):=if p then 85425%num else 84040%num.
Definition blocked (p:bool):=if p then 85393%num else 84007%num.
Definition ops p:=
 [:: @Snode VarOrder.T (hi p) (@Eprim_unop VarOrder.T (Uextr 38 32) (ref (pc p)));
     @Snode VarOrder.T (upper p) (@Eprim_unop VarOrder.T Uorr (ref (hi p)));
     @Snode VarOrder.T (translated p) (ref (vm p));
     @Snode VarOrder.T (direct p) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (translated p)) (@Econst VarOrder.T (Fuint 1) [::false]));
     @Snode VarOrder.T (blocked p) (@Eprim_binop VarOrder.T Band (ref (upper p)) (ref (direct p)))].
Definition loc (p:bool):=if p then [::11676;11677;11678;11679;11680] else [::13223;13224;13225;13226;13227].
Lemma links p : CheckerWiring.select (loc p)=ops p.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma sizes p : let n:=size lo_module_0_stmts in all (fun i=>i<n) (loc p).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma routes p :
 chain S.table S.base regs 1 (access p) (blocked p) (if p then [::11722] else [::13269]) /\
 chain S.table S.base regs 1 (vm p) 1302%num (if p then [::13478;15975] else [::13523;15975]) /\
 chain S.table S.base regs 12 (intr p) 76694%num
    ((if p then 13479 else 13524)::[::15976;102331;101698;93921;23462;22816]) /\
 check_wire S.table S.base (vm p) 1.
Proof. destruct p;vm_compute;repeat split;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member p st : List.In st (ops p) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(links p). apply (selected_nth_member (@Sskip VarOrder.T) _ (loc p)).
 move=> i M. exact (N.all_list_member _ _ _ _ (sizes p) M).
Qed.
Definition admissible p (s:Store.t):=
 C.fit (Fuint 1) (Store.acc 1302%num s)=[::true] \/ extract 38 32 (Store.acc (pc p) s)=zeros 7.
Definition sources p (s:Store.t):=
 C.fit (Fuint 12) (Store.acc 76694%num s)=zeros 12 /\
 Store.acc (page p) s=[::false] /\ admissible p s.
Section Snap.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma decoded p : admissible p s -> Store.acc (access p) s=[::false].
Proof.
 move=> Good. have [A [B [_ Wire]]]:=routes p.
 have [T0 V0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (hi p) (@Eprim_unop VarOrder.T (Uextr 38 32) (ref (pc p)))) ltac:(by left))) Logic.eq_refl.
 change (Store.acc (hi p) s=C.fit (Fuint 7) (extract 38 32 (Store.acc (pc p) s))) in V0.
 have [T1 V1]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (upper p) (@Eprim_unop VarOrder.T Uorr (ref (hi p)))) ltac:(right;by left))) Logic.eq_refl.
 change (Store.acc (upper p) s=C.fit (Fuint 1) [::foldr orb false (Store.acc (hi p) s)]) in V1.
 have [T2 V2]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (translated p) (ref (vm p))) ltac:(do 2 right;by left))) Logic.eq_refl.
 change (TE.vtyp (translated p) te=TE.vtyp (vm p) te) in T2.
 change (Store.acc (translated p) s=C.fit (TE.vtyp (vm p) te) (Store.acc (vm p) s)) in V2.
 rewrite (wire snap _ _ Wire) in T2 V2.
 rewrite (path_value snap _ _ _ _ B) fitted_twice in V2.
 have [T3 V3]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (direct p) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (translated p)) (@Econst VarOrder.T (Fuint 1) [::false]))) ltac:(do 3 right;by left))) Logic.eq_refl.
 have [_ V4]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (blocked p) (@Eprim_binop VarOrder.T Band (ref (upper p)) (ref (direct p)))) ltac:(do 4 right;by left))) Logic.eq_refl.
 change (TE.vtyp (upper p) te=Fuint 1) in T1. change (TE.vtyp (direct p) te=Fuint 1) in T3.
 unfold ref in V3,V4.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V3.
 rewrite LoExpressionFacts.value_binary !value_ref in V4.
 cbn [LoFirrtl.type_of_fexpr] in V3,V4. rewrite T2 V2 in V3. rewrite T1 T3 V1 V3 in V4.
 rewrite (path_value snap _ _ _ _ A) V4 V0.
 case:Good=>[Enabled|Low].
 - rewrite Enabled. by case:(foldr orb false (C.fit (Fuint 7) (extract 38 32 (Store.acc (pc p) s)))).
 - rewrite Low. have [b Eq]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit (Store.acc 1302%num s).
   rewrite Eq. by destruct b.
Qed.
Lemma clear_origin p : sources p s -> CSRPortDecoderFault.CSRPortDecoderFault.clear p s.
Proof.
 move=> [I0 [Page Access]]. have [_ [_ [Link _]]]:=routes p.
 split;first by rewrite (path_value snap _ _ _ _ Link).
 exact (conj Page (decoded p Access)).
Qed.
End Snap.
Print Assumptions clear_origin.
End CSRPortAccessOrigin.
