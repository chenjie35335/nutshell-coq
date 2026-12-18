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
From NutFixed Require Import CSRPortDecoderFault MemoryDataRequest.
Module CSRPortEventIRQSlices.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortDecoderFault.CSRPortDecoderFault.
Inductive lane:=L0 | L1 | L2 | L3 | L4 | L5 | L6 | L7 | L8 | L9 | L10 | L11.
Definition sink l (p:bool):=if p then match l with L0=>85391%num | L1=>85390%num | L2=>85389%num | L3=>85388%num | L4=>85387%num | L5=>85386%num | L6=>85385%num | L7=>85384%num | L8=>85383%num | L9=>85382%num | L10=>85381%num | L11=>85380%num end else match l with L0=>84005%num | L1=>84004%num | L2=>84003%num | L3=>84002%num | L4=>84001%num | L5=>84000%num | L6=>83999%num | L7=>83998%num | L8=>83997%num | L9=>83996%num | L10=>83995%num | L11=>83994%num end.
Definition at_pos l (p:bool):=if p then match l with L0=>11660 | L1=>11661 | L2=>11662 | L3=>11663 | L4=>11664 | L5=>11665 | L6=>11666 | L7=>11667 | L8=>11668 | L9=>11669 | L10=>11670 | L11=>11671 end else match l with L0=>13207 | L1=>13208 | L2=>13209 | L3=>13210 | L4=>13211 | L5=>13212 | L6=>13213 | L7=>13214 | L8=>13215 | L9=>13216 | L10=>13217 | L11=>13218 end.
Definition index l:=match l with L0=>0 | L1=>1 | L2=>2 | L3=>3 | L4=>4 | L5=>5 | L6=>6 | L7=>7 | L8=>8 | L9=>9 | L10=>10 | L11=>11 end.
Definition hops (p:bool):= (if p then [::10950;13479] else [::12497;13524]) ++ [::15976;102331;101698;93921;23462;22816].
Lemma route p:chain S.table S.base regs 12 (vec p) 76694%num (hops p).
Proof. destruct p;vm_compute;reflexivity. Qed.
Definition line l p:=@Snode VarOrder.T (sink l p) (@Eprim_unop VarOrder.T (Uextr (index l) (index l)) (ref (vec p))).
Lemma loc l p: CheckerWiring.select [::at_pos l p]=[::line l p].
Proof. destruct l,p;vm_compute;reflexivity. Qed.
Lemma bound l p:at_pos l p < size lo_module_0_stmts.
Proof. destruct l,p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma slice_member l p:List.In (line l p) lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) _ [::at_pos l p]).
 - move=> i [<-|[]]. exact (bound l p).
 change (List.In (line l p) (CheckerWiring.select [::at_pos l p])). rewrite loc. by left.
Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma typed p: TE.vtyp (vec p) te=Fuint 12.
Proof.
 have /andP[/andP[X _] _]:=paths p.
 have [T _]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (vec p) (ref (intr p))) ltac:(by left))) Logic.eq_refl.
 cbn [L.type_of_fexpr ref] in T. by rewrite T (wire snap _ _ X).
Qed.
Theorem quiet p l: Store.acc 76694%num s=zeros 12 -> Store.acc (sink l p) s=[::false].
Proof.
 move=> Silent. have M:=slice_member l p. unfold line,ref in M.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ M) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref in V. cbn [L.type_of_fexpr] in V.
 rewrite (typed p) (path_value snap _ _ _ _ (route p)) Silent in V.
 by rewrite V;destruct l.
Qed.
End Snap.
Print Assumptions quiet.
End CSRPortEventIRQSlices.
