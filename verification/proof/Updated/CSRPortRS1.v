From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortZeroRead DUTAdd64Cone RFPortReference.
Module CSRPortRS1.
Import CheckerRows.CheckerRows CSRPortZeroRead.CSRPortZeroRead RFPortReference.ReferenceLayout
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition matched_label r x := ~~ is_zero (L.ebinop_op (Bcomp Beq) (Fuint (size (label r))) (Fuint 5)
 (zext (size (label r)-size (label r)) (label r)) x).
Fixpoint pick xs x : option VarOrder.T :=
 if xs is r::tail then if matched_label r x then Some (input r) else pick tail x
 else if x==zeros 5 then Some 19286%num else None.
Definition route_check e := (pick selectors (from_nat 5 (index e)) == Some (hold e)) &&
 chain S.table S.base CheckerWiring.regs 64 (hold e) (state_reg e) [::26440-index e;91010+index e].
Lemma checked : all route_check lanes.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Local Notation operand := (Store.acc 26367%num s).
Lemma select_value v :
 pick selectors operand=Some v ->
 Store.acc 30773%num s = C.fit (Fuint 64) (Store.acc v s).
Proof.
 have Src:=widths snap 19286%num 64 Logic.eq_refl.
 have Idx:=widths snap 26367%num 5 Logic.eq_refl.
 have loop xs : (forall st,List.In st (circuit xs) -> List.In st lo_module_0_stmts) ->
    all (fun r=> ((input r,64) \in required) && misses r) xs ->
    TE.vtyp (top xs) te = Fuint 64 /\
    (pick xs operand=Some v -> Store.acc (top xs) s = C.fit (Fuint 64) (Store.acc v s)).
 { elim:xs=>[|r tail IH] Members Good.
   - have [Ty [word [Eval Eq]]]:=S.nodes snap _ _ (Members (@Snode VarOrder.T 73762%num base) ltac:(by left)).
     cbn [L.type_of_fexpr base ref] in Ty,Eq. rewrite Src in Ty,Eq.
     split;first exact Ty. cbn [pick top]. case Index:(operand==zeros 5); last discriminate.
     move=> Pick. have Z:=eqP Index. rewrite -(Some_inj Pick).
     cbn [F.formal_value F.formal_value_at L.type_of_fexpr base ref choose] in Eval.
     rewrite Z Idx in Eval. change (Some (Store.acc 19286%num s)=Some word) in Eval.
     by rewrite Eq -(Some_inj Eval).
   - have /andP[/andP[Known _] Rest]:=Good.
     have [T Z]:=IH ltac:(move=>st M;apply Members;right;exact M) Rest.
     have W:=widths snap (input r) 64 Known.
     have [Ty E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (Members
       (@Snode VarOrder.T (dest r) (select_row r tail)) ltac:(by left))) Logic.eq_refl.
     unfold select_row,choose,ref in E. rewrite value_mux value_binary !value_ref value_literal in E.
     cbn [L.type_of_fexpr select_row ref] in Ty,E. rewrite T W in Ty,E.
     rewrite Idx in E. split;first exact Ty.
     cbn [pick top]. case M:(matched_label r operand).
     + unfold matched_label in M. rewrite M Nat.max_id subnn zext0 in E.
       move=> H. rewrite -(Some_inj H). exact E.
     + unfold matched_label in M. rewrite M Nat.max_id subnn zext0 in E.
       move=> H. rewrite (Z H) in E.
       change (Store.acc (dest r) s = C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc v s))) in E.
       by rewrite fitted_twice in E. }
 exact (proj2 (loop selectors incl valid)).
Qed.
Theorem read e : List.In e lanes -> operand=from_nat 5 (index e) ->
 Store.acc 30773%num s=low 64 (Store.acc (state_reg e) s).
Proof.
 move=> Member Index. have /andP[/eqP Eq Link]:=N.all_list_member _ _ _ _ checked Member.
 have H:=select_value (hold e) ltac:(by rewrite Index).
 by rewrite H (path_value snap _ _ _ _ Link) fitted_twice dut_fit_uint_low.
Qed.
End Runtime.
Print Assumptions read.
End CSRPortRS1.
