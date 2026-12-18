From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoExpressionFacts ParameterizedRFTransitionCone.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutUpdated Require Import CheckerSnapshot CSRExceptionVectorActual CSRExceptionVectorBindings EventPortVector.
Module EventPortEX.
Import EventPortVector.EventPortVector.
Module S:=CheckerSnapshot.CheckerSnapshot.
Module C:=LoCircuit.LoCircuit.
Module V:=ValueFlowCertificates.ValueFlowCertificates.
Module T:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Module B:=CSRExceptionVectorBindings.CSRExceptionVectorBindings.
(* Split the 23 frontier entries of the original CSRExceptionVector
   certificate into sixteen pipeline flags and seven EX-local sources. *)
Record local_flags:=LocalFlags {
 e2:bool; e3:bool; e8:bool; e9:bool; e11:bool; e13:bool; e15:bool}.
Definition fields f e:seq (VarOrder.T*(fgtyp*bits)):=[::
 (76017%num,(Fuint 1,[::b0 f]));
 (76016%num,(Fuint 1,[::b1 f]));
 (76015%num,(Fuint 1,[::b2 f]));
 (76014%num,(Fuint 1,[::b3 f]));
 (76013%num,(Fuint 1,[::b4 f]));
 (76011%num,(Fuint 1,[::b5 f]));
 (76010%num,(Fuint 1,[::b6 f]));
 (76008%num,(Fuint 1,[::b7 f]));
 (76007%num,(Fuint 1,[::b8 f]));
 (76006%num,(Fuint 1,[::b9 f]));
 (76005%num,(Fuint 1,[::b10 f]));
 (76004%num,(Fuint 1,[::b11 f]));
 (76003%num,(Fuint 1,[::b12 f]));
 (76002%num,(Fuint 1,[::b13 f]));
 (76001%num,(Fuint 1,[::b14 f]));
 (76000%num,(Fuint 1,[::b15 f]));
 (78513%num,(Fuint 1,[::e2 e]));
 (78514%num,(Fuint 1,[::e3 e]));
 (78505%num,(Fuint 1,[::e8 e]));
 (78506%num,(Fuint 1,[::e9 e]));
 (78504%num,(Fuint 1,[::e11 e]));
 (78407%num,(Fuint 1,[::e13 e]));
 (78405%num,(Fuint 1,[::e15 e]))].
Definition combined f e:=Mask
 (b0 f) (b1 f) (e2 e || b2 f) (e3 e || b3 f) (b4 f) (b5 f) (b6 f) (b7 f) (e8 e || b8 f) (e9 e || b9 f) (b10 f) (e11 e || b11 f) (b12 f) (e13 e || b13 f) (b14 f) (e15 e || b15 f).
Definition project (r:option (TE.env*Store.t)):=
 match r with
 | Some (table,values)=>Some (TE.find 78454%num table,Store.acc 78454%num values)
 | None=>None end.
Lemma projected r v:project r=Some (Some (Fuint 16),v) ->
 T.check_typed_value_target 78454%num (Fuint 16) v r=true.
Proof.
 case:r=>[[table values]|] //=. case E:(TE.find 78454%num table)=>[ty|] //=.
 by move=> [-> ->];rewrite !eqxx.
Qed.
Lemma symbolic f e : project (V.run_value_flow (fields f e) B.nodes)=
 Some (Some (Fuint 16),vector (combined f e)).
Proof. destruct f,e;vm_compute;reflexivity. Qed.
Theorem vector_value {choices phase states state te} (snap:S.snapshot choices phase states state te) f e:
 V.frontier_facts te (C.current_values state) (fields f e) ->
 TE.vtyp 78454%num te=Fuint 16 /\ Store.acc 78454%num (C.current_values state)=vector (combined f e).
Proof.
 move=> H. exact (T.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ H
 (CSRExceptionVectorActual.CSRExceptionVectorActual.vector_equations snap) (projected _ _ (symbolic f e))).
Qed.
Print Assumptions vector_value.
End EventPortEX.
