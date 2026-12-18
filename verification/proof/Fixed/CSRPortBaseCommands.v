From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData
 CSRPortOpcode CSRPortDecode CSRPortLegalBits FixedCSRSelect CSRPortAlternate
 CSRPortValueIntent CSRPortDeniedStatus.
Module CSRPortBaseCommands.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortOpcode.CSRPortOpcode CSRPortLegalBits.CSRPortLegalBits CSRPortValueInstructions
 CSRPortDeniedStatus.CSRPortDeniedStatus.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Theorem harmless {choices phase states st te}
 (snap:S.snapshot choices phase states st te) f :
 let y:=C.current_values st in
 opcode (Store.acc 19145%num y)=literal32 f ->
 returns y=None /\ source_41194 y=None.
Proof.
 move=> y Code.
 have Sel:FixedCSRSelect.FixedCSRSelect.active y (mapped f)=true.
 { unfold FixedCSRSelect.FixedCSRSelect.active.
   have E:FixedCSRSelect.FixedCSRSelect.literal32 (mapped f)=literal32 f by destruct f.
   rewrite E. change ((literal32 f==opcode (Store.acc 19145%num y))=true).
   by rewrite Code eqxx. }
 have [A [B [D [E [G [H [I0 [J [K L]]]]]]]]]:=CSRPortAlternate.CSRPortAlternate.closed snap (mapped f) Sel.
 unfold y. split.
 - unfold returns, active. by rewrite K L.
 - unfold source_41194,source_64885,source_64911,source_64937,source_64963,source_64989,source_65015,source_65039,active.
   by rewrite A B D E G H I0 J.
Qed.
Print Assumptions harmless.
End CSRPortBaseCommands.
