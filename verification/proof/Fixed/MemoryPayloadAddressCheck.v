From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoVerification LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerRowsExact
 CheckerWiring CheckerRoutes MemoryDataBypass MemoryDataSizes MemoryLaneReports RFPortJointReportRows MemoryLaneReference.
From NutFixed Require Import MemoryPayloadGate MemoryWidthReference MemoryPayloadAddress MemoryPayloadDecode.
Module MemoryPayloadAddressCheck.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition channel (read:bool):=if read then route_load_addr else route_store_addr.
Definition check read:=target (channel read).
Local Notation selected:=MemoryPayloadAddress.first_hit.
Local Notation bank:=MemoryPayloadAddress.rows.
Lemma channels read:List.In (channel read) routes.
Proof.
 rewrite MemoryDataBypass.MemoryDataBypass.routes_include.
 apply List.in_or_app. right. destruct read;[do 3 right;by left|right;by left].
Qed.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem row read: enabled (check read) choices phase state ->
 exists r,selected (bank read) s=Some r /\ List.In r (bank read) /\
 Store.acc (right_source (channel read)) s=MemoryPayloadAddress.chosen r s.
Proof.
 move=> On.
 have Gate:=MemoryPayloadGate.address snap read ltac:(destruct read;exact On).
 have [a [b [Sel _]]]:=MemoryWidthReference.expected snap read Gate.
 have [Live _]:=MemoryLaneReference.access snap read (number (MemoryWidthReference.check read))
   (MemoryWidthReference.reset read) ltac:(destruct read;exact Gate).
 have [r [Pick [In _]]]:=MemoryPayloadDecode.winner s _ _ _
   (MemoryPayloadDecode.addresses read) Sel.
 have R:=MemoryPayloadAddress.actual snap read r Pick (negbTE Live).
 exists r. split;first exact Pick. split;first exact In. destruct read;exact R.
Qed.
Theorem exact_address read:property (check read) choices phase states <->
 (enabled (check read) choices phase state ->forall r,selected (bank read) s=Some r ->
  C.fit (Fuint 64) (Store.acc (left_source (channel read)) s)=MemoryPayloadAddress.chosen r s).
Proof.
 have In:=channels read.
 have [L R]:=routed_operands snap _ (N.all_list_member _ _ _ _ all_routes_checked In).
 have Row:List.In (check read) rows by rewrite -all_targets /check;apply List.in_map.
 have W:width (check read) = 64 by destruct read.
 have Sizes:=CheckerRowsExact.property_iff snap _ Row
   ltac:(rewrite L fit_uint_low size_low;reflexivity)
   ltac:(rewrite R fit_uint_low size_low;reflexivity).
 rewrite Sizes. split.
 - move=> H On r Sel. have T:=H On.
   have [z [Pick [_ Value]]]:=row read On.
   rewrite Sel in Pick. injection Pick as K. subst z.
   rewrite /check in T,W. by rewrite L R W Value MemoryPayloadAddress.fitted in T.
 move=> H On. have [r [Pick [_ Value]]]:=row read On.
 rewrite /check in W |- *. by rewrite L R W Value MemoryPayloadAddress.fitted (H On r Pick).
Qed.
End Actual.
Print Assumptions exact_address.
End MemoryPayloadAddressCheck.
