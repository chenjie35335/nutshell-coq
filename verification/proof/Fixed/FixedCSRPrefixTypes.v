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
From NutFixed Require Import FixedCSRReadPorts FixedCSRTypePath CheckerSnapshot.
Module FixedCSRPrefixTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Import FixedCSRReadPorts.FixedCSRReadPorts.
Definition link f := match f with | ReadRW=>(43862%num) | ReadRS=>(28539%num) | ReadRC=>(26369%num) | ReadRWI=>(25008%num) | ReadRSI=>(22001%num) | ReadRCI=>(19668%num) | SourceRS=>(28543%num) | SourceRC=>(26373%num) | SourceRSI=>(22006%num) | SourceRCI=>(19674%num) end.
Definition rv32 f := match f with | ReadRW=>(43900%num) | ReadRS=>(29387%num) | ReadRC=>(27217%num) | ReadRWI=>(25046%num) | ReadRSI=>(22850%num) | ReadRCI=>(20518%num) | SourceRS=>(45410%num) | SourceRC=>(46616%num) | SourceRSI=>(47826%num) | SourceRCI=>(49032%num) end.
Definition wide f := match f with | ReadRW=>(43899%num) | ReadRS=>(29386%num) | ReadRC=>(27216%num) | ReadRWI=>(25045%num) | ReadRSI=>(22849%num) | ReadRCI=>(20517%num) | SourceRS=>(45409%num) | SourceRC=>(46615%num) | SourceRSI=>(47825%num) | SourceRCI=>(49031%num) end.
Definition special f := match f with | ReadRW=>(43902%num) | ReadRS=>(29389%num) | ReadRC=>(27219%num) | ReadRWI=>(25048%num) | ReadRSI=>(22852%num) | ReadRCI=>(20520%num) | SourceRS=>(45412%num) | SourceRC=>(46618%num) | SourceRSI=>(47828%num) | SourceRCI=>(49034%num) end.
Definition epc f := match f with | ReadRW=>(43906%num) | ReadRS=>(29393%num) | ReadRC=>(27223%num) | ReadRWI=>(25052%num) | ReadRSI=>(22856%num) | ReadRCI=>(20524%num) | SourceRS=>(45416%num) | SourceRC=>(46622%num) | SourceRSI=>(47832%num) | SourceRCI=>(49038%num) end.
Definition adjust f := match f with | ReadRW=>(43905%num) | ReadRS=>(29392%num) | ReadRC=>(27222%num) | ReadRWI=>(25051%num) | ReadRSI=>(22855%num) | ReadRCI=>(20523%num) | SourceRS=>(45415%num) | SourceRC=>(46621%num) | SourceRSI=>(47831%num) | SourceRCI=>(49037%num) end.
Definition path f := match f with | ReadRW=>[::lo_module_0_stmt_60953;lo_module_0_stmt_60954;lo_module_0_stmt_60955;lo_module_0_stmt_60956;lo_module_0_stmt_60946;lo_module_0_stmt_60947;lo_module_0_stmt_60948;lo_module_0_stmt_60957;lo_module_0_stmt_60958;lo_module_0_stmt_60967;lo_module_0_stmt_60968;lo_module_0_stmt_60969;lo_module_0_stmt_60970;lo_module_0_stmt_60960;lo_module_0_stmt_60961;lo_module_0_stmt_60962;lo_module_0_stmt_60971] | ReadRS=>[::lo_module_0_stmt_76524;lo_module_0_stmt_76525;lo_module_0_stmt_76526;lo_module_0_stmt_76527;lo_module_0_stmt_76517;lo_module_0_stmt_76518;lo_module_0_stmt_76519;lo_module_0_stmt_76528;lo_module_0_stmt_76529;lo_module_0_stmt_76538;lo_module_0_stmt_76539;lo_module_0_stmt_76540;lo_module_0_stmt_76541;lo_module_0_stmt_76531;lo_module_0_stmt_76532;lo_module_0_stmt_76533;lo_module_0_stmt_76542] | ReadRC=>[::lo_module_0_stmt_78515;lo_module_0_stmt_78516;lo_module_0_stmt_78517;lo_module_0_stmt_78518;lo_module_0_stmt_78508;lo_module_0_stmt_78509;lo_module_0_stmt_78510;lo_module_0_stmt_78519;lo_module_0_stmt_78520;lo_module_0_stmt_78529;lo_module_0_stmt_78530;lo_module_0_stmt_78531;lo_module_0_stmt_78532;lo_module_0_stmt_78522;lo_module_0_stmt_78523;lo_module_0_stmt_78524;lo_module_0_stmt_78533] | ReadRWI=>[::lo_module_0_stmt_80507;lo_module_0_stmt_80508;lo_module_0_stmt_80509;lo_module_0_stmt_80510;lo_module_0_stmt_80500;lo_module_0_stmt_80501;lo_module_0_stmt_80502;lo_module_0_stmt_80511;lo_module_0_stmt_80512;lo_module_0_stmt_80521;lo_module_0_stmt_80522;lo_module_0_stmt_80523;lo_module_0_stmt_80524;lo_module_0_stmt_80514;lo_module_0_stmt_80515;lo_module_0_stmt_80516;lo_module_0_stmt_80525] | ReadRSI=>[::lo_module_0_stmt_82524;lo_module_0_stmt_82525;lo_module_0_stmt_82526;lo_module_0_stmt_82527;lo_module_0_stmt_82517;lo_module_0_stmt_82518;lo_module_0_stmt_82519;lo_module_0_stmt_82528;lo_module_0_stmt_82529;lo_module_0_stmt_82538;lo_module_0_stmt_82539;lo_module_0_stmt_82540;lo_module_0_stmt_82541;lo_module_0_stmt_82531;lo_module_0_stmt_82532;lo_module_0_stmt_82533;lo_module_0_stmt_82542] | ReadRCI=>[::lo_module_0_stmt_84509;lo_module_0_stmt_84510;lo_module_0_stmt_84511;lo_module_0_stmt_84512;lo_module_0_stmt_84502;lo_module_0_stmt_84503;lo_module_0_stmt_84504;lo_module_0_stmt_84513;lo_module_0_stmt_84514;lo_module_0_stmt_84523;lo_module_0_stmt_84524;lo_module_0_stmt_84525;lo_module_0_stmt_84526;lo_module_0_stmt_84516;lo_module_0_stmt_84517;lo_module_0_stmt_84518;lo_module_0_stmt_84527] | SourceRS=>[::lo_module_0_stmt_58245;lo_module_0_stmt_58246;lo_module_0_stmt_58247;lo_module_0_stmt_58248;lo_module_0_stmt_58949;lo_module_0_stmt_59412;lo_module_0_stmt_59413;lo_module_0_stmt_59414;lo_module_0_stmt_59415;lo_module_0_stmt_59421;lo_module_0_stmt_59422;lo_module_0_stmt_59423;lo_module_0_stmt_59424;lo_module_0_stmt_59425;lo_module_0_stmt_59426;lo_module_0_stmt_59427;lo_module_0_stmt_59428] | SourceRC=>[::lo_module_0_stmt_57034;lo_module_0_stmt_57035;lo_module_0_stmt_57036;lo_module_0_stmt_57037;lo_module_0_stmt_57738;lo_module_0_stmt_58201;lo_module_0_stmt_58202;lo_module_0_stmt_58203;lo_module_0_stmt_58204;lo_module_0_stmt_58210;lo_module_0_stmt_58211;lo_module_0_stmt_58212;lo_module_0_stmt_58213;lo_module_0_stmt_58214;lo_module_0_stmt_58215;lo_module_0_stmt_58216;lo_module_0_stmt_58217] | SourceRSI=>[::lo_module_0_stmt_55816;lo_module_0_stmt_55817;lo_module_0_stmt_55818;lo_module_0_stmt_55819;lo_module_0_stmt_56520;lo_module_0_stmt_56983;lo_module_0_stmt_56984;lo_module_0_stmt_56985;lo_module_0_stmt_56986;lo_module_0_stmt_56992;lo_module_0_stmt_56993;lo_module_0_stmt_56994;lo_module_0_stmt_56995;lo_module_0_stmt_56996;lo_module_0_stmt_56997;lo_module_0_stmt_56998;lo_module_0_stmt_56999] | SourceRCI=>[::lo_module_0_stmt_54441;lo_module_0_stmt_54442;lo_module_0_stmt_54444;lo_module_0_stmt_54445;lo_module_0_stmt_55309;lo_module_0_stmt_55772;lo_module_0_stmt_55773;lo_module_0_stmt_55774;lo_module_0_stmt_55775;lo_module_0_stmt_55781;lo_module_0_stmt_55782;lo_module_0_stmt_55783;lo_module_0_stmt_55784;lo_module_0_stmt_55785;lo_module_0_stmt_55786;lo_module_0_stmt_55787;lo_module_0_stmt_55788] end.
Definition positions f := match f with | ReadRW=>[::60953;60954;60955;60956;60946;60947;60948;60957;60958;60967;60968;60969;60970;60960;60961;60962;60971] | ReadRS=>[::76524;76525;76526;76527;76517;76518;76519;76528;76529;76538;76539;76540;76541;76531;76532;76533;76542] | ReadRC=>[::78515;78516;78517;78518;78508;78509;78510;78519;78520;78529;78530;78531;78532;78522;78523;78524;78533] | ReadRWI=>[::80507;80508;80509;80510;80500;80501;80502;80511;80512;80521;80522;80523;80524;80514;80515;80516;80525] | ReadRSI=>[::82524;82525;82526;82527;82517;82518;82519;82528;82529;82538;82539;82540;82541;82531;82532;82533;82542] | ReadRCI=>[::84509;84510;84511;84512;84502;84503;84504;84513;84514;84523;84524;84525;84526;84516;84517;84518;84527] | SourceRS=>[::58245;58246;58247;58248;58949;59412;59413;59414;59415;59421;59422;59423;59424;59425;59426;59427;59428] | SourceRC=>[::57034;57035;57036;57037;57738;58201;58202;58203;58204;58210;58211;58212;58213;58214;58215;58216;58217] | SourceRSI=>[::55816;55817;55818;55819;56520;56983;56984;56985;56986;56992;56993;56994;56995;56996;56997;56998;56999] | SourceRCI=>[::54441;54442;54444;54445;55309;55772;55773;55774;55775;55781;55782;55783;55784;55785;55786;55787;55788] end.
Definition seed f := TE.add (mask f) (Fuint 64) (TE.empty _).
Definition required f := [::rv32 f;adjust f].
Lemma valid f :
 let leaves := [::mask f] in
 let ids:=T.outputs leaves (path f) in
 let table:=T.infer (seed f) (path f) in
 T.ready leaves (path f) && all (fun x=>(x \in ids) && (TE.vtyp x table == Fuint 64)) (required f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma locations f : select (positions f) = path f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma bounds f : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.table T.infer T.outputs path positions.
Lemma member f st : List.In st (path f) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations f). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions f)).
 move=> i X. exact (N.all_list_member _ _ _ _ (bounds f) X).
Qed.
Theorem widths {choices phase states state te} (snap:S.snapshot choices phase states state te) f :
 TE.vtyp (mask f) te = Fuint 64 ->
 TE.vtyp (rv32 f) te = Fuint 64 /\ TE.vtyp (adjust f) te = Fuint 64.
Proof.
 move=> W. have [Ready Check]:=andP (valid f).
 have Nodes v e : List.In (@Snode VarOrder.T v e) (path f) -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> M. exact (proj1 (S.nodes snap _ _ (member f _ M))). }
 have Base:T.agrees [::mask f] te (seed f).
 { move=> x [<-|[]]. by rewrite /seed TE.vtyp_add_eq. }
 have Ag:=T.infer_sound te (path f) [::mask f] (seed f) Nodes Ready Base.
 have Equal v : List.In v (required f) -> TE.vtyp v te=Fuint 64.
 { move=> M. have [Av /eqP E]:=andP (N.all_list_member _ _ _ _ Check M).
   by rewrite (Ag v (T.available _ _ Av)) E. }
 split;apply Equal;[by left|right;by left].
Qed.
Print Assumptions widths.
End FixedCSRPrefixTypes.
