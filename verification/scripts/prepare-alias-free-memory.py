#!/usr/bin/env python3
"""Prepare a separate proof-source experiment; never modify the baseline tree."""
import argparse,bisect,hashlib,json,re,shutil
from dataclasses import dataclass
from pathlib import Path

IDENT=r"[A-Za-z_][A-Za-z_0-9']*"
PATH=IDENT+r'(?:\.'+IDENT+r')*'
ALIAS=re.compile(r'(?m)^[ \t]*Module[ \t]+('+IDENT+r')[ \t]*:=[ \t\r\n]*('+PATH+r')[ \t]*\.')
EVENT=re.compile(r'(?m)^[ \t]*(?:Module[ \t]+(?:(?:Type|Import|Export)[ \t]+)?(?P<module>'+IDENT+r')[ \t]*\.|Section[ \t]+(?P<section>'+IDENT+r')[ \t]*\.|End[ \t]+(?P<end>'+IDENT+r')[ \t]*\.)')
REQUIRE=re.compile(r'(?ms)^[ \t]*(?:From[ \t]+(?P<ns>'+PATH+r')[ \t]+)?Require[ \t]+(?P<kind>Import|Export)[ \t]+(?P<body>.*?)\.(?=\s|$)')
IMPORT=re.compile(r'(?ms)^[ \t]*(?P<kind>Import|Export)[ \t]+(?P<body>.*?)\.(?=\s|$)')
REF=re.compile(r'\b'+IDENT+r'(?:\.'+IDENT+r')+')
DECL=re.compile(r'(?m)^[ \t]*(?:(?:Local|Global|Polymorphic|Monomorphic|Program)[ \t]+)*(?P<kind>Lemma|Theorem|Corollary|Proposition|Fact|Remark|Definition|Let|Inductive|CoInductive|Record|Fixpoint|CoFixpoint|Instance|Class)[ \t]+(?P<name>'+IDENT+r')\b')

def sha(data):return hashlib.sha256(data).hexdigest()
def mask(text):
    out=list(text);depth=0;quoted=False;i=0
    while i<len(text):
        if depth:
            if text.startswith('(*',i):out[i:i+2]='  ';depth+=1;i+=2;continue
            if text.startswith('*)',i):out[i:i+2]='  ';depth-=1;i+=2;continue
            if text[i]!='\n':out[i]=' '
            i+=1;continue
        if quoted:
            if text.startswith('""',i):out[i:i+2]='  ';i+=2;continue
            if text[i]=='"':quoted=False
            if text[i]!='\n':out[i]=' '
            i+=1;continue
        if text.startswith('(*',i):out[i:i+2]='  ';depth=1;i+=2;continue
        if text[i]=='"':out[i]=' ';quoted=True
        i+=1
    if depth or quoted:raise ValueError('Unclosed comment/string')
    return ''.join(out)

def protected_segments(text):
    result=[];i=0
    while i<len(text):
        if text.startswith('(*',i):
            start=i;depth=1;i+=2
            while depth:
                if text.startswith('(*',i):depth+=1;i+=2
                elif text.startswith('*)',i):depth-=1;i+=2
                else:i+=1
            result.append(text[start:i])
        elif text[i]=='"':
            start=i;i+=1
            while True:
                if text.startswith('""',i):i+=2
                elif text[i]=='"':i+=1;break
                else:i+=1
            result.append(text[start:i])
        else:i+=1
    return result

@dataclass
class Alias:
    key:str;file:str;scope:tuple;start:int;end:int;name:str;target:str

class File:
    def __init__(self,rel,text):
        self.rel=rel;self.name='NutProof.'+str(Path(rel).with_suffix('')).replace('/','.')
        self.text=text;self.mask=mask(text);self.aliases=[];self.starts=[0];self.scopes=[(self.name,)];self.imports=[];self.exports=[]
        events=[]
        for m in ALIAS.finditer(self.mask):events.append((m.start(),m.end(),'alias',m))
        alias_spans=[(a,b) for a,b,k,m in events]
        for m in EVENT.finditer(self.mask):
            if not any(a<=m.start()<b for a,b in alias_spans):events.append((m.start(),m.end(),'block',m))
        stack=[];scope=(self.name,);self.modules={self.name:-1}
        for start,end,kind,m in sorted(events):
            if kind=='alias':
                self.aliases.append(Alias('.'.join(scope+(m[1],)),self.rel,scope,start,end,m[1],m[2]));continue
            if m['module']:
                stack.append(('module',m['module']));scope=scope+(m['module'],);self.modules['.'.join(scope)]=start
            elif m['section']:stack.append(('section',m['section']))
            else:
                if not stack or stack[-1][1]!=m['end']:raise ValueError((rel,'block mismatch',m.group(0),stack[-3:]))
                k,_=stack.pop()
                if k=='module':scope=scope[:-1]
            self.starts.append(end);self.scopes.append(scope)
        if stack:raise ValueError((rel,'unclosed module/section',stack))
        for m in REQUIRE.finditer(self.mask):
            ns=m['ns'] or '';items=list(re.finditer(PATH,m['body']))
            for item in items:
                raw=item.group();full=raw if raw.startswith('NutProof.') else (ns+'.'+raw if ns else raw)
                if full.startswith('NutProof.'):
                    self.imports.append((m.start(),m.end(),self.scope(m.start()),full,'require'))
                    if m['kind']=='Export':self.exports.append(full)
        for m in IMPORT.finditer(self.mask):
            for item in re.finditer(PATH,m['body']):
                self.imports.append((m.start(),m.end(),self.scope(m.start()),item.group(),'plain'))
    def scope(self,pos):return self.scopes[bisect.bisect_right(self.starts,pos)-1]
    def line(self,pos):return self.text.count('\n',0,pos)+1

class Prepare:
    def __init__(self,files,generic_modules,generic_files):
        self.files={f.rel:f for f in files};self.aliases={a.key:a for f in files for a in f.aliases}
        self.modules={k:(f.rel,p) for f in files for k,p in f.modules.items()};self.generic_modules=generic_modules;self.generic_files=generic_files
        self.memo={};self.resolving=set();self.retained={};self.roots_memo={}
    def roots(self,f,pos):
        key=(f.rel,pos)
        if key in self.roots_memo:return self.roots_memo[key]
        roots=[];scope=f.scope(pos)
        for start,end,owner,raw,kind in f.imports:
            if end>=pos or scope[:len(owner)]!=owner:continue
            if kind=='require':full=raw
            else:
                try:full=self.module_target(raw,f,start)
                except ValueError:full=raw # An unrelated standard-library import is kept verbatim.
            roots.append(full)
            # Require Export only: preserve transitive short-name visibility.
            seen=set();todo=[full]
            while todo:
                name=todo.pop()
                if name in seen:continue
                seen.add(name)
                other=next((x for x in self.files.values() if x.name==name),None)
                if other:
                    for exported in other.exports:roots.append(exported);todo.append(exported)
        ans=list(dict.fromkeys(roots));self.roots_memo[key]=ans;return ans
    def bases(self,f,pos):
        scope=f.scope(pos)
        return ['.'.join(scope[:i]) for i in range(len(scope),0,-1)]+['NutProof','']+self.roots(f,pos)
    def candidates(self,path,f,pos):
        parts=path.split('.');out=[]
        for base in self.bases(f,pos):
            for n in range(len(parts),0,-1):
                key=(base+'.' if base else '')+'.'.join(parts[:n]);a=self.aliases.get(key)
                if not a or (a.file==f.rel and a.start>=pos):continue
                out.append((a,parts[n:]));break
        # A locally declared short alias has lexical priority over imported names.
        local=[(a,tail) for a,tail in out if a.file==f.rel and len(path.split('.'))-len(tail)==1 and f.scope(pos)[:len(a.scope)]==a.scope]
        if local:
            depth=max(len(a.scope) for a,_ in local);return [(a,t) for a,t in local if len(a.scope)==depth]
        return out
    def resolve_alias(self,a):
        if a.key in self.memo:return self.memo[a.key]
        if a.key in self.resolving:raise ValueError(('alias cycle',a.key))
        self.resolving.add(a.key)
        try:target=self.module_target(a.target,self.files[a.file],a.start)
        except ValueError as error:
            self.retained[a.key]=str(error);target=a.key
        self.resolving.remove(a.key);self.memo[a.key]=target;return target
    def expand_absolute(self,path):
        chain=[];seen=set()
        while path not in seen:
            seen.add(path);parts=path.split('.');found=False
            for n in range(len(parts),0,-1):
                key='.'.join(parts[:n]);a=self.aliases.get(key)
                if a is None:continue
                target=self.resolve_alias(a)
                if target==key:return path,chain
                path=target+('.'+'.'.join(parts[n:]) if n<len(parts) else '')
                chain.append(key);found=True;break
            if not found:return path,chain
        raise ValueError(('cyclic expanded module path',path))
    def module_target(self,path,f,pos):
        matches=self.candidates(path,f,pos)
        if matches:
            choices={self.expand_absolute(self.resolve_alias(a)+('.'+'.'.join(tail) if tail else ''))[0] for a,tail in matches}
            if len(choices)!=1:
                for a,_ in matches:self.retained[a.key]='Ambiguous alias-target context; kept for review'
                raise ValueError(('ambiguous alias target',f.rel,f.line(pos),path,sorted(choices)))
            return next(iter(choices))
        for base in self.bases(f,pos):
            full=(base+'.' if base else '')+path
            if full in self.modules:
                owner,start=self.modules[full]
                if owner!=f.rel or start<pos:return full
        head,*tail=path.split('.')
        if head in self.generic_files:return self.generic_files[head]+('.'+'.'.join(tail) if tail else '')
        choices=self.generic_modules.get(head,set())
        if len(choices)==1:return next(iter(choices))+('.'+'.'.join(tail) if tail else '')
        raise ValueError(('unresolved external module target',path))
    def reference(self,path,f,pos):
        matches=self.candidates(path,f,pos)
        if not matches:return path,[]
        choices={}
        for a,tail in matches:
            full,extra=self.expand_absolute(self.resolve_alias(a)+('.'+'.'.join(tail) if tail else ''))
            choices.setdefault(full,[]).extend([a.key]+extra)
        if len(choices)!=1:
            for a,_ in matches:self.retained[a.key]='Ambiguous reference context; kept for review'
            return path,[]
        full,chain=next(iter(choices.items()))
        # An actual locally defined (non-alias) module must not be shadowed by an import rewrite.
        first=path.split('.')[0];scope=f.scope(pos)
        for depth in range(len(scope),0,-1):
            key='.'.join(scope[:depth]+(first,))
            if key in self.modules:
                owner,start=self.modules[key]
                if owner==f.rel and start<pos and not all(a.startswith(key+'.') for a in chain):
                    for a,_ in matches:self.retained[a.key]='Non-alias lexical module shadow; kept for review'
                    return path,[]
        return full,chain
    def transform(self,f):
        patches=[];changes=[]
        for a in f.aliases:
            self.resolve_alias(a)
            if a.key not in self.retained:patches.append((a.start,a.end,''))
        removed=[(a.start,a.end) for a in f.aliases]
        for a in f.aliases:
            if a.key in self.retained and self.resolve_alias(a)!=a.key:
                m=ALIAS.match(f.mask,a.start)
                if m and m[2]!=self.resolve_alias(a):patches.append((m.start(2),m.end(2),self.resolve_alias(a)))
        for m in REF.finditer(f.mask):
            if any(a<=m.start()<b for a,b in removed):continue
            new,chain=self.reference(m.group(),f,m.start())
            if new!=m.group():patches.append((m.start(),m.end(),new));changes.append({'line':f.line(m.start()),'before':m.group(),'after':new,'alias_chain':chain})
        seen_import_commands=set()
        for start,end,scope,raw,kind in f.imports:
            if kind!='plain' or (start,end) in seen_import_commands:continue
            seen_import_commands.add((start,end))
            command=f.mask[start:end]
            for m in re.finditer(PATH,command):
                if m.group() in ('Import','Export'):continue
                pos=start+m.start()
                if '.' in m.group():continue # dotted paths already handled above
                new,chain=self.reference(m.group(),f,pos)
                if new!=m.group():patches.append((pos,start+m.end(),new));changes.append({'line':f.line(pos),'before':m.group(),'after':new,'alias_chain':chain,'command':'Import/Export'})
        patches.sort();last=-1
        for a,b,_ in patches:
            if a<last:raise ValueError(('overlapping rewrite',f.rel,a,last))
            last=b
        def apply(text,offset=0):
            out=[];cursor=offset;limit=offset+len(text)
            for a,b,new in patches:
                if a<offset or b>limit:continue
                out.extend((f.text[cursor:a],new));cursor=b
            out.append(f.text[cursor:limit]);return ''.join(out)
        after=apply(f.text);new_file=File(f.rel,after)
        def decls(x):
            rows={}
            for m in DECL.finditer(x.mask):
                end=re.compile(r'\.(?=\s|$)').search(x.mask,m.start())
                if not end:raise ValueError(('unterminated declaration',x.rel,m['name']))
                stop=end.end();key='.'.join(x.scope(m.start())+(m['name'],))
                base=key;rank=1
                while key in rows:rank+=1;key=base+'#'+str(rank)
                rows[key]=(m.start(),stop,m['kind'])
            return rows
        before_decls=decls(f);after_decls=decls(new_file)
        if before_decls.keys()!=after_decls.keys():raise ValueError(('changed declaration names',f.rel))
        public=[]
        for key,(a,b,kind) in before_decls.items():
            c,d,_=after_decls[key];expanded=apply(f.text[a:b],a);actual=after[c:d]
            if expanded!=actual:raise ValueError(('declaration alias expansion mismatch',key))
            public.append({'name':key,'kind':kind,'before_statement_sha256':sha(f.text[a:b].encode()),'expanded_before_statement_sha256':sha(expanded.encode()),'after_statement_sha256':sha(actual.encode()),'syntactic_alias_expansion_equal':True})
        return after,{'source':f.rel,'before_sha256':sha(f.text.encode()),'after_sha256':sha(after.encode()),'aliases':[{'path':a.key,'line':f.line(a.start),'target':a.target,'resolved_target':self.resolve_alias(a),'removed':a.key not in self.retained,'retained_reason':self.retained.get(a.key)} for a in f.aliases],'references':changes,'declarations':public,'comments_and_strings_rewritten':False}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--baseline-root',type=Path,required=True);ap.add_argument('--manifest',type=Path,required=True);ap.add_argument('--output-root',type=Path,required=True);ap.add_argument('--report',type=Path,required=True);args=ap.parse_args()
    baseline=args.baseline_root.resolve();out=args.output_root.resolve();manifest=json.loads(args.manifest.read_text())
    if out.exists():raise RuntimeError('Output already exists; choose a new isolated directory')
    rows=manifest['artifacts'];files=[];generic_files={};generic_modules={}
    for row in rows:
        path=Path(row['source']);path=path if path.is_absolute() else baseline/path
        vo=Path(row['vo']);vo=vo if vo.is_absolute() else baseline/vo
        if sha(path.read_bytes())!=row['source_sha256'] or sha(vo.read_bytes())!=row['vo_sha256']:raise RuntimeError('Baseline source/vo changed: '+str(path))
        rel=path.relative_to(baseline)
        if rel.parts[0]=='proof':files.append(File(str(Path(*rel.parts[1:])),path.read_text()))
        else:
            if str(rel).startswith('firrtl2coq/src/'):root='firrtl'
            elif str(rel).startswith('firrtl2coq/lib/simplssrlib/'):root='simplssrlib'
            elif str(rel).startswith('firrtl2coq/lib/nbits/'):root='nbits'
            else:continue
            stem=path.stem;generic_files[stem]=root+'.'+stem
            # Only top-level declared module names are needed as external short targets.
            code=mask(path.read_text())
            for m in re.finditer(r'(?m)^Module\s+(?:(?:Type|Import|Export)\s+)?('+IDENT+r')\b',code):
                generic_modules.setdefault(m[1],set()).add(root+'.'+stem+'.'+m[1])
    prep=Prepare(files,generic_modules,generic_files)
    for a in prep.aliases.values():prep.resolve_alias(a)
    # Resolve all ordinary reference contexts before deciding which aliases to remove.
    for f in files:
        for m in REF.finditer(f.mask):
            if any(a.start<=m.start()<a.end for a in f.aliases):continue
            prep.reference(m.group(),f,m.start())
    for f in files:
        for start,end,scope,raw,kind in f.imports:
            if kind=='plain':prep.reference(raw,f,start)
    transformed=[]
    for f in files:
        after,info=prep.transform(f)
        protected=protected_segments(f.text)
        if protected!=protected_segments(after):raise ValueError(('protected comment/string changed',f.rel))
        info['protected_segment_count']=len(protected)
        info['protected_segments_sha256']=sha(json.dumps(protected).encode())
        if f.text==after:
            info['byte_identical_declaration_count']=len(info['declarations']);info['declarations']=[]
        transformed.append((f,after,info))
    out.mkdir(parents=True);(out/'proof').mkdir();(out/'firrtl2coq').symlink_to(baseline/'firrtl2coq',target_is_directory=True)
    for f,after,info in transformed:
        p=out/'proof'/f.rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(after)
    report={'protected_comments_strings_byte_identical_for_every_file':True,'status':'isolated_source_prepared_not_compiled','baseline_root':str(baseline),'output_root':str(out),'baseline_manifest':str(args.manifest.resolve()),'source_count':len(files),'removed_aliases':sum(sum(a['removed'] for a in info['aliases']) for _,_,info in transformed),'retained_aliases':prep.retained,'claim':'Ordinary Module aliases only; scope-aware reference expansion leaves strings/comments and genuine Module declarations unchanged. Per-declaration text equivalence after explicit alias expansion is recorded; this is not a cross-version kernel type-equivalence theorem or migration approval.','files':[info for _,_,info in transformed],'baseline_artifacts':rows}
    args.report.parent.mkdir(parents=True,exist_ok=True);args.report.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:report[k] for k in ['status','source_count','removed_aliases','retained_aliases']}))
if __name__=='__main__':main()
