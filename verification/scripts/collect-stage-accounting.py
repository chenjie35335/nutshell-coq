#!/usr/bin/env python3
"""Read-only session-tree usage audit; never copies conversation contents."""
import argparse, datetime, hashlib, json, sqlite3
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--root-thread',required=True);p.add_argument('--codex-root',default='/home/chensj/.codex');p.add_argument('--report',required=True);a=p.parse_args()
base=Path(a.codex_root);db=sqlite3.connect('file:'+str(base/'state_5.sqlite')+'?mode=ro',uri=True)
edges=db.execute('select parent_thread_id,child_thread_id from thread_spawn_edges').fetchall();ids={a.root_thread}
while True:
 more={c for parent,c in edges if parent in ids}-ids
 if not more:break
 ids.update(more)
keys=['input_tokens','cached_input_tokens','cache_write_input_tokens','output_tokens','reasoning_output_tokens','total_tokens'];rows=[]
for tid in sorted(ids):
 row=db.execute('select rollout_path,created_at,updated_at,tokens_used,agent_path from threads where id=?',(tid,)).fetchone()
 if row is None:rows.append({'thread_id':tid,'status':'missing_database_row'});continue
 path,created,updated,dbtokens,agent=row;last=None;count=0;drops=0;previous=None
 try:
  with open(path) as stream:
   for line in stream:
    if 'token_count' not in line:continue
    try:x=json.loads(line)
    except json.JSONDecodeError:continue
    payload=x.get('payload',{})
    if x.get('type')!='event_msg' or payload.get('type')!='token_count':continue
    usage=(payload.get('info') or {}).get('total_token_usage')
    if usage is None:continue
    if previous is not None and usage.get('total_tokens',0)<previous:drops+=1
    previous=usage.get('total_tokens',0);last={k:usage.get(k,0) for k in keys};last_fields=sorted(usage);stamp=x.get('timestamp');count+=1
  rows.append({'thread_id':tid,'agent_path':agent,'created_at_unix':created,'updated_at_unix':updated,'database_tokens_used':dbtokens,'status':'observed' if last else 'no_usage_event','latest_usage_timestamp':stamp if last else None,'usage_event_count':count,'cumulative_counter_decreases':drops,'reported_usage_fields':last_fields if last else [],'usage':last})
 except OSError as e:rows.append({'thread_id':tid,'status':'unreadable_rollout','error':type(e).__name__})
total={k:sum((r.get('usage') or {}).get(k,0) for r in rows) for k in keys};root=Path(__file__).resolve().parents[2]
def lines(path):
 with path.open('rb') as f:return sum(1 for _ in f)
files=[root/'verification/NutCore.v'];generated=[{'path':str(f.relative_to(root)),'physical_lines':lines(f),'sha256':hashlib.sha256(f.read_bytes()).hexdigest()} for f in files]
proof=list((root/'verification/proof').glob('*.v'));out={'snapshot_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'root_thread':a.root_thread,'scope':'Root thread and recursive database spawn descendants; latest cumulative token counters per thread, not sum of cumulative events. Cache read is a subset of input, not added twice.','usage_total':total,'uncached_input_tokens':total['input_tokens']-total['cached_input_tokens'],'thread_count':len(ids),'observed_thread_count':sum(r['status']=='observed' for r in rows),'threads':rows,'generated_primary_files':generated,'proof_directory':{'source_file_count':len(proof),'physical_lines':sum(lines(f) for f in proof),'note':'Includes extracted model and unvalidated development sources; not a count of certified proof lines.'},'limitations':['Live snapshot excludes usage recorded after collection.','Cumulative counter decreases and missing rollouts must be reviewed before claiming complete accounting.','Database ancestry is the attribution boundary; unrelated sessions are excluded.']}
observed=[r for r in rows if r.get('usage') is not None]
out['usage_field_reporting']={k:{'reported_threads':sum(k in r.get('reported_usage_fields',[]) for r in observed),'observed_threads':len(observed),'all_threads_reported':len(observed)==len(ids) and all(k in r.get('reported_usage_fields',[]) for r in observed)} for k in keys}
# A missing cache-write counter is unknown, not evidence of zero writes.
if not out['usage_field_reporting']['cache_write_input_tokens']['all_threads_reported']:
 out['cache_write_observed_sum']=total['cache_write_input_tokens']
 total['cache_write_input_tokens']=None
out['limitations'].append('Null cache-write usage means the session logs do not report that counter completely; it must not be interpreted as zero.')
root_row=next((r for r in rows if r['thread_id']==a.root_thread),{})
started=root_row.get('created_at_unix')
out['noncached_input_plus_output_tokens']=out['uncached_input_tokens']+total['output_tokens']
out['usage_interpretation']={'input_includes_cached_input':True,'reasoning_is_subset_of_output':True,'billing_estimate':False}
out['proof_time']={'root_thread_created_at_unix':started,'root_thread_wall_elapsed_seconds':datetime.datetime.now(datetime.timezone.utc).timestamp()-started if started is not None else None,'definition':'Elapsed wall time since root thread creation, including waits and idle periods; not CPU time or a sum of parallel compiler times.'}
Path(a.report).write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n');print(json.dumps({k:out[k] for k in ['snapshot_utc','usage_total','thread_count','observed_thread_count','generated_primary_files']}))
