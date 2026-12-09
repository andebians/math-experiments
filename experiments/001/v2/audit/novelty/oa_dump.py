import sys, json
for path in sys.argv[1:]:
    try:
        d = json.load(open(path, encoding='utf-8'))
    except Exception as e:
        print('==', path.rsplit('/', 1)[-1], 'unreadable', str(e)[:60]); continue
    name = path.rsplit('/', 1)[-1]
    if isinstance(d, dict) and 'results' in d:
        print('==', name, '| count', (d.get('meta') or {}).get('count'))
        for w in d['results'][:25]:
            print('   -', w.get('publication_year'), '|', (w.get('title') or w.get('display_name') or '?')[:120], '|', ((w.get('primary_location') or {}).get('source') or {}).get('display_name'), '|', w.get('doi'))
    elif isinstance(d, dict) and 'data' in d:
        print('==', name, '| S2 items', len(d['data']))
        for x in d['data'][:25]:
            p = x.get('citingPaper') or x
            print('   -', p.get('year'), '|', (p.get('title') or '?')[:120], '|', p.get('venue'), '|', (p.get('externalIds') or {}))
    elif isinstance(d, dict):
        print('==', name, '| single |', d.get('publication_year'), '|', (d.get('title') or d.get('display_name') or str(d)[:120]), '| cited_by_count', d.get('cited_by_count'), '|', d.get('doi'))
    else:
        print('==', name, type(d))
