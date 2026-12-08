import sys, json
def g(d, *ks):
    for k in ks:
        if isinstance(d, dict) and k in d: d = d[k]
        else: return None
    return d
for path in sys.argv[1:]:
    try:
        d = json.load(open(path, encoding='utf-8'))
    except Exception as e:
        print('==', path, 'unreadable', e); continue
    print('==', path.rsplit('/', 1)[-1])
    m = d.get('message') if isinstance(d, dict) else None
    if isinstance(m, dict) and 'items' in m:
        for it in m['items'][:6]:
            print('  item:', (it.get('title') or ['?'])[0][:110], '|', (it.get('container-title') or ['?'])[0][:60], '| vol', it.get('volume'), '| issue', it.get('issue'), '| pages', it.get('page'), '| year', g(it, 'issued', 'date-parts'), '| DOI', it.get('DOI'), '| authors', [a.get('family') for a in it.get('author', [])])
    elif isinstance(m, dict):
        it = m
        print('  ', (it.get('title') or ['?'])[0][:140], '|', (it.get('container-title') or ['?']), '| vol', it.get('volume'), '| issue', it.get('issue'), '| pages', it.get('page'), '| art', it.get('article-number'), '| issued', g(it, 'issued', 'date-parts'), '| published-online', g(it, 'published-online', 'date-parts'), '| DOI', it.get('DOI'), '| type', it.get('type'), '| authors', [(a.get('given'), a.get('family')) for a in it.get('author', [])], '| publisher', it.get('publisher'))
    elif isinstance(d, dict) and 'data' in d:
        dd = d['data']
        dd = dd if isinstance(dd, list) else [dd]
        for x in dd[:4]:
            a = x.get('attributes', {})
            print('  datacite:', [t.get('title') for t in a.get('titles', [])], '| creators', [c.get('name') for c in a.get('creators', [])], '| container', a.get('container'), '| year', a.get('publicationYear'), '| doi', a.get('doi'), '| sizes', a.get('sizes'), '| publisher', a.get('publisher'))
    else:
        print('  (other structure) keys:', list(d.keys())[:10] if isinstance(d, dict) else type(d))
