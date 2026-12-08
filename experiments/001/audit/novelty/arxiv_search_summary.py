import sys, re, html
for path in sys.argv[1:]:
    s = open(path, encoding='utf-8', errors='replace').read()
    name = path.rsplit('/', 1)[-1]
    q = None
    m = re.search(r'<title>(.*?)</title>', s, re.S)
    title = re.sub(r'\s+', ' ', html.unescape(m.group(1))).strip() if m else '?'
    m = re.search(r'Query:\s*</?[^>]*>?\s*([^<]*)', s)
    m2 = re.search(r'name="query"[^>]*value="([^"]*)"', s) or re.search(r'value="([^"]*)"[^>]*name="query"', s)
    if m2:
        q = html.unescape(m2.group(1))
    terms = re.findall(r'name="terms-\d+-term"[^>]*value="([^"]*)"', s) + re.findall(r'value="([^"]*)"[^>]*name="terms-\d+-term"', s)
    hdr = re.search(r'Showing[^<]*results[^<]*', s)
    hdr = re.sub(r'\s+', ' ', html.unescape(hdr.group(0))).strip() if hdr else None
    sorry = re.search(r'Sorry, your query[^<]*', s)
    ql = re.search(r'Query: <a[^>]*>(.*?)</a>', s, re.S)
    qdesc = re.sub(r'\s+', ' ', html.unescape(re.sub(r'<[^>]+>', '', ql.group(1)))).strip() if ql else None
    items = re.findall(r'<li class="arxiv-result">(.*?)</li>\s*(?=<li class="arxiv-result">|</ol>)', s, re.S)
    out = []
    for it in items:
        aid = re.search(r'arXiv:(\d{4}\.\d{4,5})', it)
        t = re.search(r'<p class="title is-5 mathjax">(.*?)</p>', it, re.S)
        t = re.sub(r'\s+', ' ', html.unescape(re.sub(r'<[^>]+>', '', t.group(1)))).strip() if t else '?'
        out.append((aid.group(1) if aid else '?') + ' ' + t[:70])
    print('##', name, '| q=', repr(q), '| terms=', [html.unescape(t) for t in terms], '| desc=', repr(qdesc), '|', hdr or (sorry.group(0)[:80] if sorry else 'NO HEADER'), '| size', len(s))
    for o in out[:12]:
        print('    -', o)
    if len(out) > 12:
        print('    ... (%d listed on page)' % len(out))
