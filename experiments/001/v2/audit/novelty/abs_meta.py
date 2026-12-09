import sys, re, html
for path in sys.argv[1:]:
    s = open(path, encoding='utf-8', errors='replace').read()
    print('=====', path)
    for name in ['citation_title', 'citation_author', 'citation_date', 'citation_online_date', 'citation_arxiv_id', 'citation_abstract', 'citation_doi', 'citation_journal_title']:
        for m in re.finditer(r'<meta name="%s" content="([^"]*)"' % name, s):
            print(name, ':', html.unescape(m.group(1)))
    m = re.search(r'<h1 class="title mathjax">(.*?)</h1>', s, re.S)
    if m: print('H1 title:', re.sub(r'<[^>]+>', '', m.group(1)).strip())
    m = re.search(r'<div class="submission-history">(.*?)</div>', s, re.S)
    if m:
        t = re.sub(r'<[^>]+>', ' ', m.group(1))
        print('HISTORY:', re.sub(r'\s+', ' ', html.unescape(t)))
    for cls in ['tablecell comments mathjax', 'tablecell jref', 'tablecell doi', 'tablecell subjects', 'tablecell msc-classes']:
        for m in re.finditer(r'<td class="%s">(.*?)</td>' % re.escape(cls), s, re.S):
            print(cls, ':', re.sub(r'\s+', ' ', html.unescape(re.sub(r'<[^>]+>', ' ', m.group(1)))))
