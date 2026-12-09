import sys, re, html
s = open(sys.argv[1], encoding='utf-8', errors='replace').read()
m = re.search(r'Showing[^<]*results[^<]*', s)
print('HEADER:', html.unescape(m.group(0)).strip() if m else 'no "Showing" header')
if 'Sorry, your query' in s or 'no results' in s.lower():
    mm = re.search(r'Sorry, your query[^<]*', s)
    print('NOTE:', mm.group(0) if mm else 'no results text present')
items = re.findall(r'<li class="arxiv-result">(.*?)</li>\s*(?=<li class="arxiv-result">|</ol>)', s, re.S)
for it in items:
    aid = re.search(r'arXiv:(\d{4}\.\d{4,5})', it)
    title = re.search(r'<p class="title is-5 mathjax">(.*?)</p>', it, re.S)
    authors = re.search(r'<p class="authors">(.*?)</p>', it, re.S)
    date = re.search(r'Submitted</span>\s*([^;<]*)', it)
    t = re.sub(r'\s+', ' ', html.unescape(re.sub(r'<[^>]+>', '', title.group(1)))).strip() if title else '?'
    a = re.sub(r'\s+', ' ', html.unescape(re.sub(r'<[^>]+>', '', authors.group(1)))).strip() if authors else '?'
    print('-', aid.group(1) if aid else '?', '|', date.group(1).strip() if date else '?', '|', t, '|', a[:120])
