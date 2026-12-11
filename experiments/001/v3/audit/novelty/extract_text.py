import sys, re, html
from html.parser import HTMLParser

class T(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.out = []
        self.skip = 0
        self.in_math = 0
        self.annot = 0
    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in ('script', 'style'):
            self.skip += 1
        if tag == 'math':
            self.in_math += 1
            alt = a.get('alttext')
            if alt is not None:
                self.out.append(' $' + alt + '$ ')
        if tag in ('p', 'div', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'li', 'tr', 'br', 'section', 'table'):
            self.out.append('\n')
        if tag in ('td', 'th'):
            self.out.append(' | ')
    def handle_endtag(self, tag):
        if tag in ('script', 'style'):
            self.skip -= 1
        if tag == 'math':
            self.in_math -= 1
        if tag in ('p', 'div', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'li', 'tr', 'section', 'table'):
            self.out.append('\n')
    def handle_data(self, data):
        if self.skip or self.in_math:
            return
        self.out.append(data)

src = open(sys.argv[1], encoding='utf-8', errors='replace').read()
p = T()
p.feed(src)
txt = ''.join(p.out)
txt = re.sub(r'[ \t]+', ' ', txt)
txt = re.sub(r'\n\s*\n+', '\n\n', txt)
open(sys.argv[2], 'w', encoding='utf-8').write(txt)
print(len(txt))
