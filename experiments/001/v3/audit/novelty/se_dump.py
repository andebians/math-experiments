import sys, json, re, html, datetime
def clean(b):
    b = re.sub(r'<[^>]+>', '', b)
    return html.unescape(b)
for path in sys.argv[1:]:
    d = json.load(open(path, encoding='utf-8'))
    print('=====', path, 'quota_remaining', d.get('quota_remaining'), 'error', d.get('error_message'))
    for it in d.get('items', []):
        print('--- item ---')
        for k in ['question_id', 'answer_id', 'title', 'link', 'score', 'is_accepted', 'tags', 'view_count', 'answer_count']:
            if k in it: print(k, ':', it[k])
        for k in ['creation_date', 'last_activity_date', 'last_edit_date']:
            if k in it: print(k, ':', datetime.datetime.fromtimestamp(it[k], datetime.timezone.utc).isoformat())
        o = it.get('owner', {})
        print('owner :', o.get('display_name'), o.get('user_id'), o.get('link'))
        if 'body' in it:
            print('BODY:')
            print(clean(it['body']))
