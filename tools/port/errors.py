"""List Lean errors from an Actions log next to the source lines they point at.

Usage: errors.py LOG SOURCE_DIR    (LOG is the output of `gh run view RUN --log`)
`>|` marks the exact line. SOURCE_DIR must be the commit that was built.
"""
import collections
import re
import sys

log, src = sys.argv[1:3]
lines = [re.sub(r'^\ufeff?\S+Z ', '', x.rstrip('\n').split('\t')[-1])
         for x in open(log, encoding='utf-8', errors='replace')]
found, cur = collections.OrderedDict(), None
for x in lines:
    m = re.match(r'error: ((?:GaussianModel|Results)\S+?\.lean):(\d+):(\d+): (.*)', x)
    if m:
        cur = [int(m[2]), int(m[3]), m[4]]
        found.setdefault(m[1], []).append(cur)
    elif re.match(r'(warning|info|trace|error|[✖⚠✔ℹ]|##|Some required)', x):
        cur = None
    elif cur is not None and len(cur) < 60:
        cur.append(x)
for name, errors in found.items():
    text = open(f'{src}/{name}', encoding='utf-8').read().split('\n')
    print('######', name)
    print('   opens:', ' ; '.join(x for x in text if x.startswith('open'))[:200])
    last = -9
    for e in errors:
        first = max(0, e[0] - 5) if e[0] - last > 4 else e[0] - 1
        last = e[0]
        print(f'-- {e[0]}:{e[1]}', e[2][:260])
        for i, x in enumerate(text[first:e[0] + 1], first + 1):
            print(('  >|' if i == e[0] else '   |') + x[:260])
        msg = [x for x in e[3:] if x.strip() and not x.startswith(('Hint', 'Note'))]
        goal = [i for i, x in enumerate(msg) if x.startswith('⊢')]
        if goal:
            msg = msg[:6] + msg[goal[0]:goal[0] + 5]
        for x in msg[:13]:
            print('     ' + x[:210])
print(len(found), 'files')
