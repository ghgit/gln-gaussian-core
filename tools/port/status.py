"""Count modules that build, fail or are blocked, and rank failures by what they block.

Usage: status.py ERRORS SOURCE_DIR [SUMMARY]
Pass the full build's summary row from build.yml to report progress.
Without it, only known failures and their dependents can be counted.
"""
import os
import re
import sys

listing, src = sys.argv[1:3]
fail = {x[7:].strip()[:-5].replace('/', '.') for x in open(listing, encoding='utf-8')
        if x.startswith('######')}
imports, size = {}, {}
for top in ('GaussianModel', 'Results'):
    for folder, _, names in os.walk(os.path.join(src, top)):
        for n in names:
            path = os.path.join(folder, n)
            text = open(path, encoding='utf-8').read().split('\n')
            mod = os.path.relpath(path, src)[:-5].replace(os.sep, '.')
            size[mod] = len(text)
            imports[mod] = [i for x in text if x.startswith('import ') for i in x.split()[1:]]
users = {m: [] for m in imports}
for m in imports:
    for i in imports[m]:
        if i in users:
            users[i].append(m)


def downstream(start):
    seen, queue = set(), list(start)
    while queue:
        for m in users[queue.pop()]:
            if m not in seen:
                seen.add(m)
                queue.append(m)
    return seen


blocked = downstream(fail) - fail
ok = set(imports) - fail - blocked
# An interrupted build can leave unattempted modules outside both sets.
# Cross-check the inferred count against the workflow's .olean count, which
# can include cached files. A short run may have no peak memory sample.
summary = sys.argv[3].strip() if len(sys.argv) > 3 else ''
row = re.fullmatch(r'\| full \| (\d+) \| \d+ \| \d* \| (\d+) \|', summary)
if not row:
    progress = 'unknown (no full build summary)'
elif row[1] not in ('0', '1'):
    progress = f'unknown (build exited {row[1]})'
elif (row[1] == '1') != bool(fail) or int(row[2]) != len(ok):
    progress = 'unknown (summary and diagnostics disagree)'
else:
    share = 100 * sum(size[m] for m in ok) / sum(size.values())
    progress = f'{len(ok)} ({share:.0f}% of lines)'
print(f'build {progress}, fail {len(fail)}, blocked {len(blocked)}')
for m in sorted(fail, key=lambda m: -len(downstream([m]))):
    print(f'{len(downstream([m])):6} {m}')
