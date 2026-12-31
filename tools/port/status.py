"""Count modules that build, fail or are blocked, and rank failures by what they block.

Usage: status.py ERRORS SOURCE_DIR    (ERRORS is the output of errors.py for a full build)
"""
import os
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
share = 100 * sum(size[m] for m in ok) / sum(size.values())
print(f'build {len(ok)} ({share:.0f}% of lines), fail {len(fail)}, blocked {len(blocked)}')
for m in sorted(fail, key=lambda m: -len(downstream([m]))):
    print(f'{len(downstream([m])):6} {m}')
