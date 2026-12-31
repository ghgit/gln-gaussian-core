"""List declarations whose text differs between two source trees, apart from proofs.

Usage: compare_decls.py ORIGINAL_DIR PORT_DIR
A theorem, lemma or example is compared up to its first top-level `:=`, `|` or `where`
(its statement); everything else is compared whole. This is a text comparison: it shows
what a person should read, and can't tell whether two texts mean the same.
"""
import difflib
import os
import re
import sys

KINDS = r'theorem|lemma|example|def|abbrev|structure|class|instance|inductive|opaque|axiom'
HEAD = re.compile(rf'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|scoped|local|noncomputable|unsafe|partial|nonrec)\s+)*({KINDS})\b')
CONTEXT = re.compile(r'^(variable|open|namespace|section|end|universe|include|omit|set_option|attribute|local|scoped|notation|infix|macro|syntax|import|noncomputable section|mutual)\b')
OPEN, CLOSE = '([{⟨⦃', ')]}⟩⦄'


def statement(text):
    depth = 0
    for i, c in enumerate(text):
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif depth == 0 and (text.startswith(':=', i) or re.match(r'\n\s*\| ', text[i:i + 12])
                             or re.match(r'\swhere\b', text[i:i + 7])):
            return text[:i]
    return text


def blocks(path):
    """[(kind, compared text)] for each command that starts in column 0."""
    out, cur = [], []
    for line in open(path, encoding='utf-8').read().split('\n'):
        if line.startswith('/- Modified from constantterm/gln'):
            continue
        if line and not line[0].isspace() and (HEAD.match(line) or CONTEXT.match(line)) and cur:
            out.append('\n'.join(cur))
            cur = []
        cur.append(line)
    out.append('\n'.join(cur))
    result = []
    for text in out:
        m = HEAD.match(text)
        kind = m[1] if m else 'context'
        if kind in ('theorem', 'lemma', 'example'):
            text = statement(text)
        result.append((kind, ' '.join(text.split())))
    return result


old, new = sys.argv[1:3]
files = differ = decls = 0
for top in ('GaussianModel', 'Results'):
    names = [sorted(os.path.relpath(os.path.join(d, n), r) for d, _, ns in os.walk(os.path.join(r, top)) for n in ns)
             for r in (old, new)]
    if names[0] != names[1]:
        sys.exit(f'different file lists under {top}')
    for name in names[0]:
        a, b = (blocks(os.path.join(r, name)) for r in (old, new))
        files += 1
        decls += sum(k != 'context' for k, _ in b)
        for op, i, j, k, l in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
            if op != 'equal':
                differ += 1
                print(f'## {name}')
                for sign, part in (('-', a[i:j]), ('+', b[k:l])):
                    for kind, text in part:
                        print(f'  {sign} {text}')
print(f'{files} files, {decls} declarations, {differ} differences')
