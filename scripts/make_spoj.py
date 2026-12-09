#!/usr/bin/env python3
"""Generates startrail_spoj.cpp from startrail.cpp: same solver, SPOJ I/O, n<=64, -1 above 12 edits."""
import itertools
import re
from collections import Counter

SRC, DST, DST_MIN = 'src/startrail.cpp', 'src/startrail_spoj_full.cpp', 'src/startrail_spoj.cpp'
LINE_WIDTH = 200
SOURCE_LIMIT = 50000

HEADER = '''#define getenv(x) ((const char *)0)
#ifndef SPOJ_CAP
#define SPOJ_CAP 12
#endif
namespace MG {'''

MIN_HEADER = '''#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <unordered_map>
#include <chrono>
#include <algorithm>
#include <map>
#define getenv(x) ((const char *)0)
#ifndef SPOJ_CAP
#define SPOJ_CAP 12
#endif
#define PHASE(t)
'''

READER = r'''static char ibuf[1 << 16]; static size_t ipos = 0, ilen = 0;
static int rc() { if (ipos == ilen) { ilen = fread(ibuf, 1, sizeof(ibuf), stdin); ipos = 0; if (!ilen) return -1; } return ibuf[ipos++]; }
static int readInt() { int c = rc(); while (c != -1 && (c < '0' || c > '9')) c = rc(); int x = 0; while (c >= '0' && c <= '9') { x = x * 10 + c - '0'; c = rc(); } return x; }
static void readOracleAll(int &T) { T = readInt(); }
static int readOracleN() {
    int N = readInt();
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { int x = readInt(); grid[i][j] = (i == j) ? 0 : (x ? 1 : -1); }
    return N;
}
'''

MAIN = r'''int main() {
    MG::g_t0 = std::chrono::steady_clock::now();
    int T; readOracleAll(T);
    while (T--) { int N = readOracleN(); printf("%d\n", solveOneGraph(N)); }
    return 0;
}
'''

TOKEN = re.compile(r'''"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|0[xX][0-9a-fA-F]+[uUlL]*|\d+\.?\d*(?:[eE][-+]?\d+)?[uUlLfF]*|\.\d+|[A-Za-z_]\w*|<<=|>>=|::|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||[-+*/%^&|]=|\S''')
IDENT = re.compile(r'[A-Za-z_]\w*')
FUSES = {'++', '--', '&&', '||', '<<', '>>', '==', '<=', '>=', '!=', '+=', '-=', '*=', '/=', '%=', '^=', '&=', '|=',
         '->', '::', '//', '/*', '<:', '<%', '%:'}
KEEP = set('''alignas alignof and asm auto bool break case catch char class const constexpr continue decltype default
delete do double else enum explicit extern false float for friend goto if inline int long mutable namespace new
noexcept not nullptr operator or private protected public register return short signed sizeof static struct switch
template this throw true try typedef typename union unsigned using virtual void volatile while xor main getenv
SPOJ_CAP PHASE std chrono duration duration_cast nanoseconds steady_clock time_point milli now count vector
unordered_map map pair first second sort nth_element swap back begin end find erase clear empty insert pop_back
push_back resize size reserve data printf fprintf stderr stdin stdout fread size_t memcpy memset exit abs log exp
pow sqrt floor ceil FILE min max atoi atol atoll atof strcmp'''.split())


def strip_comments(text):
    """Removes // and /* */ comments, leaving string and character literals intact."""
    out, i, n = [], 0, len(text)
    while i < n:
        c = text[i]
        if c in '"\'':
            j = i + 1
            while text[j] != c:
                j += 2 if text[j] == '\\' else 1
            out.append(text[i:j + 1])
            i = j + 1
        elif text.startswith('//', i):
            while i < n and text[i] != '\n':
                i += 1
        elif text.startswith('/*', i):
            i = text.index('*/', i) + 2
        else:
            out.append(c)
            i += 1
    return ''.join(out)


def patch(text, old, new):
    """Replaces exactly one occurrence, failing loudly if startrail.cpp no longer matches."""
    if text.count(old) != 1:
        raise SystemExit(f'expected one match, found {text.count(old)}: {old[:70]}')
    return text.replace(old, new)


def apply_budget_cap(text):
    """Stops a component once it provably needs more edits than the remaining budget."""
    text = patch(text, 'static int g_capScale = 1;', 'static int g_capScale = 1;\nstatic int g_budgetCap = -1;')
    text = patch(text, 'if (ub < INF && startLB > ub - rootSpent - g_capScale) return ub;',
                 'if (ub < INF && startLB > ub - rootSpent - g_capScale) return ub;\n'
                 '    if (depth == 0 && g_budgetCap >= 0 && (long long)rootSpent + startLB > (long long)g_budgetCap * g_capScale)\n'
                 '        return (g_budgetCap + 1) * g_capScale;')
    text = patch(text, 'if (hi <= lo) hi = lo + 1;',
                 'if (hi <= lo) hi = lo + 1;\n'
                 '        if (depth == 0 && g_budgetCap >= 0) { long long capHi = g_budgetCap - rootSpent / D + 1; if (hi > capHi) hi = capHi; }')
    return patch(text, 'MG::rebuildConflictList();\n        total += MG::solveLoadedInstance(m, 0) / MG::g_capScale;',
                 'MG::rebuildConflictList();\n        MG::g_budgetCap = SPOJ_CAP - total;\n'
                 '        int part = MG::solveLoadedInstance(m, 0);\n'
                 '        total += part / MG::g_capScale;\n'
                 '        if (total > SPOJ_CAP) return -1;')


def apply_spoj_io(text):
    """Swaps the file readers and command-line main for a buffered SPOJ reader and main."""
    block = re.search(r'static void readGrCase.*?(?=namespace MG \{\s*static int solveLoadedInstance\(int m, int depth\);)', text, re.S)
    if not block:
        raise SystemExit('reader block not found')
    text = text[:block.start()] + READER + text[block.end():]
    return text[:text.index('int main(int argc')] + MAIN


def drop_stderr(tokens):
    """Removes every fprintf(stderr, ...) call, leaving its semicolon as an empty statement."""
    out, i = [], 0
    while i < len(tokens):
        if tokens[i:i + 3] == ['fprintf', '(', 'stderr']:
            depth, i = 1, i + 2
            while depth:
                depth += (tokens[i] == '(') - (tokens[i] == ')')
                i += 1
            continue
        out.append(tokens[i])
        i += 1
    return out


def short_names():
    """Yields identifiers from shortest to longest."""
    first = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
    rest = first + '0123456789'
    for length in range(1, 4):
        for tail in itertools.product(rest, repeat=length - 1):
            for head in first:
                yield head + ''.join(tail)


def join_tokens(tokens):
    """Concatenates tokens, keeping a space only where two tokens would otherwise fuse."""
    out, width = [], 0
    for tok in tokens:
        if out:
            a, b = out[-1][-1], tok[0]
            if width >= LINE_WIDTH:
                out.append('\n')
                width = 0
            elif (a.isalnum() or a == '_') and (b.isalnum() or b == '_' or b in '"\''):
                out.append(' ')
            elif a + b in FUSES:
                out.append(' ')
        out.append(tok)
        width += len(tok)
    return ''.join(out)


def minify(text):
    """Returns behaviourally identical source with stderr output, spacing and long names removed."""
    code = [line for line in text.split('\n') if not line.startswith('#')]
    tokens = drop_stderr(TOKEN.findall(' '.join(code)))
    counts = Counter(t for t in tokens if IDENT.fullmatch(t) and t not in KEEP)
    names = (n for n in short_names() if n not in KEEP)
    table = {name: next(names) for name, _ in counts.most_common()}
    return MIN_HEADER + join_tokens([table.get(t, t) for t in tokens]) + '\n'


def generate():
    """Builds the SPOJ source and its minified submission copy, and reports their sizes."""
    text = strip_comments(open(SRC, encoding='utf-8').read().replace('\r\n', '\n'))
    text = patch(text, 'static const int MAXV = 768;', 'static const int MAXV = 65;')
    text = text.replace('namespace MG {', HEADER, 1)
    text = apply_budget_cap(text)
    text = patch(text, '        fprintf(stderr, "component n=%d finalD=%d\\n", m, MG::g_capScale);\n', '')
    text = apply_spoj_io(text)
    text = re.sub(r'[ \t]+\n', '\n', text)
    text = re.sub(r'\n{2,}', '\n', text)
    open(DST, 'w', newline='\n', encoding='utf-8').write(text)
    small = minify(text)
    open(DST_MIN, 'w', newline='\n', encoding='utf-8').write(small)
    size = len(small.encode())
    print(f'{DST_MIN}: {size} bytes (submit this), {DST}: {len(text.encode())} bytes')
    if size > SOURCE_LIMIT:
        raise SystemExit(f'{DST_MIN} exceeds the {SOURCE_LIMIT} byte source limit')


if __name__ == '__main__':
    generate()
