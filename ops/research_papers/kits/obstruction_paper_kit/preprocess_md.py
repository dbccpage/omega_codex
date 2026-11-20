#!/usr/bin/env python3
import sys
import re

def lint_markdown(text):
    # Strip trailing whitespace on each line
    lines = [line.rstrip() for line in text.splitlines()]
    # Remove excessive blank lines (more than 2 consecutive blank lines)
    linted_lines = []
    blank_count = 0
    for line in lines:
        if line == '':
            blank_count += 1
            if blank_count <= 1:
                linted_lines.append(line)
        else:
            blank_count = 0
            linted_lines.append(line)
    return '\n'.join(linted_lines) + '\n'

def process_block(match):
    block = match.group(1).strip()
    
    # Text-only blockquotes
    if block.startswith("EPK measures") or \
       block.startswith("EPK is the finite diagnostic calculus") or \
       block.startswith("attach an evaluated") or \
       block.startswith("EPK defects can feed") or \
       block == "ContextualObstruction" or \
       block == "certified authority" or \
       block == "R_epk cannot mint authority." or \
       block.startswith("zero obstruction = authority") or \
       block.startswith("zero obstruction may be") or \
       block.startswith("Did evaluated proposal mass") or \
       block.startswith("Was the representation transport") or \
       block.startswith("an undeclared diagonal trace") or \
       block.startswith("observer-declared diagnostics") or \
       block.startswith("observer-independent proof") or \
       block.startswith("EPK measures evaluated proposal composition.") or \
       block.startswith("ZDR = 1 is a pointwise"):
        return "> " + block.replace("\n", "\n> ")

    if block.startswith("add EPK as layer seven"):
        return "> add EPK as layer seven"
    if block.startswith("Delta_E automatically is"):
        return "> $\\Delta_E$ automatically is a CODA-FOC authority class."
    if block == "local green, global red":
        return "**local green, global red**"

    # Lists with variables -> align*
    if block.startswith("local validators\ncomposition"):
        return "\\[\n\\begin{aligned}\n&\\text{local validators} \\\\\n&\\text{composition boundaries} \\\\\n&\\text{proposal or execution paths} \\\\\n&\\text{global outcomes} \\\\\n&\\text{and no guarantee that local success composes}\n\\end{aligned}\n\\]"
    if block.startswith("CODA-FOC  finite obstruction calculus"):
        lines = block.split('\n')
        inner = " \\\\\n".join(f"\\mathrm{{{line[:5].strip()}}} &\\quad \\text{{{line[5:].strip()}}}" for line in lines)
        return "\\[\n\\begin{aligned}\n" + inner + "\n\\end{aligned}\n\\]"
    if block.startswith("choice of"):
        return "\\[\n\\begin{aligned}\n" + " \\\\\n".join("&\\text{" + line + "}" for line in block.split('\n')) + "\n\\end{aligned}\n\\]"
    if block.startswith("NGD  negative gluing defect rate"):
        lines = block.split('\n')
        res = []
        for line in lines:
            parts = line.split(' ', 1)
            if len(parts) > 1:
                key, val = parts[0], parts[1].strip()
                if key == 'EDM':
                    key = r'\mathrm{EDM}'
                    val = r'\text{mean evaluator defect } \mathbb{E}[\Delta_E]'
                else:
                    key = f"\\mathrm{{{key}}}"
                    val = f"\\text{{{val}}}"
                res.append(f"{key} &\\quad {val}")
            else:
                res.append(f"&\\text{{{line}}}")
        return "\\[\n\\begin{aligned}\n" + " \\\\\n".join(res) + "\n\\end{aligned}\n\\]"
    if block.startswith("faithful cochain comparison"):
        return "\\[\n\\begin{aligned}\n" + " \\\\\n".join("&\\text{" + line + "}" for line in block.split('\n')) + "\n\\end{aligned}\n\\]"
    if block.startswith("source representation\nboundary carrier"):
        return "\\[\n\\begin{aligned}\n" + " \\\\\n".join("&\\text{" + line + "}" for line in block.split('\n')) + "\n\\end{aligned}\n\\]"
    if block.startswith("vertical restriction"):
        return "\\[\n\\begin{aligned}\n" + " \\\\\n".join("&\\text{" + line + "}" for line in block.split('\n')) + "\n\\end{aligned}\n\\]"
    if block.startswith("trace_id\nsource_state"):
        return "\\[\n\\begin{aligned}\n" + " \\\\\n".join("&\\text{" + line.replace('Delta', '$\\Delta$') + "}" if 'Delta' not in line else "&\\Delta_" + line.split('_')[1] for line in block.split('\n')) + "\n\\end{aligned}\n\\]"
    if block.startswith("Any rewrite"):
        return "\\[\n\\begin{aligned}\n" + " \\\\\n".join("&\\text{" + line + "}" for line in block.split('\n')) + "\n\\end{aligned}\n\\]"
    if block.startswith("F_i   functions"):
        lines = block.split('\n')
        inner = " \\\\\n".join(f"{line.split(' ', 1)[0].strip()} &\\quad \\text{{{line.split(' ', 1)[1].strip()}}}" for line in lines)
        return "\\[\n\\begin{aligned}\n" + inner + "\n\\end{aligned}\n\\]"

    # Specific math transformations
    if block.startswith("S_a -> S_b -> S_c"):
        return "\\[\nS_a \\to S_b \\to S_c\n\\]\n\\[\n\\begin{aligned}\n\\gamma_1 &\\quad \\text{local pass} \\\\\n\\gamma_2 &\\quad \\text{local pass} \\\\\n\\gamma_2 \\star \\gamma_1 &\\quad \\text{global fail}\n\\end{aligned}\n\\]"
    if block.startswith("C0 --d0--> C1 --d1--> C2"):
        return "\\[\n" + r"C_0 \xrightarrow{d_0} C_1 \xrightarrow{d_1} C_2" + "\n\\]\n\\[\n" + r"\text{with } d_1 \circ d_0 = 0." + "\n\\]"
    if block.startswith("Q1 = C1 / im(d0)"):
        return "\\[\n\\begin{aligned}\nQ_1 &= C_1 / \\mathrm{im}(d_0) \\\\\nH_1 &= \\ker(d_1) / \\mathrm{im}(d_0) \\\\\n\\Phi_1([x]) &= \\inf_\\alpha \\|x - d_0 \\alpha\\|_{1,w} \\\\\n\\Gamma_2(x) &= \\text{closure / boundary diagnostic}\n\\end{aligned}\n\\]"
    if block.startswith("AuthorityEffect(d) = None"):
        return "\\[\n" + r"\mathrm{AuthorityEffect}(d) = \mathrm{None}" + "\n\\]"
    if block.startswith("NGD  Delta_E = -1\nPGD"):
        return "\\[\n\\begin{aligned}\n\\mathrm{NGD} &\\quad \\Delta_E = -1 \\\\\n\\mathrm{PGD} &\\quad \\Delta_E = 1 \\\\\n\\mathrm{ZDR} &\\quad \\Delta_E = 0\n\\end{aligned}\n\\]"
    if block.startswith("count(NGD) + count(PGD) + count(ZDR)"):
        return "\\[\n\\mathrm{count}(\\mathrm{NGD}) + \\mathrm{count}(\\mathrm{PGD}) + \\mathrm{count}(\\mathrm{ZDR}) = \\text{number of samples}.\n\\]"
    if block.startswith("Authority_S(x)"):
        return "\\[\n\\begin{aligned}\n\\mathrm{Authority}_S(x) &:= \\Sigma(t : T_S). \\\\\n&\\quad (\\Pi_S^\\sharp(x) = \\mathrm{inl}(t) \\text{ and } \\mathrm{IsAuth}_S(t)).\n\\end{aligned}\n\\]"
    if block.startswith("terminalization through Pi_S^sharp"):
        lines = block.split('\n')
        inner = " \\\\\n".join("&\\text{" + line.replace('Pi_S^sharp', r'$\Pi_S^\sharp$').replace('IsAuth_S(t)', r'$\mathrm{IsAuth}_S(t)$') + "}" for line in lines)
        return "\\[\n\\begin{aligned}\n" + inner + "\n\\end{aligned}\n\\]"
    if block.startswith("measure composition"):
        return "\\[\n\\begin{aligned}\n" + " \\\\\n".join("&\\text{" + line + "}" for line in block.split('\n')) + "\n\\end{aligned}\n\\]"

    # Unmatched block: pass through VERBATIM as a code fence. Do NOT blind-
    # substitute. The retired generic path here ran ' and ' -> ' \land ',
    # 'gamma' -> '\gamma', etc. across arbitrary text and wrapped it in \[...\],
    # which silently corrupted any block mixing prose with inline $...$ math
    # (it broke paper 000 and mangled paper 025 mid-build). Now that the kit's
    # pandoc parses \[...\] and $$...$$ as math natively, author display math
    # directly in the paper. An unmatched block renders as a visible code
    # listing -- fail loud and fixable, never silently miswritten.
    # (repl is a callable, so re.sub uses this return value literally; no
    # backreference escaping needed and it is not re-scanned.)
    return "```text\n" + block + "\n```"

def process_file(filepath):
    with open(filepath, "r", encoding="utf-8") as f:
        text = f.read()

    # 1. Math formatting
    text = re.sub(r'```text\n(.*?)\n```', process_block, text, flags=re.DOTALL)
    
    # 2. Markdown linting
    text = lint_markdown(text)

    with open(filepath, "w", encoding="utf-8") as f:
        f.write(text)

if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: preprocess_md.py <file.md>")
        sys.exit(1)
    
    process_file(sys.argv[1])
