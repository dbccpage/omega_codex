"""Markup and behavior shared by the Atlas Prose and Math tabs."""

READING_TABS_CSS = """
.reading{max-width:72ch;line-height:1.65;font-size:1.025rem}
.reading h3{font:600 clamp(1.2rem,3.5vw,1.65rem)/1.2 Georgia,serif;margin:1.3em 0 .45em}
.reading p{margin:.55em 0 .9em}
.reading table{width:100%;border-collapse:collapse;table-layout:fixed;font-variant-numeric:tabular-nums}
.reading caption{text-align:left;color:var(--muted);font-size:.9em;margin-bottom:.35em}
.reading td,.reading th{padding:.35em .4em;border-bottom:1px solid var(--line);text-align:center}
.reading thead th{background:#edf1e9;line-height:1.3}
.reading details{margin:1em 0;padding:.6em .75em;border:1px solid var(--line);border-radius:6px}
.reading summary{font-weight:600;cursor:pointer}
.reading .table-toggle{margin:.25em 0 .6em;min-height:2rem;cursor:pointer}
.reading .prediction{margin-top:1.2em;border-left:3px solid var(--accent);padding-left:.8em}
.reading .notation{display:grid;grid-template-columns:auto minmax(0,1fr);gap:.35em .8em}
.reading .notation dd{margin:0}
.reading .condition{padding:.65em .85em;background:#edf1e9;border-left:3px solid var(--accent)}
.reading .formula{overflow-x:auto;padding:.3em 0;font-size:1.08em}
.reading .steps{padding-inline-start:1.5em}
.reading .steps li{margin:.75em 0}
.reading .scope{color:var(--muted)}
.reading .pilot-exports{display:flex;flex-wrap:wrap;gap:.4em 1em;margin:1em 0}
.reading a:focus-visible,.reading summary:focus-visible{outline:2px solid var(--accent);outline-offset:3px}
"""

READING_TABS_JS = r"""
  function readingText(tag, text, className) {
    const el = document.createElement(tag);
    if (text) el.textContent = text;
    if (className) el.className = className;
    return el;
  }

  function readingDisclosure(label, open = false) {
    const details = readingText("details");
    details.open = open;
    details.appendChild(readingText("summary", label));
    return details;
  }

  function recordedStatement(node, open) {
    const detail = readingDisclosure("Recorded statement", open);
    const sentences = typeof Intl.Segmenter === "function"
      ? [...new Intl.Segmenter("en", {granularity: "sentence"}).segment(node.statement)].map(item => item.segment)
      : node.statement.split("\n");
    for (const sentence of sentences) {
      if (sentence.trim()) detail.appendChild(readingText("p", sentence.trim()));
    }
    return detail;
  }

  function readingTable(example) {
    const table = readingText("table");
    table.createCaption().textContent = example.caption;
    const headings = table.createTHead().insertRow();
    for (const heading of example.columns) {
      const th = readingText("th", heading);
      th.scope = "col";
      headings.appendChild(th);
    }
    const body = table.createTBody();
    for (const [label, ...values] of example.rows) {
      const tr = body.insertRow();
      const th = readingText("th", label);
      th.scope = "row";
      tr.appendChild(th);
      for (const value of values) tr.insertCell().textContent = value;
    }
    return table;
  }

  function readingFormula(expression) {
    const ns = "http://www.w3.org/1998/Math/MathML";
    const math = document.createElementNS(ns, "math");
    math.setAttribute("display", "block");
    const row = document.createElementNS(ns, "mrow");
    for (const token of expression.match(/\p{L}[\u2080-\u2089]*|\d+|[^\s]/gu) || []) {
      const part = document.createElementNS(ns, /^\p{L}/u.test(token) ? "mi" : /^\d/.test(token) ? "mn" : "mo");
      part.textContent = token;
      row.appendChild(part);
    }
    math.appendChild(row);
    return math;
  }

  function readingCalculations(lines) {
    const formula = readingText("div", "", "formula");
    for (const line of lines) formula.appendChild(readingFormula(line));
    return formula;
  }

  function renderReadingTab(pane, node, tab, showSources) {
    const article = readingText("article", "", "reading");
    pane.appendChild(article);
    const guide = DATA.reading_guides?.[node.id];
    const prose = tab === "Prose";
    if (guide && prose) {
      const lesson = guide.prose;
      article.append(readingText("h3", lesson.title), readingText("p", lesson.prompt));
      const table = readingTable(lesson.example);
      const column = lesson.example.hide_column;
      if (Number.isInteger(column) && column > 0 && column < table.rows[0].cells.length) {
        const label = lesson.example.columns[column];
        const toggle = readingText("button", "Hide " + label, "table-toggle");
        toggle.type = "button";
        let hidden = false;
        toggle.addEventListener("click", () => {
          hidden = !hidden;
          for (const row of table.rows) row.cells[column].hidden = hidden;
          toggle.textContent = (hidden ? "Show " : "Hide ") + label;
        });
        article.appendChild(toggle);
      }
      article.append(table, readingText("p", lesson.prediction, "prediction"));
      const answer = readingDisclosure("Reveal the answer");
      answer.append(readingText("p", lesson.answer), readingText("p", lesson.takeaway));
      article.append(answer, readingText("p", lesson.scope, "scope"));
    } else if (guide) {
      const lesson = guide.math;
      article.appendChild(readingText("h3", lesson.title));
      if (lesson.lead) article.appendChild(readingText("p", lesson.lead));
      const notation = readingText("dl", "", "notation");
      for (const [symbol, meaning] of lesson.notation) {
        notation.append(readingText("dt", symbol), readingText("dd", meaning));
      }
      article.append(notation, readingText("h3", "The condition"));
      const condition = readingText("div", "", "condition");
      condition.append(readingCalculations(lesson.condition.formula),
                       readingText("p", lesson.condition.explanation));
      const steps = readingText("ol", "", "steps");
      for (const step of lesson.steps) {
        const item = readingText("li");
        item.append(readingText("strong", step.title), readingText("p", step.explanation));
        if (step.calculation?.length) item.appendChild(readingCalculations(step.calculation));
        steps.appendChild(item);
      }
      article.append(condition, readingText("h3", "Work it out"), steps,
                     readingText("p", lesson.scope, "scope"));
    }
    if (node.holds_on.length) {
      const terms = readingDisclosure("Terms");
      const list = readingText("ul");
      for (const term of node.holds_on) list.appendChild(readingText("li", term));
      terms.appendChild(list);
      article.appendChild(terms);
    }
    if (guide) {
      showSources("Sources for this walkthrough", guide.sources, article);
    } else if (!prose) {
      showSources("Formal sources", node.media.lean, article);
    }
    if (!prose && node.reviewed_routes.length) {
      const routes = readingDisclosure("Reviewed routes");
      const routeList = readingText("ul");
      for (const route of node.reviewed_routes) {
        const item = readingText("li");
        item.appendChild(readingText("strong", route.route_id || route.target_id));
        if (route.premise_ids?.length) {
          const premises = readingText("ul");
          for (const id of route.premise_ids) premises.appendChild(readingText("li", id));
          item.appendChild(premises);
        }
        routeList.appendChild(item);
      }
      routes.appendChild(routeList);
      article.appendChild(routes);
    }
    const pilot = (DATA.pilot_pages || []).find(page => page.id === node.id);
    if (prose && pilot) {
      const nav = readingText("nav", "", "pilot-exports");
      nav.setAttribute("aria-label", "Exports for " + node.id);
      for (const [href, label] of [
        [pilot.href, "Read the illustrated derivation"], [pilot.markdown_href, "Markdown"],
        [pilot.json_href, "JSON"], [pilot.bibtex_href, "BibTeX"]
      ]) {
        if (typeof href !== "string" || !href || href.startsWith("//") || /[\x00-\x1f\\:]/.test(href)) continue;
        const link = readingText("a", label);
        link.href = href;
        nav.appendChild(link);
      }
      if (nav.childElementCount) article.appendChild(nav);
    }
    if (node.statement.trim()) article.appendChild(recordedStatement(node, prose && !guide));
    if (prose && !guide) showSources("Prose sources", node.media.prose, article);
  }
"""
