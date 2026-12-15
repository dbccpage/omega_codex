"use client";

import { useState } from "react";
import { Chip, CodeBlock, Note } from "./ui";
import { formatBytes, pretty, shortHash } from "@/lib/workbench/format";
import { decodeUtf8, readStoredZip, sha256Hex } from "@/lib/workbench/zip";
import type { CheckResponse, ManifestFile, Run } from "@/lib/workbench/types";

export type Manifest = { schema_version?: string; files?: ManifestFile[]; [k: string]: unknown };
export type PackageSource = {
  manifest: Manifest | null;
  // Fetches (or builds) the ZIP bytes. Null when no package exists yet.
  load: (() => Promise<{ manifest: Manifest | null; bytes: Uint8Array } | null>) | null;
};

type Row = {
  name: string;
  safe: boolean;
  size: number;
  crcOk: boolean | null;
  hash: string | null;
  listed: ManifestFile | null;
  text: string | null;
};

const SHOW_CHARS = 20000;

function hashChip(r: Row, hasManifest: boolean) {
  if (!r.safe) return <Chip tone="bad">unsafe name: not read</Chip>;
  if (r.name === "manifest.json") return <Chip tone="mute">describes the others</Chip>;
  if (!hasManifest) return <Chip tone="mute">no manifest to compare</Chip>;
  if (!r.listed) return <Chip tone="warn">not listed in the manifest</Chip>;
  if (!r.hash) return <Chip tone="mute">hash not computed here</Chip>;
  return r.hash === r.listed.sha256 ? <Chip tone="ok">matches the manifest</Chip> : <Chip tone="bad">differs from the manifest</Chip>;
}

export default function RawFiles({ run, check, pkg }: { run: Run; check: CheckResponse | null; pkg: PackageSource }) {
  const [rows, setRows] = useState<Row[] | null>(null);
  const [manifest, setManifest] = useState<Manifest | null>(null);
  const [problems, setProblems] = useState<string[]>([]);
  const [state, setState] = useState<"idle" | "loading" | "error">("idle");
  const [message, setMessage] = useState("");

  async function read() {
    if (!pkg.load) return;
    setState("loading");
    setMessage("");
    try {
      const got = await pkg.load();
      if (!got) {
        setState("error");
        setMessage("The package could not be read.");
        return;
      }
      const man = got.manifest ?? pkg.manifest;
      const parsed = readStoredZip(got.bytes);
      const out: Row[] = [];
      for (const e of parsed.entries) {
        const listed = man?.files?.find((f) => f.name === e.name) ?? null;
        const hash = e.safe && e.bytes ? await sha256Hex(e.bytes) : null;
        out.push({ name: e.name, safe: e.safe, size: e.size, crcOk: e.crcOk, hash, listed, text: e.safe && e.bytes ? decodeUtf8(e.bytes) : null });
      }
      setRows(out);
      setManifest(man);
      setProblems(parsed.problems);
      setState("idle");
    } catch {
      setState("error");
      setMessage("The package could not be downloaded or read.");
    }
  }

  const man = manifest ?? pkg.manifest;
  return (
    <div className="wb-stack">
      <p className="an-muted">
        These are the files in the ZIP, as the engine wrote them. Hashes identify bytes; they do not establish that a file’s content is true.
      </p>
      {pkg.load ? (
        <div>
          <button type="button" className="an-btn" onClick={read} disabled={state === "loading"}>
            {state === "loading" ? "Reading…" : rows ? "Read the files again" : "Read the files in the ZIP"}
          </button>
        </div>
      ) : (
        <Note>No package has been built for this run yet. Use “Download ZIP” above to build one.</Note>
      )}
      {state === "error" && <p role="alert">{message}</p>}
      {problems.length > 0 && (
        <Note tone="warn">
          <ul className="wb-list">
            {problems.map((p, i) => (
              <li key={i}>{p}</li>
            ))}
          </ul>
        </Note>
      )}
      {rows && (
        <>
          <p className="an-muted wb-small">Sizes and hashes below were recomputed in your browser from the ZIP’s bytes and compared with the manifest.</p>
          <div className="an-scroll">
            <table className="an-table">
              <caption className="an-sr">Files in the package</caption>
              <thead>
                <tr>
                  <th scope="col">File</th>
                  <th scope="col" className="n">Size</th>
                  <th scope="col">ZIP checksum</th>
                  <th scope="col">SHA-256</th>
                  <th scope="col">Manifest</th>
                </tr>
              </thead>
              <tbody>
                {rows.map((r) => (
                  <tr key={r.name}>
                    <th scope="row" className="an-mono">{r.name}</th>
                    <td className="n">{formatBytes(r.size)}</td>
                    <td>{r.crcOk === null ? "—" : r.crcOk ? "ok" : "mismatch"}</td>
                    <td className="an-mono wb-small">{shortHash(r.hash, 16)}…</td>
                    <td>{hashChip(r, !!man?.files)}</td>
                  </tr>
                ))}
              </tbody>
            </table>
          </div>
          {rows
            .filter((r) => r.safe && r.text !== null)
            .map((r) => (
              <details key={r.name} className="wb-file">
                <summary className="an-mono">{r.name}</summary>
                <CodeBlock value={r.text!.length > SHOW_CHARS ? `${r.text!.slice(0, SHOW_CHARS)}\n… (${r.text!.length - SHOW_CHARS} more characters not shown)` : r.text!} copyLabel={r.name} />
              </details>
            ))}
        </>
      )}
      {!rows && man?.files && (
        <div className="an-scroll">
          <table className="an-table">
            <caption className="an-sr">Files the manifest lists</caption>
            <thead>
              <tr>
                <th scope="col">File</th>
                <th scope="col" className="n">Bytes</th>
                <th scope="col">SHA-256 (from the manifest)</th>
              </tr>
            </thead>
            <tbody>
              {man.files.map((f) => (
                <tr key={f.name}>
                  <th scope="row" className="an-mono">{f.name}</th>
                  <td className="n">{f.bytes ?? "—"}</td>
                  <td className="an-mono wb-small">{shortHash(f.sha256, 16)}…</td>
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      )}
      <details className="wb-file">
        <summary>Run record as the browser received it</summary>
        <CodeBlock value={pretty(run)} copyLabel="run record" />
      </details>
      {check && (
        <details className="wb-file">
          <summary>Check record as the browser received it</summary>
          <CodeBlock value={pretty(check)} copyLabel="check record" />
        </details>
      )}
    </div>
  );
}
