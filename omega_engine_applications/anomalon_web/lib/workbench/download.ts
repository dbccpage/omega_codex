import { base64ToBlob } from "./zip";

// Hands a base64 ZIP from the engine to the browser as a file download.
export function downloadZip(zipBase64: string, filename: string): void {
  const url = URL.createObjectURL(base64ToBlob(zipBase64, "application/zip"));
  const a = document.createElement("a");
  a.href = url;
  a.download = filename;
  a.rel = "noopener";
  document.body.appendChild(a);
  a.click();
  document.body.removeChild(a);
  setTimeout(() => URL.revokeObjectURL(url), 10_000);
}

export function packageFilename(runId: string): string {
  return `prompt-package-${runId.replace(/[^A-Za-z0-9]/g, "").slice(0, 12) || "run"}.zip`;
}
