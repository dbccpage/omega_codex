import { pinnedSourceLocation } from "./omega_engine_applications/omega_codex_apps/codex_search/atlas/pinned_source_location.mjs";

export const config = {
  matcher: ["/dag/:path*", "/lean4/:path*", "/fm/:path*", "/code/:path*", "/lean-toolchain"],
};

const GITHUB_BLOB_PREFIX = "/dbccpage/omega_codex/blob/";

export function allowGitHubBlob(location) {
  let target;
  try {
    target = new URL(location);
  } catch {
    return null;
  }
  if (target.origin !== "https://github.com" || target.username || target.password || target.port) {
    return null;
  }
  if (!target.pathname.startsWith(GITHUB_BLOB_PREFIX)) return null;
  return target.href;
}

export default function middleware(request) {
  const url = new URL(request.url);
  let repoPath;
  try {
    repoPath = decodeURIComponent(url.pathname.replace(/^\/+/, ""));
  } catch {
    return new Response("Not found", { status: 404 });
  }
  const location = allowGitHubBlob(
    pinnedSourceLocation(process.env.VERCEL_GIT_COMMIT_SHA || "", repoPath),
  );
  if (location === null) {
    return new Response("Not found", { status: 404 });
  }
  return Response.redirect(location, 302);
}
