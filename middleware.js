import { pinnedSourceLocation } from "./apps/codex_search/atlas/pinned_source_location.mjs";

export const config = {
  matcher: ["/dag/:path*", "/lean4/:path*", "/lean-toolchain"],
};

export default function middleware(request) {
  const url = new URL(request.url);
  let repoPath;
  try {
    repoPath = decodeURIComponent(url.pathname.replace(/^\/+/, ""));
  } catch {
    return new Response("Not found", { status: 404 });
  }
  const location = pinnedSourceLocation(process.env.VERCEL_GIT_COMMIT_SHA || "", repoPath);
  if (!location) return new Response("Not found", { status: 404 });
  return Response.redirect(location, 302);
}
