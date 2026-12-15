import { useState } from "react";
import { useLocation } from "react-router-dom";
import { Lock } from "lucide-react";
import { isPublicReadOnlyRoute } from "../../domain/v2Policies";
import { useReader } from "../context/ReaderContext";

export function AuthGate({ children }: { readonly children: React.ReactNode }) {
  const { useCases, session, setSession } = useReader();
  const location = useLocation();
  const [email, setEmail] = useState(
    useCases.auth.mode === "local_preview" ? "reviewer@omega-codex.local" : ""
  );
  const [password, setPassword] = useState(
    useCases.auth.mode === "local_preview" ? "local-preview" : ""
  );
  const [loading, setLoading] = useState(false);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);

  const isPublicReadOnly = isPublicReadOnlyRoute(location.pathname, location.search);

  if (session || isPublicReadOnly) return <>{children}</>;

  async function handleSubmit(e: React.FormEvent) {
    e.preventDefault();
    setLoading(true);
    setErrorMsg(null);
    const res = await useCases.auth.signInWithPassword(email, password);
    setLoading(false);
    if (!res.ok) {
      setErrorMsg(res.error.message);
      return;
    }
    setSession(res.value);
  }

  return (
    <div className="flex min-h-screen items-center justify-center px-4">
      <div className="codex-card w-full max-w-md p-7 shadow-lg">
        <div className="mb-5 flex items-center gap-3">
          <div
            className="flex h-10 w-10 items-center justify-center rounded-lg"
            style={{ backgroundColor: "var(--accent-soft)", color: "var(--accent)" }}
          >
            <Lock className="h-5 w-5" />
          </div>
          <div>
            <h1 className="font-display text-2xl font-semibold">Omega Codex Reader</h1>
            <p className="text-xs" style={{ color: "var(--muted)" }}>
              Private invite-only snapshot catalog
            </p>
          </div>
        </div>

        {useCases.auth.mode === "local_preview" && (
          <div
            className="mb-4 rounded-lg border px-3 py-2 text-xs"
            style={{
              borderColor: "var(--border)",
              backgroundColor: "var(--panel-subtle)",
              color: "var(--muted)",
            }}
          >
            Local snapshot preview mode active (Supabase env keys not set). Sign in with the
            pre-filled reviewer credentials to verify the closed-door flow against committed Git
            edition <code className="font-mono-code">e742ac52d0a4</code>.
          </div>
        )}

        <form onSubmit={handleSubmit} className="space-y-4">
          <div>
            <label htmlFor="auth-email" className="mb-1 block text-xs font-medium" style={{ color: "var(--muted)" }}>
              Email
            </label>
            <input
              id="auth-email"
              type="email"
              required
              value={email}
              onChange={(e) => setEmail(e.target.value)}
              className="codex-input w-full"
            />
          </div>
          <div>
            <label htmlFor="auth-password" className="mb-1 block text-xs font-medium" style={{ color: "var(--muted)" }}>
              Password
            </label>
            <input
              id="auth-password"
              type="password"
              required
              value={password}
              onChange={(e) => setPassword(e.target.value)}
              className="codex-input w-full"
            />
          </div>
          {errorMsg && (
            <p className="text-xs" style={{ color: "var(--status-open)" }}>
              {errorMsg}
            </p>
          )}
          <button
            type="submit"
            disabled={loading}
            className="codex-btn-primary w-full py-2.5 text-sm"
          >
            {loading ? "Signing in..." : "Sign in"}
          </button>
        </form>
      </div>
    </div>
  );
}
