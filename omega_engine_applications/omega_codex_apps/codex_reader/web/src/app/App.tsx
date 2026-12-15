import { useEffect, useMemo, useState } from "react";
import { BrowserRouter, Navigate, Route, Routes } from "react-router-dom";
import type { AuthSession, SnapshotManifest, ThemeMode } from "../domain/models";
import { buildCompositionRoot } from "./compositionRoot";
import { ReaderContext } from "../presentation/context/ReaderContext";
import { AuthGate } from "../presentation/layout/AuthGate";
import { AppShell } from "../presentation/layout/AppShell";
import { HomeQueuePage } from "../presentation/pages/HomeQueuePage";
import { ExplorePage } from "../presentation/pages/ExplorePage";
import { GapsPage } from "../presentation/pages/GapsPage";
import { StudioPaperPage } from "../presentation/pages/StudioPaperPage";
import { StudioIngestPage } from "../presentation/pages/StudioIngestPage";
import { GenerativeUiPage } from "../presentation/pages/GenerativeUiPage";
import { ClaimPage } from "../presentation/pages/ClaimPage";
import { ObligationsPage } from "../presentation/pages/ObligationsPage";
import { SearchPage } from "../presentation/pages/SearchPage";
import { FilesPage } from "../presentation/pages/FilesPage";
import { SourcePage } from "../presentation/pages/SourcePage";
import { RungPage } from "../presentation/pages/RungPage";
import { WallPage } from "../presentation/pages/WallPage";
import { AtlasPage } from "../presentation/pages/AtlasPage";
import { TfqmPage } from "../presentation/pages/TfqmPage";
import { ChangelogPage } from "../presentation/pages/ChangelogPage";
import { ProvenancePage } from "../presentation/pages/ProvenancePage";

export function App() {
  const useCases = useMemo(() => buildCompositionRoot(), []);
  const [theme, setThemeState] = useState<ThemeMode>(() => useCases.preferences.getTheme());
  const [session, setSession] = useState<AuthSession | null>(null);
  const [authChecked, setAuthChecked] = useState(false);
  const [manifest, setManifest] = useState<SnapshotManifest | null>(null);
  const [chatOpen, setChatOpen] = useState(false);
  const [activeClaimId, setActiveClaimId] = useState<string | undefined>(undefined);

  useEffect(() => {
    useCases.preferences.setTheme(theme);
  }, [theme, useCases.preferences]);

  useEffect(() => {
    let alive = true;
    useCases.auth.getSession().then((res) => {
      if (!alive) return;
      if (res.ok) setSession(res.value);
      setAuthChecked(true);
    });
    return () => {
      alive = false;
    };
  }, [useCases.auth]);

  useEffect(() => {
    if (!session) return;
    let alive = true;
    useCases.getManifest().then((res) => {
      if (alive && res.ok) setManifest(res.value);
    });
    return () => {
      alive = false;
    };
  }, [session, useCases]);

  const setTheme = (next: ThemeMode) => {
    setThemeState(next);
    useCases.preferences.setTheme(next);
  };

  if (!authChecked) {
    return (
      <div className="flex min-h-screen items-center justify-center text-sm" style={{ color: "var(--muted)" }}>
        Opening Omega Codex Reader...
      </div>
    );
  }

  return (
    <ReaderContext.Provider
      value={{
        useCases,
        theme,
        setTheme,
        session,
        setSession,
        manifest,
        chatOpen,
        setChatOpen,
        activeClaimId,
        setActiveClaimId,
      }}
    >
      <BrowserRouter>
        <AuthGate>
          <Routes>
            <Route path="/generative_ui" element={<GenerativeUiPage />} />
            <Route element={<AppShell />}>
              <Route path="/" element={<HomeQueuePage />} />
              <Route path="/explore" element={<ExplorePage />} />
              <Route path="/gaps" element={<GapsPage />} />
              <Route path="/studio/paper" element={<StudioPaperPage />} />
              <Route path="/studio/ingest" element={<StudioIngestPage />} />
              <Route path="/claims/:id" element={<ClaimPage />} />
              <Route path="/claims/:id/obligations" element={<ObligationsPage />} />
              <Route path="/search" element={<SearchPage />} />
              <Route path="/files" element={<FilesPage />} />
              <Route path="/source" element={<SourcePage />} />
              <Route path="/read" element={<RungPage />} />
              <Route path="/read/:rung" element={<RungPage />} />
              <Route path="/wall" element={<WallPage />} />
              <Route path="/atlas" element={<AtlasPage />} />
              <Route path="/tfqm" element={<TfqmPage />} />
              <Route path="/changelog" element={<ChangelogPage />} />
              <Route path="/provenance" element={<ProvenancePage />} />
              <Route path="*" element={<Navigate to="/" replace />} />
            </Route>
          </Routes>
        </AuthGate>
      </BrowserRouter>
    </ReaderContext.Provider>
  );
}
