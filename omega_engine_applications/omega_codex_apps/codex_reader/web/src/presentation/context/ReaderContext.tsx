import { createContext, useContext } from "react";
import type { AuthSession, SnapshotManifest, ThemeMode } from "../../domain/models";
import type { ReaderUseCases } from "../../application/readerUseCases";

export interface ReaderContextValue {
  readonly useCases: ReaderUseCases;
  readonly theme: ThemeMode;
  readonly setTheme: (t: ThemeMode) => void;
  readonly session: AuthSession | null;
  readonly setSession: (s: AuthSession | null) => void;
  readonly manifest: SnapshotManifest | null;
  readonly chatOpen: boolean;
  readonly setChatOpen: (open: boolean) => void;
  readonly activeClaimId: string | undefined;
  readonly setActiveClaimId: (id: string | undefined) => void;
}

export const ReaderContext = createContext<ReaderContextValue | null>(null);

export function useReader(): ReaderContextValue {
  const ctx = useContext(ReaderContext);
  if (!ctx) throw new Error("useReader must be used within ReaderContext.Provider");
  return ctx;
}
