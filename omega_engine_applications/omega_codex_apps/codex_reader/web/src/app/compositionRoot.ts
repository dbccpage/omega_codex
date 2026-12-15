import { createReaderUseCases, type ReaderUseCases } from "../application/readerUseCases";
import { BrowserThemeAdapter } from "../infrastructure/browser/themeAdapter";
import { HttpSseChatAdapter } from "../infrastructure/chat/httpSseChatAdapter";
import { HttpDagV2Adapter } from "../infrastructure/dagV2/httpDagV2Adapter";
import {
  LocalPreviewAuthAdapter,
  LocalPreviewCatalogAdapter,
} from "../infrastructure/preview/localPreviewAdapter";
import {
  createCodexSupabaseClient,
  SupabaseAuthAdapter,
  SupabaseCatalogAdapter,
} from "../infrastructure/supabase/supabaseAdapters";

export function buildCompositionRoot(): ReaderUseCases {
  const supabaseUrl = (import.meta.env.VITE_SUPABASE_URL as string | undefined)?.trim();
  const supabaseAnon = (import.meta.env.VITE_SUPABASE_ANON_KEY as string | undefined)?.trim();
  const chatApiUrl = (import.meta.env.VITE_CHAT_API_URL as string | undefined)?.trim() ?? "";
  const preferences = new BrowserThemeAdapter();
  const chat = new HttpSseChatAdapter(chatApiUrl);
  const dagV2 = new HttpDagV2Adapter(chatApiUrl);

  // Fail closed to Supabase whenever Supabase credentials are configured
  if (supabaseUrl && supabaseAnon) {
    const client = createCodexSupabaseClient(supabaseUrl, supabaseAnon);
    const catalog = new SupabaseCatalogAdapter(client);
    return createReaderUseCases({
      auth: new SupabaseAuthAdapter(client),
      preferences,
      catalog,
      blobs: catalog,
      chat,
      dagV2,
    });
  }

  // Local preview mode (for dev & browser verification against exported Git snapshot)
  const preview = new LocalPreviewCatalogAdapter();
  return createReaderUseCases({
    auth: new LocalPreviewAuthAdapter(),
    preferences,
    catalog: preview,
    blobs: preview,
    chat,
    dagV2,
  });
}
