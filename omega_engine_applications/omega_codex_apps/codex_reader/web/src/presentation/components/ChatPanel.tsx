import { useEffect, useRef, useState } from "react";
import { Link } from "react-router-dom";
import ReactMarkdown from "react-markdown";
import remarkGfm from "remark-gfm";
import { Loader2, MessageSquare, Send, Sparkles, X } from "lucide-react";
import type { ChatCitation, ChatProviderInfo } from "../../domain/models";
import { useReader } from "../context/ReaderContext";
import { ContextPacketViewer } from "./ContextPacketViewer";

interface UiMessage {
  readonly id: string;
  readonly role: "user" | "assistant";
  readonly content: string;
  readonly thoughts: string[];
  readonly citations: ChatCitation[];
  readonly suggestions: string[];
  readonly providerLabel?: string;
  readonly model?: string;
  readonly isStreaming?: boolean;
  readonly error?: string;
}

export function ChatPanel() {
  const { useCases, chatOpen, setChatOpen, activeClaimId, manifest } = useReader();
  const [providers, setProviders] = useState<readonly ChatProviderInfo[]>([]);
  const [selectedProvider, setSelectedProvider] = useState<string>("auto");
  const [messages, setMessages] = useState<UiMessage[]>([]);
  const [input, setInput] = useState("");
  const [isSending, setIsSending] = useState(false);
  const [showPacketBuilder, setShowPacketBuilder] = useState(false);
  const textareaRef = useRef<HTMLTextAreaElement | null>(null);
  const bottomRef = useRef<HTMLDivElement | null>(null);

  useEffect(() => {
    if (!chatOpen) return;
    let alive = true;
    useCases.chat.listProviders().then((res) => {
      if (!alive) return;
      if (res.ok) setProviders(res.value);
    });
    return () => {
      alive = false;
    };
  }, [chatOpen, useCases.chat]);

  useEffect(() => {
    bottomRef.current?.scrollIntoView({ behavior: "smooth" });
  }, [messages]);

  // Dynamic multiline textarea resizing
  useEffect(() => {
    const el = textareaRef.current;
    if (!el) return;
    el.style.height = "auto";
    el.style.height = `${Math.min(el.scrollHeight, 150)}px`;
  }, [input]);

  async function sendQuery(textOverride?: string) {
    const query = (textOverride ?? input).trim();
    if (!query || isSending) return;
    setInput("");
    setIsSending(true);

    const history = messages.map((m) => ({ role: m.role, content: m.content }));
    const userMsg: UiMessage = {
      id: `u-${Date.now()}`,
      role: "user",
      content: query,
      thoughts: [],
      citations: [],
      suggestions: [],
    };
    const asstId = `a-${Date.now() + 1}`;
    const placeholder: UiMessage = {
      id: asstId,
      role: "assistant",
      content: "",
      thoughts: [],
      citations: [],
      suggestions: [],
      isStreaming: true,
    };
    setMessages((prev) => [...prev, userMsg, placeholder]);

    const res = await useCases.chat.streamQuery({
      query,
      history,
      provider: selectedProvider,
      activeClaimId,
      onChunk: (chunk) => {
        setMessages((prev) =>
          prev.map((m) => {
            if (m.id !== asstId) return m;
            switch (chunk.type) {
              case "META":
                return { ...m, providerLabel: chunk.providerLabel, model: chunk.model };
              case "THOUGHT":
                return { ...m, thoughts: [...m.thoughts, chunk.text] };
              case "CITATION":
                return { ...m, citations: [...m.citations, chunk.citation] };
              case "FINAL_RESPONSE":
                return { ...m, content: m.content + chunk.text };
              case "SUGGESTION":
                return { ...m, suggestions: [...m.suggestions, chunk.text] };
              case "ERROR":
                return { ...m, error: chunk.message, isStreaming: false };
              case "DONE":
                return { ...m, isStreaming: false };
            }
          })
        );
      },
    });

    if (!res.ok) {
      setMessages((prev) =>
        prev.map((m) =>
          m.id === asstId
            ? { ...m, error: res.error.message, isStreaming: false }
            : m
        )
      );
    } else {
      setMessages((prev) =>
        prev.map((m) => (m.id === asstId ? { ...m, isStreaming: false } : m))
      );
    }
    setIsSending(false);
  }

  if (!chatOpen) return null;

  const starterPrompts = [
    "Summarize DER-52 and its recorded terms.",
    "What is open on OWE-05 on rung R1?",
    "Explain what OWE-203 supplies to the floor.",
  ];

  return (
    <aside
      aria-label="Grounded Codex Chat"
      className="fixed right-0 top-0 z-40 flex h-full w-full max-w-md flex-col border-l shadow-2xl transition-all duration-200"
      style={{ backgroundColor: "var(--panel)", borderColor: "var(--border)" }}
    >
      <div
        className="flex items-center justify-between border-b px-4 py-3"
        style={{ borderColor: "var(--border)" }}
      >
        <div className="flex items-center gap-2">
          <MessageSquare className="h-4 w-4" style={{ color: "var(--accent)" }} />
          <div>
            <h2 className="text-sm font-semibold">Codex Snapshot Chat</h2>
            <p className="font-mono-code text-[11px]" style={{ color: "var(--muted)" }}>
              Grounded on {manifest ? manifest.gitRevision.slice(0, 12) : "snapshot"}
              {activeClaimId ? ` · Focus: ${activeClaimId}` : ""}
            </p>
          </div>
        </div>
        <button
          type="button"
          onClick={() => setChatOpen(false)}
          className="codex-btn-ghost p-1.5"
          aria-label="Close chat panel"
        >
          <X className="h-4 w-4" />
        </button>
      </div>

      {/* Provider-agnostic selector */}
      <div
        className="relative z-30 flex items-center justify-between gap-2 border-b px-4 py-2 text-xs"
        style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
      >
        <label htmlFor="chat-provider-select" style={{ color: "var(--muted)" }}>
          Provider
        </label>
        <select
          id="chat-provider-select"
          value={selectedProvider}
          onChange={(e) => setSelectedProvider(e.target.value)}
          className="codex-input min-w-0 flex-1 py-1 text-xs"
        >
          <option value="auto">Auto (best configured)</option>
          {providers.map((p) => (
            <option key={p.id} value={p.id} disabled={!p.available}>
              {p.label} {p.available ? `(${p.defaultModel})` : "(key not set)"}
            </option>
          ))}
        </select>
        <button
          type="button"
          onClick={() => setShowPacketBuilder((v) => !v)}
          className="codex-btn-ghost px-2 py-1 text-[11px]"
        >
          {showPacketBuilder ? "Hide Packet" : "Packet"}
        </button>
      </div>

      {showPacketBuilder && (
        <div className="border-b p-3" style={{ borderColor: "var(--border)" }}>
          <ContextPacketViewer defaultQuestion={activeClaimId ?? "DER-52"} />
        </div>
      )}

      {/* Messages area */}
      <div className="flex-1 space-y-4 overflow-y-auto p-4">
        {messages.length === 0 && (
          <div className="space-y-3">
            <p className="text-xs leading-relaxed" style={{ color: "var(--muted)" }}>
              Ask multi-turn questions about claims, obligations, terms, or Atlas sections.
              Responses stream via SSE with segregated retrieval thoughts, cited DAG IDs, and
              strict status fidelity.
            </p>
            <div className="space-y-2">
              {starterPrompts.map((prompt) => (
                <button
                  key={prompt}
                  type="button"
                  onClick={() => sendQuery(prompt)}
                  className="codex-btn-ghost block w-full text-left text-xs"
                >
                  {prompt}
                </button>
              ))}
            </div>
          </div>
        )}

        {messages.map((m) => (
          <div key={m.id} className="space-y-2">
            {m.role === "user" ? (
              <div className="flex justify-end">
                <div
                  className="max-w-[85%] rounded-xl px-3.5 py-2.5 text-sm text-white"
                  style={{ backgroundColor: "var(--accent)" }}
                >
                  {m.content}
                </div>
              </div>
            ) : (
              <div className="space-y-2">
                {/* Segregated live THOUGHT panel — completely separate from final response bubble */}
                {m.thoughts.length > 0 && (
                  <div
                    className="rounded-lg border px-3 py-2 text-xs"
                    style={{
                      borderColor: "var(--border)",
                      backgroundColor: "var(--panel-subtle)",
                      color: "var(--muted)",
                    }}
                    data-testid="chat-thought-box"
                  >
                    <div className="mb-1 flex items-center gap-1.5 font-medium">
                      {m.isStreaming ? (
                        <Loader2 className="h-3.5 w-3.5 animate-spin" style={{ color: "var(--accent)" }} />
                      ) : (
                        <Sparkles className="h-3.5 w-3.5" style={{ color: "var(--accent)" }} />
                      )}
                      <span>
                        {m.isStreaming
                          ? m.thoughts[m.thoughts.length - 1]
                          : `Retrieval & Reasoning (${m.thoughts.length} steps)`}
                      </span>
                    </div>
                    {!m.isStreaming && (
                      <ul className="list-disc space-y-0.5 pl-4 text-[11px]">
                        {m.thoughts.map((t, i) => (
                          <li key={i}>{t}</li>
                        ))}
                      </ul>
                    )}
                  </div>
                )}

                {/* Final Markdown response bubble */}
                <div
                  className="codex-card p-3.5 text-sm leading-relaxed"
                  data-testid="chat-final-response"
                >
                  {m.providerLabel && (
                    <div
                      className="mb-2 flex items-center justify-between border-b pb-1.5 font-mono-code text-[11px]"
                      style={{ borderColor: "var(--border)", color: "var(--muted)" }}
                    >
                      <span>{m.providerLabel}</span>
                      <span>{m.model}</span>
                    </div>
                  )}
                  {m.error ? (
                    <p style={{ color: "var(--status-open)" }}>{m.error}</p>
                  ) : m.content ? (
                    <div className="space-y-2 [&>h3]:text-sm [&>h3]:font-semibold [&>h4]:text-xs [&>h4]:font-semibold [&>p]:mb-2 [&>ul]:list-disc [&>ul]:pl-5 [&>table]:w-full [&>table]:text-xs [&>table]:border-collapse [&_th]:border [&_th]:px-2 [&_th]:py-1 [&_td]:border [&_td]:px-2 [&_td]:py-1 [&_code]:font-mono-code [&_code]:text-xs">
                      <ReactMarkdown remarkPlugins={[remarkGfm]}>{m.content}</ReactMarkdown>
                    </div>
                  ) : (
                    <div className="flex items-center gap-2 text-xs" style={{ color: "var(--muted)" }}>
                      <Loader2 className="h-3.5 w-3.5 animate-spin" />
                      <span>Streaming grounded response...</span>
                    </div>
                  )}

                  {m.citations.length > 0 && (
                    <div
                      className="mt-3 flex flex-wrap gap-1.5 border-t pt-2.5"
                      style={{ borderColor: "var(--border)" }}
                    >
                      {m.citations.map((c) => (
                        <Link
                          key={c.id}
                          to={`/claims/${encodeURIComponent(c.id)}`}
                          className="rounded-md border px-2 py-0.5 font-mono-code text-[11px] hover:underline"
                          style={{
                            borderColor: "var(--border)",
                            backgroundColor: "var(--panel-subtle)",
                            color: "var(--accent)",
                          }}
                          title={`${c.title} (${c.statusDetail})`}
                        >
                          {c.id}
                        </Link>
                      ))}
                    </div>
                  )}
                </div>

                {/* Clickable follow-up suggestions */}
                {!m.isStreaming && m.suggestions.length > 0 && (
                  <div className="flex flex-wrap gap-1.5">
                    {m.suggestions.map((s) => (
                      <button
                        key={s}
                        type="button"
                        onClick={() => sendQuery(s)}
                        disabled={isSending}
                        className="codex-btn-ghost px-2.5 py-1 text-left text-xs"
                      >
                        {s}
                      </button>
                    ))}
                  </div>
                )}
              </div>
            )}
          </div>
        ))}
        <div ref={bottomRef} />
      </div>

      {/* Multiline dynamically resizing input */}
      <form
        onSubmit={(e) => {
          e.preventDefault();
          sendQuery();
        }}
        className="border-t p-3"
        style={{ borderColor: "var(--border)" }}
      >
        <div className="flex items-end gap-2">
          <textarea
            ref={textareaRef}
            rows={1}
            value={input}
            onChange={(e) => setInput(e.target.value)}
            onKeyDown={(e) => {
              if (e.key === "Enter" && !e.shiftKey) {
                e.preventDefault();
                sendQuery();
              }
            }}
            placeholder="Ask about DER-52, OWE-05, terms, or open obligations... (Shift+Enter for newline)"
            disabled={isSending}
            className="codex-input flex-1 resize-none leading-snug"
            aria-label="Chat query"
          />
          <button
            type="submit"
            disabled={isSending || !input.trim()}
            className="codex-btn-primary flex items-center gap-1.5 px-3 py-2 text-sm"
            aria-label="Send chat message"
          >
            {isSending ? <Loader2 className="h-4 w-4 animate-spin" /> : <Send className="h-4 w-4" />}
          </button>
        </div>
      </form>
    </aside>
  );
}
