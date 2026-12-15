import { createClient } from "@supabase/supabase-js";
import type {
  AtlasPassage,
  AtlasSectionItem,
  AuthSession,
  ChangelogItem,
  ClaimCardDetail,
  ClaimMapLink,
  ClaimSummary,
  EdgeRecord,
  EvidenceRecord,
  ObligationCheckResult,
  ObligationCheckRow,
  OpenObligationItem,
  PlaceGroup,
  ProvenanceItem,
  ReadingStepItem,
  RungInfo,
  RungMicroStepItem,
  SearchHit,
  SnapshotManifest,
  SourceBlobView,
  StatusCategory,
  TfqmBundle,
  TrackedFileItem,
  WallAssetItem,
} from "../../domain/models";
import type { AuthPort, CatalogQueryPort, SourceBlobPort } from "../../domain/ports";
import { err, ok, type AppError, type Result } from "../../domain/result";

export function createCodexSupabaseClient(url: string, anonKey: string) {
  return createClient(url, anonKey, {
    db: { schema: "codex_reader" },
    auth: { persistSession: true, autoRefreshToken: true },
  });
}

export type CodexSupabaseClient = ReturnType<typeof createCodexSupabaseClient>;

export class SupabaseAuthAdapter implements AuthPort {
  readonly mode = "supabase" as const;
  private readonly client: CodexSupabaseClient;

  constructor(client: CodexSupabaseClient) {
    this.client = client;
  }

  async getSession(): Promise<Result<AuthSession | null, AppError>> {
    const { data, error } = await this.client.auth.getSession();
    if (error) return err({ code: "BACKEND_ERROR", message: error.message });
    if (!data.session?.user) return ok(null);
    return ok({
      userId: data.session.user.id,
      email: data.session.user.email ?? "",
      mode: "supabase",
    });
  }

  async signInWithPassword(
    email: string,
    password: string
  ): Promise<Result<AuthSession, AppError>> {
    const { data, error } = await this.client.auth.signInWithPassword({ email, password });
    if (error || !data.user) {
      return err({
        code: "UNAUTHENTICATED",
        message: error?.message ?? "Sign-in failed.",
      });
    }
    return ok({
      userId: data.user.id,
      email: data.user.email ?? email,
      mode: "supabase",
    });
  }

  async signOut(): Promise<Result<void, AppError>> {
    const { error } = await this.client.auth.signOut();
    if (error) return err({ code: "BACKEND_ERROR", message: error.message });
    return ok(undefined);
  }
}

export class SupabaseCatalogAdapter implements CatalogQueryPort, SourceBlobPort {
  private readonly client: CodexSupabaseClient;
  private snapshotIdCache: number | null = null;

  constructor(client: CodexSupabaseClient) {
    this.client = client;
  }

  private async resolveSnapshotId(): Promise<number> {
    if (this.snapshotIdCache !== null) return this.snapshotIdCache;
    const { data, error } = await this.client
      .from("published_snapshot")
      .select("snapshot_id")
      .single();
    if (error || !data) throw new Error(error?.message ?? "No published snapshot");
    this.snapshotIdCache = Number(data.snapshot_id);
    return this.snapshotIdCache;
  }

  async getManifest(): Promise<Result<SnapshotManifest, AppError>> {
    const { data, error } = await this.client
      .from("published_snapshot")
      .select("*")
      .single();
    if (error || !data) {
      return err({ code: "BACKEND_ERROR", message: error?.message ?? "Snapshot missing" });
    }
    this.snapshotIdCache = Number(data.snapshot_id);
    return ok({
      gitRevision: String(data.git_revision),
      claimMapRevision: data.claim_map_revision ? String(data.claim_map_revision) : null,
      preferredPathRule: String(data.preferred_path_rule),
      nodeCount: Number(data.node_count),
      edgeCount: Number(data.edge_count),
      evidenceCount: 0,
      fileCount: Number(data.file_count),
      openObligationCount: 0,
      readingStepCount: 0,
      rungMicroStepCount: 0,
      claimMapLinkCount: 0,
      atlasSectionCount: 0,
      changelogCount: 0,
      provenanceCount: 0,
      tfqmCount: 0,
      wallAssetCount: 0,
      blobUploadedCount: Number(data.blob_uploaded_count),
      blobOmittedCount: Number(data.blob_omitted_count),
      generatedAt: String(data.created_at),
    });
  }

  async listOpenObligations(filter?: {
    placeGroup?: PlaceGroup | "ALL";
    place?: string;
    statusCategory?: string;
    query?: string;
  }): Promise<Result<readonly OpenObligationItem[], AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      let q = this.client
        .from("open_obligations")
        .select("*")
        .eq("snapshot_id", sid)
        .limit(500);
      if (filter?.placeGroup && filter.placeGroup !== "ALL") {
        q = q.eq("place_group", filter.placeGroup);
      }
      if (filter?.place && filter.place !== "ALL") q = q.eq("place", filter.place);
      if (filter?.statusCategory && filter.statusCategory !== "ALL") {
        q = q.eq("status_category", filter.statusCategory);
      }
      const { data, error } = await q;
      if (error) return err({ code: "BACKEND_ERROR", message: error.message });
      const search = (filter?.query ?? "").trim().toLowerCase();
      const mapped: OpenObligationItem[] = (data ?? [])
        .map((r) => ({
          dagId: String(r.dag_id),
          place: String(r.place),
          placeGroup: String(r.place_group) as PlaceGroup,
          dagStatus: String(r.dag_status),
          statusCategory: String(r.status_category) as StatusCategory,
          title: String(r.title),
          statement: String(r.statement),
          sourceDocuments: (r.source_documents as string[]) ?? [],
          localFollowup: String(r.local_followup ?? ""),
        }))
        .filter(
          (item) =>
            !search ||
            `${item.dagId} ${item.title} ${item.statement}`.toLowerCase().includes(search)
        );
      return ok(mapped);
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async getClaimCard(claimId: string): Promise<Result<ClaimCardDetail, AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      const { data: c, error } = await this.client
        .from("claims")
        .select("*")
        .eq("snapshot_id", sid)
        .eq("id", claimId)
        .single();
      if (error || !c) {
        return err({ code: "NOT_FOUND", message: `Claim ${claimId} not found.` });
      }
      const [evRes, inRes, outRes, stepRes, linksRes, termsRes] = await Promise.all([
        this.client.from("evidence").select("*").eq("snapshot_id", sid).eq("claim_id", claimId),
        this.client.from("edges").select("*").eq("snapshot_id", sid).eq("to_id", claimId),
        this.client.from("edges").select("*").eq("snapshot_id", sid).eq("from_id", claimId),
        this.client.from("reading_steps").select("rung").eq("snapshot_id", sid).eq("dag_id", claimId).maybeSingle(),
        this.client.from("claim_map_links").select("*").eq("snapshot_id", sid).eq("dag_id", claimId),
        this.client.from("terms").select("*").eq("snapshot_id", sid).in("term_name", (c.holds_on as string[]) ?? []),
      ]);

      const claim: ClaimSummary = {
        id: String(c.id),
        code: String(c.code),
        title: String(c.title),
        statement: String(c.statement),
        bucket: String(c.bucket),
        statusDetail: String(c.status_detail),
        statusCategory: String(c.status_category) as StatusCategory,
        isOpenObligation: Boolean(c.is_open_obligation),
        layer: String(c.layer ?? ""),
        place: String(c.place ?? "Unplaced"),
        holdsOn: (c.holds_on as string[]) ?? [],
        definesTerms: (c.defines_terms as string[]) ?? [],
        statementSha256: String(c.statement_sha256),
      };

      const evidence: EvidenceRecord[] = (evRes.data ?? []).map((e) => ({
        ordinal: Number(e.evidence_ordinal),
        claimId: String(e.claim_id),
        role: String(e.role),
        rawRef: String(e.raw_ref),
        resolvedPath: e.resolved_path ? String(e.resolved_path) : null,
        fragment: e.fragment ? String(e.fragment) : null,
        symbol: e.symbol ? String(e.symbol) : null,
        annotation: e.annotation ? String(e.annotation) : null,
        pathExists: Boolean(e.path_exists),
      }));

      const mapEdge = (e: Record<string, unknown>): EdgeRecord => ({
        ordinal: Number(e.edge_ordinal),
        fromId: String(e.from_id),
        toId: String(e.to_id),
        kind: String(e.kind),
        isDeductive: Boolean(e.is_deductive),
        note: String(e.note ?? ""),
      });

      const termSuppliers: Record<string, string> = {};
      for (const t of termsRes.data ?? []) {
        termSuppliers[String(t.term_name)] = String(t.supplier_claim_id);
      }

      const claimMapLinks: ClaimMapLink[] = (linksRes.data ?? []).map((l) => ({
        dagId: String(l.dag_id),
        ledgerClaimId: String(l.ledger_claim_id),
        linkStrength: String(l.link_strength) as ClaimMapLink["linkStrength"],
        ledgerStatus: String(l.ledger_status ?? ""),
        ledgerLines: String(l.ledger_lines ?? ""),
        hasAtlasProse: Boolean(l.has_atlas_prose),
        atlasProseLines: (l.atlas_prose_lines as number[]) ?? [],
      }));

      const lines = Array.from(new Set(claimMapLinks.flatMap((l) => l.atlasProseLines)));
      let atlasPassages: AtlasPassage[] = [];
      if (lines.length > 0) {
        const pRes = await this.client
          .from("atlas_passages")
          .select("*")
          .eq("snapshot_id", sid)
          .in("source_line", lines);
        atlasPassages = (pRes.data ?? []).map((p) => ({
          sourceLine: Number(p.source_line),
          heading: String(p.heading ?? ""),
          body: String(p.body ?? ""),
        }));
      }

      return ok({
        claim,
        evidence,
        incomingEdges: (inRes.data ?? []).map(mapEdge),
        outgoingEdges: (outRes.data ?? []).map(mapEdge),
        termSuppliers,
        claimMapLinks,
        atlasPassages,
        onReadingPath: Boolean(stepRes.data),
        readingRung: stepRes.data?.rung ? String(stepRes.data.rung) : null,
      });
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async runObligationCheck(
    claimId: string,
    includeMotivationEdges: boolean
  ): Promise<Result<ObligationCheckResult, AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      const [{ data, error }, stepRes] = await Promise.all([
        this.client.rpc("obligation_check", {
          target_claim_id: claimId,
          target_snapshot_id: sid,
          include_motivation_edges: includeMotivationEdges,
        }),
        this.client
          .from("reading_steps")
          .select("priced_intermediate_steps")
          .eq("snapshot_id", sid)
          .eq("dag_id", claimId)
          .maybeSingle(),
      ]);
      if (error) return err({ code: "BACKEND_ERROR", message: error.message });
      const rawRows = (data ?? []) as Array<Record<string, unknown>>;
      const checkKind =
        rawRows[0]?.check_kind === "reading_path_closure" || Boolean(stepRes.data)
          ? "reading_path_closure"
          : "incoming_depth_2";
      const rows: ObligationCheckRow[] = rawRows.map((r) => ({
        targetId: String(r.target_id),
        title: String(r.title),
        bucket: String(r.bucket),
        statusDetail: String(r.status_detail),
        statusCategory: String(r.status_category) as StatusCategory,
        isOpenObligation: Boolean(r.is_open_obligation),
        hopDepth: Number(r.hop_depth),
        edgeKind: String(r.edge_kind),
      }));
      return ok({
        claimId,
        checkKind,
        includeMotivationEdges,
        rows,
        pricedIntermediateSteps:
          (stepRes.data?.priced_intermediate_steps as Array<{ step: string; price: string }>) ??
          [],
      });
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async searchClaims(query: string, limit = 20): Promise<Result<readonly SearchHit[], AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      const { data, error } = await this.client.rpc("search_claims", {
        query_text: query,
        target_snapshot_id: sid,
        result_limit: limit,
      });
      if (error) return err({ code: "BACKEND_ERROR", message: error.message });
      return ok(
        ((data ?? []) as Array<Record<string, unknown>>).map((r) => ({
          id: String(r.id),
          code: String(r.code),
          title: String(r.title),
          bucket: String(r.bucket),
          statusDetail: String(r.status_detail),
          statusCategory: String(r.status_category) as StatusCategory,
          place: String(r.place),
          matchKind: String(r.match_kind) as "exact_id" | "full_text",
          score: Number(r.rank_score),
        }))
      );
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async listFiles(filter?: {
    owner?: string;
    pathPrefix?: string;
    kind?: string;
    query?: string;
  }): Promise<Result<readonly TrackedFileItem[], AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      let q = this.client.from("files").select("*").eq("snapshot_id", sid).limit(300);
      if (filter?.owner) q = q.contains("owner_ids", [filter.owner]);
      if (filter?.kind && filter.kind !== "ALL") q = q.eq("kind", filter.kind);
      if (filter?.pathPrefix) q = q.ilike("path", `${filter.pathPrefix}%`);
      const { data, error } = await q;
      if (error) return err({ code: "BACKEND_ERROR", message: error.message });
      return ok(
        (data ?? []).map((f) => ({
          path: String(f.path),
          gitMode: String(f.git_mode),
          gitBlob: String(f.git_blob),
          bytes: Number(f.bytes),
          topic: String(f.topic),
          kind: String(f.kind),
          preferredPath: String(f.preferred_path),
          sameBlobPaths: Number(f.same_blob_paths),
          ownerIds: (f.owner_ids as string[]) ?? [],
          previousPaths: (f.previous_paths as string[]) ?? [],
        }))
      );
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async readSource(path: string): Promise<Result<SourceBlobView, AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      const [snapRes, fileRes] = await Promise.all([
        this.client.from("published_snapshot").select("git_revision").single(),
        this.client.from("files").select("*").eq("snapshot_id", sid).eq("path", path).maybeSingle(),
      ]);
      const rev = String(snapRes.data?.git_revision ?? "");
      if (!fileRes.data) {
        return ok({
          path,
          gitBlob: null,
          byteSize: 0,
          contentType: "text/plain",
          bodyOmitted: true,
          isCited: false,
          content: null,
          headExcerpt: null,
          headExcerptLines: 0,
          snapshotRevision: rev,
        });
      }
      const { data: blobRow } = await this.client
        .from("blobs")
        .select("*")
        .eq("git_blob", fileRes.data.git_blob)
        .maybeSingle();
      if (!blobRow) {
        return ok({
          path,
          gitBlob: String(fileRes.data.git_blob),
          byteSize: Number(fileRes.data.bytes),
          contentType: "text/plain",
          bodyOmitted: true,
          isCited: false,
          content: null,
          headExcerpt: null,
          headExcerptLines: 0,
          snapshotRevision: rev,
        });
      }
      let content: string | null = null;
      if (!blobRow.body_omitted && blobRow.storage_key) {
        const dl = await this.client.storage
          .from("codex-reader")
          .download(String(blobRow.storage_key));
        if (dl.data) content = await dl.data.text();
      }
      return ok({
        path,
        gitBlob: String(blobRow.git_blob),
        byteSize: Number(blobRow.byte_size),
        contentType: String(blobRow.content_type),
        bodyOmitted: Boolean(blobRow.body_omitted) || content === null,
        isCited: true,
        content,
        headExcerpt: blobRow.head_excerpt ? String(blobRow.head_excerpt) : null,
        headExcerptLines: Number(blobRow.head_excerpt_lines ?? 0),
        snapshotRevision: rev,
      });
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async listRungs(): Promise<Result<readonly RungInfo[], AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      const { data, error } = await this.client
        .from("rungs")
        .select("*")
        .eq("snapshot_id", sid)
        .order("rung_order");
      if (error) return err({ code: "BACKEND_ERROR", message: error.message });
      return ok(
        (data ?? []).map((r) => ({
          rungKey: String(r.rung_key),
          rungOrder: Number(r.rung_order),
          name: String(r.name),
          about: String(r.about),
          exitTest: String(r.exit_test),
          status: String(r.status),
          forcedSummary: String(r.forced_summary),
          admittedSummary: String(r.admitted_summary),
          missingSummary: String(r.missing_summary),
        }))
      );
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async listReadingSteps(rung: string): Promise<Result<readonly ReadingStepItem[], AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      const { data, error } = await this.client
        .from("reading_steps")
        .select("*")
        .eq("snapshot_id", sid)
        .eq("rung", rung)
        .order("step_in_rung");
      if (error) return err({ code: "BACKEND_ERROR", message: error.message });
      return ok(
        (data ?? []).map((s) => ({
          rung: String(s.rung),
          stepInRung: Number(s.step_in_rung),
          dagId: String(s.dag_id),
          caption: String(s.caption ?? ""),
          priceOrResultOnTerms: String(s.price_or_result_on_terms ?? ""),
          rungSection: String(s.rung_section ?? ""),
          openObligationsInClosure: (s.open_obligations_in_closure as string[]) ?? [],
          inputClosureDagIds: (s.input_closure_dag_ids as string[]) ?? [],
          pricedIntermediateSteps:
            (s.priced_intermediate_steps as Array<{ step: string; price: string }>) ?? [],
          ledgerGap: String(s.ledger_gap ?? ""),
          remainingObligation: String(s.remaining_obligation ?? ""),
        }))
      );
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async listAllReadingSteps(): Promise<Result<readonly ReadingStepItem[], AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      const { data, error } = await this.client
        .from("reading_steps")
        .select("*")
        .eq("snapshot_id", sid);
      if (error) return err({ code: "BACKEND_ERROR", message: error.message });
      return ok(
        (data ?? []).map((s) => ({
          rung: String(s.rung),
          stepInRung: Number(s.step_in_rung),
          dagId: String(s.dag_id),
          caption: String(s.caption ?? ""),
          priceOrResultOnTerms: String(s.price_or_result_on_terms ?? ""),
          rungSection: String(s.rung_section ?? ""),
          openObligationsInClosure: (s.open_obligations_in_closure as string[]) ?? [],
          inputClosureDagIds: (s.input_closure_dag_ids as string[]) ?? [],
          pricedIntermediateSteps:
            (s.priced_intermediate_steps as Array<{ step: string; price: string }>) ?? [],
          ledgerGap: String(s.ledger_gap ?? ""),
          remainingObligation: String(s.remaining_obligation ?? ""),
        }))
      );
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async listRungMicroSteps(rung: string): Promise<Result<readonly RungMicroStepItem[], AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      const { data, error } = await this.client
        .from("rung_micro_steps")
        .select("*")
        .eq("snapshot_id", sid)
        .eq("rung", rung)
        .order("row_ordinal");
      if (error) return err({ code: "BACKEND_ERROR", message: error.message });
      return ok(
        (data ?? []).map((m) => ({
          rung: String(m.rung),
          rowOrdinal: Number(m.row_ordinal),
          section: String(m.section),
          dagId: String(m.dag_id),
          stepInRecord: Number(m.step_in_record),
          stepLabel: String(m.step_label),
          price: String(m.price),
          directTerms: String(m.direct_terms ?? ""),
          dagStatus: String(m.dag_status ?? ""),
        }))
      );
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async listAtlasSections(query?: string): Promise<Result<readonly AtlasSectionItem[], AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      let q = this.client
        .from("atlas_sections")
        .select("*")
        .eq("snapshot_id", sid)
        .order("section_ordinal")
        .limit(200);
      if (query?.trim()) {
        q = q.textSearch("fts_doc", query.trim(), { type: "websearch" });
      }
      const { data, error } = await q;
      if (error) return err({ code: "BACKEND_ERROR", message: error.message });
      return ok(
        (data ?? []).map((s) => ({
          ordinal: Number(s.section_ordinal),
          level: Number(s.level),
          anchor: String(s.anchor),
          heading: String(s.heading),
          lineStart: Number(s.line_start),
          lineEnd: Number(s.line_end),
          body: String(s.body),
          bodyTruncated: false,
          referencedIds: (s.referenced_ids as string[]) ?? [],
        }))
      );
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async listChangelog(): Promise<Result<readonly ChangelogItem[], AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      const { data, error } = await this.client
        .from("changelog_entries")
        .select("*")
        .eq("snapshot_id", sid)
        .order("entry_ordinal");
      if (error) return err({ code: "BACKEND_ERROR", message: error.message });
      return ok(
        (data ?? []).map((c) => ({
          ordinal: Number(c.entry_ordinal),
          heading: String(c.heading),
          lineStart: Number(c.line_start),
          body: String(c.body),
          referencedIds: (c.referenced_ids as string[]) ?? [],
        }))
      );
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async listProvenance(query?: string): Promise<Result<readonly ProvenanceItem[], AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      let q = this.client
        .from("provenance_entries")
        .select("*")
        .eq("snapshot_id", sid)
        .order("entry_ordinal")
        .limit(300);
      if (query?.trim()) q = q.ilike("current_path", `%${query.trim()}%`);
      const { data, error } = await q;
      if (error) return err({ code: "BACKEND_ERROR", message: error.message });
      return ok(
        (data ?? []).map((p) => ({
          ordinal: Number(p.entry_ordinal),
          currentPath: String(p.current_path),
          sourcePath: String(p.source_path),
          sha256: String(p.sha256),
          sizeBytes: Number(p.size_bytes),
          editedAfterCopy: Boolean(p.edited_after_copy),
          category: String(p.category),
        }))
      );
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async getTfqmBundle(): Promise<Result<TfqmBundle, AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      const [recRes, docsRes] = await Promise.all([
        this.client
          .from("tfqm_records")
          .select("*")
          .eq("snapshot_id", sid)
          .order("record_ordinal")
          .limit(500),
        this.client.from("corpus_docs").select("*").eq("snapshot_id", sid),
      ]);
      if (recRes.error) return err({ code: "BACKEND_ERROR", message: recRes.error.message });
      const docMap = new Map<string, string>();
      for (const d of docsRes.data ?? []) {
        docMap.set(String(d.doc_key), String(d.body ?? ""));
      }
      return ok({
        migrationMarkdown: docMap.get("tfqm_migration") ?? "",
        atlasReadmeMarkdown: docMap.get("atlas_readme") ?? "",
        records: (recRes.data ?? []).map((r) => ({
          ordinal: Number(r.record_ordinal),
          sourceRevision: String(r.source_revision),
          recordType: String(r.record_type),
          recordId: String(r.record_id),
          stage: String(r.stage),
          status: String(r.status),
          jointInputs: (r.joint_inputs as string[]) ?? [],
          outputId: String(r.output_id ?? ""),
          summary: String(r.summary ?? ""),
        })),
      });
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async listWallAssets(): Promise<Result<readonly WallAssetItem[], AppError>> {
    try {
      const sid = await this.resolveSnapshotId();
      const { data, error } = await this.client
        .from("wall_assets")
        .select("*")
        .eq("snapshot_id", sid);
      if (error) return err({ code: "BACKEND_ERROR", message: error.message });
      const items: WallAssetItem[] = [];
      for (const w of data ?? []) {
        const signed = await this.client.storage
          .from("codex-reader")
          .createSignedUrl(String(w.storage_key), 3600);
        items.push({
          assetKey: String(w.asset_key),
          title: String(w.title),
          rung: w.rung ? String(w.rung) : null,
          mediaType: String(w.media_type),
          byteSize: Number(w.byte_size),
          url: signed.data?.signedUrl ?? "",
        });
      }
      return ok(items);
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }

  async getStatusBreakdown(): Promise<
    Result<
      {
        readonly byBucketStatus: readonly {
          readonly bucket: string;
          readonly statusDetail: string;
          readonly count: number;
        }[];
        readonly byPlaceGroup: readonly { readonly placeGroup: string; readonly count: number }[];
        readonly byRungBucket: readonly {
          readonly rung: string;
          readonly derived: number;
          readonly owed: number;
          readonly imagined: number;
        }[];
      },
      AppError
    >
  > {
    try {
      const sid = await this.resolveSnapshotId();
      const { data, error } = await this.client.rpc("status_breakdown", {
        target_snapshot_id: sid,
      });
      if (error || !data) {
        return err({ code: "BACKEND_ERROR", message: error?.message ?? "Breakdown unavailable" });
      }
      const raw = data as {
        by_bucket_status?: Array<{ bucket: string; status_detail: string; count: number }>;
        by_place_group?: Array<{ place_group: string; count: number }>;
        by_rung_bucket?: Array<{ rung: string; derived: number; owed: number; imagined: number }>;
      };
      return ok({
        byBucketStatus: (raw.by_bucket_status ?? []).map((r) => ({
          bucket: r.bucket,
          statusDetail: r.status_detail,
          count: Number(r.count),
        })),
        byPlaceGroup: (raw.by_place_group ?? []).map((r) => ({
          placeGroup: r.place_group,
          count: Number(r.count),
        })),
        byRungBucket: (raw.by_rung_bucket ?? []).map((r) => ({
          rung: r.rung,
          derived: Number(r.derived),
          owed: Number(r.owed),
          imagined: Number(r.imagined),
        })),
      });
    } catch (e) {
      return err({ code: "BACKEND_ERROR", message: String(e) });
    }
  }
}
