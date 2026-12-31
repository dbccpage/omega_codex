import Gln.GaussianModel.SteinbergForms.Canonical.Twins.BoundedSections

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)

variable {n : ℕ} [n.AtLeastTwo] {ι : Type} {C : ι → Chart n} {Q : Common C} {δ ε e : ℝ} {w : Fin 2 → ℝ}

abbrev Chart.scales (C : Chart n) : Scales := ⟨C.scale, C.swap, C.scale_pos⟩

structure Chart.Twinned (C : Chart n) where
  X : letI := C.datum; Target C.Y
  packs : letI := C.datum; X.Packs C.div

def FrameWithKernels.From (T : FrameWithKernels Q) {p} (Z : (C p).Twinned) (δ : ℝ) : Prop := letI := (C p).datum; ∃ N ∈ Z.X.V.frames, ∃ cell, Tendsto cell T.thin Z.X.G.thin ∧
  N.width = (fun _ => δ) ∧ N.sites = T.sites ∧ N.space = Q.emb p T.space ∧ ∀ᶠ β in T.thin, ∀ y, N.K (Z.X.pt y) (cell β) = T.K β p y

namespace FrameWithKernels.From
variable {T : FrameWithKernels Q} {p : ι} {Z : (C p).Twinned}

theorem eventually_hasFewSections (h : T.From Z δ) (ε₀ : 0 < ε) (e₀ : 0 < e) : ∀ᶠ β in T.thin, letI := (C p).datum
    HasFewSections₂ (C p).Y (Q.emb p T.space) (T.K β p) ((C p).div fun _ => ε) (T.μ β * ((C p).vol (fun _ => ε + δ) + e)) (T.μ β * e) := by
  let _ := (C p).datum
  obtain ⟨N, m, cell, t, width, sites, space, eq⟩ := h
  filter_upwards [t.eventually (PairedFactors.hasFewSections_single_fibre (σ := (C p).scales) (v := fun _ => ε) Z.packs m (sites ▸ T.off p) (fun _ => ε₀) e₀),
    t.eventually (Z.X.thin_fits m), T.exc_eq, eq] with β h f μ eq
  simp only [← Z.X.exc_K f (Z.X.pt (C p).mean.nonempty.some), space, eq, μ.2] at h; rw [width] at h; exact h

variable (Q Z) in
theorem product_line_bound (w₀ : ∀ k, 0 < w k) (δ₀ : 0 < δ) (ε₀ : 0 < ε) (e₀ : 0 < e) : letI := (C p).datum; ∀ᶠ η in 𝓝[>] 0, ∀ T : FrameWithKernels Q, T.From Z δ →
    ∀ {N} (B : _ → (C p).K.Sub (Fin N)) (U : Set Site), Z.X.IsLine w η B → Cover.Lengths.Reads (C p).Y B (Cover.Lengths.value (C p).Y B) → U.Countable →
      Disjoint (C p).sites U → Disjoint U T.sites → (∀ y, On U (B y)) → ∀ᶠ β in T.thin,
      HasFewSections₂ (C p).Y ((Q.emb p T.space).pow _) (fun y => B y ⊔ (T.K β p y).pow _) ((C p).div fun _ => ε) (T.μ β * ((C p).vol (w + fun _ => ε + δ) + e)) (T.μ β * e) ∧
      ∃ G, exc ((Q.emb p T.space).pow _) G ≤ ((C p).vol (w + fun _ => δ) / (C p).vol (fun _ => δ) + 1) * rk T.space ∧
        ((C p).mean fun y => exc G (B y ⊔ (T.K β p y).pow _)) ≤ T.μ β * e := by
  let _ := (C p).datum
  filter_upwards [PairedFactors.product_line_bound (σ := (C p).scales) (u := fun _ => δ) (v := fun _ => ε) Z.packs (fun _ => δ₀) (fun _ => ε₀) w₀ e₀]
  rintro η h T ⟨N, m, cell, t, width, sites, space, eq⟩ _ B U line r u d d' o
  filter_upwards [t.eventually (h N m width (sites ▸ T.off p) B U line ⟨r, o⟩ u (sites ▸ d.union_left d'.symm)),
    t.eventually (Z.X.thin_fits m), T.exc_eq, eq] with β h f μ eq
  simp only [← Z.X.exc_K f (Z.X.pt (C p).mean.nonempty.some), space, eq, μ.2, (Q.emb p).rk_eq] at h; exact h

end FrameWithKernels.From

variable {κ : Type} [Finite κ] {N : ℕ} {η θ s : ℝ} {t : Fin N → Tuple C} {U : Set Site}

theorem PairedFactors.near_row (h : ∀ i, Q.NearMap η fun p y => Bop.val (t i p y)) : Q.NearMap (N * η) fun p y => Bop.toMap (.of fun (_ : Unit) i => t i p y) := by
  have (s : Finset (Fin N)) : Q.NearMap (s.card * η) fun p y => ∑ i ∈ s, (Bop.val (t i p y)).comp (.ofMat (.pull fun _ => i)) := by
    induction s using Finset.cons_induction with
    | empty => simpa using Common.NearMap.ofMat (Q := Q) (0 : Mat (Fin N) Unit)
    | cons i s _ k => exact (((h i).comp (.ofMat (.pull fun _ => i))).add k).mono (by simp [-Finset.cons_eq_insert]; linarith) (by simp [-Finset.cons_eq_insert])
  exact (this .univ).mono (by simp) fun p _ => congrArg _ (by let _ := (C p).datum; ext; simp [Bop.toMap_apply])

theorem PairedFactors.solved (h : ∀ i, Q.NearMap η fun p y => Bop.val (t i p y)) {G : Family C (Unit ⊕ κ)} (g : Q.Near η G) (l : N * η + η < ε) (one : 1 ≤ θ) {p} (Z : (C p).Twinned)
    (ot : ∀ y i, (t i p y).On U) (oG : ∀ y, On U (G p y)) (i : ∀ y, (Bop.toMap (.of fun (_ : Unit) i => t i p y)).act (ball 0) ≤ ball 0) :
    letI := (C p).datum; (∀ {a : Type} [Finite a] {B : Family C a}, Q.Mem B → Z.X.Tells (B p)) →
      Solved Z.X U θ ε fun y => (Bop.toMap (.of fun (_ : Unit) i => t i p y)).submodulePreimage (related θ s (G p y)) := fun sep => by
  let _ := (C p).datum
  have scalar {a : Type} [Finite a] (t) : Q.k (scalarMap t : Q.F.Map a a).graph := by rw [graph_scalarMap]; exact Class.inter _ fun _ => Class.comap _ (Q.ground.scalar t)
  let φ : Q.F.Map (Unit ⊕ κ) _ := (scalarMap 0).prod (scalarMap (s - θ))
  obtain ⟨A, m, near⟩ := ((g.comap .snd).inf ((((Common.NearMap.ofMat .inl).comp (near_row h)).comp (.ofMat .fst)).add
    ((Common.NearMap.const φ (Class.HasMap.prod (scalar _) (scalar _))).comp (.ofMat .snd)))).map .fst
  have e : ((Q.emb p).onMap φ).act (ball θ) = (ball θ).prod (ball s) := by
    have : φ.act (ball θ) = (ball θ).prod (ball s) := by rw [← ball_prod θ, act_prod]; simp
    rw [act_eq_relImage] at this
    rw [act_eq_relImage, ← Hom.map_graph]
    generalize φ.graph = R at this ⊢
    simpa using congr((Q.scales p).mod $this)
  have θ₀ : 0 < θ := by positivity
  obtain ⟨β, _, H, f, close⟩ := sep m θ one _ (mul_pos θ₀ (sub_pos.2 l))
  replace near := near p
  have trans {B : _ → (C p).K.Sub _} {I : _ → (C p).K.Mod (Fin N)} (near : ((C p).mean fun y => dist (B y) (A p y)) ≤ N * η + η) (e : ∀ y, (ball θ ⊔ sub (B y)).comap .inl = I y) :
      ((C p).mean fun y => gap θ (((ball θ ⊔ sub (H y)).comap .inl).comap .inl) (I y)) ≤ θ * ε := by
    refine ((C p).mean.mono (g := fun y => gap θ ((ball θ ⊔ sub (H y)).comap .inl) (sub (A p y)) + θ * dist (B y) (A p y)) fun y => ?_).trans ?_
    · grw [← e, gap_comap _ ((ball_le_comap _ θ).trans (comap_mono _ le_sup_left)) le_sup_left, (gap_ball θ₀.le).2, gap_triangle θ₀.le _ (sub (A p y)),
        gap_le_dist θ₀.le, dist_comm]
    · rw [Weight.map_add, Weight.const_mul]; linear_combination close + θ * near
  refine ⟨fun y => ⟨Lies.lies_submodulePreimage (by unfold related; sites) (FilledFibreForms.on_toMap fun _ => ot y),
    act_le_iff.1 ((act_ball_le (i y) θ).trans (le_trans (by simp) (comap_mono _ le_sup_left)))⟩, _, inferInstance, Mat.inl.comp .inl, H, f, ?_⟩
  simp only [← Lin.Sub.comap_comap]
  refine trans (near.trans (by linarith)) fun y => ?_
  replace i := act_ball_le (i y) θ
  dsimp only
  generalize Bop.toMap (.of fun (_ : Unit) i => t i p y) = τ, (Q.emb p).onMap φ = ψ at e i ⊢
  set F := ((Lin.Map.ofMat .inl).comp τ).comp (.ofMat .fst) + ψ.comp (.ofMat .snd)
  have k : F.act (ball θ) = (ball θ).prod (ball s) := by
    refine le_antisymm ((act_add_le ..).trans (sup_le ?_ (by simp [e]))) ?_
    · simp only [act_comp, act_ofMat, ball_map_fst]; exact map_le_iff.2 (by simpa)
    · grw [← e, show ψ = F.comp (.ofMat .inr) by ext; simp [F], act_comp, act_ofMat, map_ball_le]
  have onto : F.range = ⊤ := by simpa using congr(span $k)
  have := preact_act F (ball θ ⊔ sub (F.preimage (G p y)))
  rw [act_sup, k, act_sub, Lin.Map.image_preimage, onto, top_inf_eq, sup_assoc, sup_eq_left.2 (sub.mono (F.preimage_mono bot_le))] at this
  refine (congrArg (Lin.Sub.comap .inl) this).symm.trans ?_
  ext; simp [related, mem_preact, F]

theorem Twigs.Pure.at {X : Twigs Q} (pure : X.Pure) {p} (Z : (C p).Twinned) : letI := (C p).datum
    (∀ {N w η} {B : Family C (Fin N)}, X.Line w η B → Z.X.IsLine w η (B p)) → PairedFactors.Pure Z.X (C p).scales := fun line w w₀ γ γ₀ δ δ₀ => by
  let _ := (C p).datum
  obtain ⟨N, h⟩ := pure w w₀
  refine ⟨N γ δ + 1, fun θ one η η₀ S s => ?_⟩
  obtain ⟨U, q, u, d, h⟩ := h θ one η η₀ {(γ, δ)} S s
  obtain ⟨t, a, B, ⟨l, o, -, h⟩, g⟩ := h γ γ₀ δ δ₀.1 (by simp)
  obtain ⟨off, c, h⟩ := h p
  exact ⟨U, q p, c, (t · p), (a · p), B p, u, d, ⟨X.reads p (X.line l) u off (o p · |>.1), (o p · |>.1)⟩, line l, h,
    g p δ ⟨le_rfl, δ₀.2.trans ((one_le_inv₀ δ₀.1).2 δ₀.2)⟩⟩

theorem FrameWithKernels.From.solves {T : FrameWithKernels Q} {p} {Z : (C p).Twinned} (h : T.From Z δ) {B I} {D E : Fin 2 → ℝ} {k l} (P : ℝ → _ → _ → Prop) (deep : ∀ y, ball θ ≤ I y) : letI := (C p).datum
    (∀ R ∈ Z.X.V.frames, R.width = (fun _ => δ) → R.sites = T.sites →
      ∃ s : PairedFactors.Solves (ι := Fin N) R B I U ((C p).scales.div D) ((C p).scales.div E) θ e k l ((C p).sites ∪ R.sites), P s.ν s.Z s.S) →
        ∃ s : T.Solves p B I U D E θ e k l, P s.ν s.Z s.S := fun S => by
  let _ := (C p).datum
  obtain ⟨R, m, cell, thin, width, sites, space, eq⟩ := h
  obtain ⟨S, more⟩ := S R m width sites
  refine ⟨{ ν := S.ν, sites := S.sites, Z := S.Z, Γ := S.Γ, S := S.S, pos := S.pos, small := S.small, countable := S.countable, off := by rw [← sites]; exact S.off,
            on := S.fam.on, on_Γ := by rw [← sites]; exact S.on_Γ, lies := by rw [← sites]; exact S.lies, reads := S.fam.reads, exc_eq := S.exc_eq,
            corank := by simpa [space] using S.corank, box := ?_, le := S.le, rk_le := S.rk_le, inside := ?_, spans := S.spans }, more⟩
  · filter_upwards [thin.eventually S.box, eq] with β h e using .of_forall fun y => e y ▸ h y
  · simpa only [dep_eq S.le, ← sup_assoc, sup_eq_right.2 (deep _)] using S.inside

theorem Twigs.slow [Finite ι] (X : Twigs Q) (Z : ∀ p, (C p).Twinned) (pure : X.Pure) (frames : ∀ {δ T}, T ∈ X.frames δ → ∀ p, T.From (Z p) δ)
    (line : ∀ {N w η} {B : Family C (Fin N)}, X.Line w η B → ∀ p, letI := (C p).datum; (Z p).X.IsLine w η (B p))
    (sep : ∀ p {a : Type} [Finite a] {B : Family C a}, Q.Mem B → letI := (C p).datum; (Z p).X.Tells (B p)) : X.Slow := fun w w₀ b b₀ => by
  replace pure p := pure.at (Z p) (line · p)
  filter_upwards [eventually_all.2 fun p => letI := (C p).datum; (pure p).slow (Z p).packs w₀ b₀] with ε h
  obtain ⟨k, h⟩ := (eventually_all.2 h).exists
  refine ⟨k, fun δ₀ pos e e₀ => ?_⟩
  obtain ⟨δ, pos, h⟩ := (eventually_all.2 fun p => h p δ₀ pos e e₀).exists_gt
  refine ⟨e / 4, by positivity, δ, pos, δ, pos, fun N θ one => eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [eventually_le_nhds pos, (Continuous.tendsto (f := fun η : ℝ => N * η + η) (by fun_prop) 0).eventually_lt_const (u := e / 4 / 8) (by simpa)]
  rintro η le small η₀ U q t a B u ⟨l, o, near, row⟩ g κ _ G nG oG s - T m d p L holds
  let _ := (C p).datum
  obtain ⟨off, c, row⟩ := row p
  have solved := PairedFactors.solved (θ := θ) (s := s) near nG small one (Z p) (o p · |>.2.2) (oG p) (fun y => toMap_le fun _ => (row.integral y).2) (sep p)
  have deep y : ball θ ⊔ related θ s (G p y) = related θ s (G p y) := sup_eq_right.2 (le_trans (by simp) (comap_mono _ le_sup_left))
  refine Exists.nonempty <| (frames m p).solves (fun _ _ _ => True) (solved.lies · |>.2) fun R m width sites => exists_true_iff_nonempty.2 ?_
  have x := h p (N := N) (q := q p) (t := (t · p)) (a := (a · p)) (B := B p) (c := c) (l := L) (I := fun y => related θ s (G p y)) one η₀ le row (line l p) (g p) holds
    ⟨X.reads p (X.line l) u off (o p · |>.1), (o p · |>.1)⟩ u off m width (by rw [sites]; exact (T.off p).symm.union_right d.symm)
  simp only [deep] at x; exact x solved

end SteinbergForms.Canonical
