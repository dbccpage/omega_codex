import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Functions

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling Cover.Lengths
open SteinbergRankThree (Bop)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable {n : ℕ} [n.AtLeastTwo] {ι m : Type} [Fintype m] {θ e η γ k l : ℝ} {u v w x D E : Fin 2 → ℝ} {U : Set Site}

theorem near_zero {f g : ℝ → ℝ} (h : f 0 < g 0) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) : ∀ᶠ x in 𝓝[>] 0, f x ≤ g x :=
  nhdsWithin_le_nhds ((a.continuousAt.eventually_lt b.continuousAt h).mono fun _ => le_of_lt)

theorem exists_small {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] 0, p x) : ∃ x > 0, p x := (eventually_mem_nhdsWithin.and h).exists

namespace Chart
variable (C : Chart n)

@[fun_prop] theorem continuous_vol : Continuous C.vol := by
  let := C.datum; unfold vol div; simp only [C.Y.rk_frame, Divisor.volume, Divisor.deg_std]; fun_prop

theorem vol_pos (h : ∀ k, 0 < w k) : 0 < C.vol w := by
  let := C.datum; rw [vol, C.Y.rk_frame]; exact mul_pos C.Y.unit_pos (Divisor.Ample.volume_pos fun k => by simpa [div] using mul_pos (C.scale_pos k) (h _))

theorem vol_nonneg (w) : 0 ≤ C.vol w := rk_nonneg _

theorem image_eq (s : m → C.Fun) (e : u + v = x) : C.image θ u x (.of fun _ : Unit => s) = C.reach θ u v s / C.vol 1 := by
  subst e; rw [reach_div]; rfl

theorem reach_le {s : m → C.Fun} (h : ∀ j, C.IsForm v (s j)) (p : 0 ≤ θ) (u) : C.reach θ u v s ≤ θ * C.vol (u + v) := by
  let := C.datum
  refine (len_mono_left (IsMat.act_le (v := C.weight v) (fun _ => h) _) _ (torsion (s := 0) (by grw [lat_le_ball, ball_right]) le_rfl)).trans_eq ?_
  rw [← ball_right, len_right _ _ (by within), len_lat_ball _ p, vol_eq, C.weight.map_add]; simp

variable {C} in
theorem Generates.le {N} {a : Fin N → C.Fun} {δ} (h : C.Generates θ γ δ w a) : θ * (C.vol (w + fun _ => δ) - γ * C.vol 1) ≤ C.reach θ (fun _ => δ) w a := by
  have := C.vol_pos (w := 1) (by simp)
  rw [Generates, C.image_eq a (add_comm ..)] at h; field_simp at h; linarith

end Chart

variable [Finite ι] {C : ι → Chart n} {Q : Common C}

theorem FrameWithKernels.exists_stem (T : FrameWithKernels Q) {q N} {B : Family C (Fin N)} {I} (sol : T.Solves q (B q) I U D E θ (γ ^ 2) k l) (DE : D ≤ E) (pθ : 0 < θ) (g : 0 < γ) (g₁ : γ ≤ 1)
    (cU : U.Countable) (dU : Disjoint U T.sites) (oB : ∀ p y, On U (B p y)) {P : ℝ → Prop} (small : ∀ᶠ μ in 𝓝[>] 0, P μ) {v ρ} {v' : ι → ℝ}
    (few : ∀ᶠ β in T.thin, letI := (C q).datum; HasFewSections₂ (C q).Y (Q.emb q T.space) (T.K β q) ((C q).div D) (T.μ β * v) (T.μ β * e))
    (line : ∀ p, ∀ᶠ β in T.thin, letI := (C p).datum
      HasFewSections₂ (C p).Y ((Q.emb p T.space).pow _) (fun y => B p y ⊔ (T.K β p y).pow _) ((C p).div u) (T.μ β * v' p) (T.μ β * e) ∧
      ∃ G, exc ((Q.emb p T.space).pow _) G ≤ ρ * rk T.space ∧ ((C p).mean fun y => exc G (B p y ⊔ (T.K β p y).pow _)) ≤ T.μ β * e) :
    ∃ (e' : ℝ) (S : Stem Q θ e'), Disjoint S.U U ∧ P S.μ ∧ Nonempty (S.Solves q U (B q) I D E γ k l) ∧ (C q).HasFewSections (S.A q) D (S.μ * v) (S.μ * e) ∧ ∀ p,
      (C p).HasFewSections (fun y => B p y ⊔ (S.A p y).pow _) u (S.μ * v' p) (S.μ * e) ∧
        ∃ G, exc ⊤ G ≤ ρ * rk S.X ∧ ((C p).mean fun y => exc G (B p y ⊔ (S.A p y).pow _)) ≤ S.μ * e := by
  have pν := sol.pos; have cA := countable_allSites (C := C); have dA : Disjoint (allSites C) T.sites := Set.disjoint_iUnion_left.2 T.off
  obtain ⟨ε, pε, ε₁, ε₂, ε₃⟩ := exists_small (p := fun ε => ε ≤ 1 ∧ 8 * ε ≤ γ ^ 2 ∧ 8 * ε ≤ γ * sol.ν)
    ((near_zero one_pos).and ((near_zero (by simp; positivity)).and (near_zero (by simp; positivity))))
  obtain ⟨β, ⟨pμ, rank⟩, list, box, few, line, small⟩ := (T.exc_eq.and <| (T.list (ε ^ 2) (by positivity)).and <| sol.box.and <| few.and <| (eventually_all.2 line).and <|
    (tendsto_nhdsWithin_iff.2 ⟨T.small, T.exc_eq.mono fun _ => And.left⟩).eventually small).exists
  obtain ⟨W, sW, cW, oS⟩ := Lies.exists_countable sol.lies
  obtain ⟨c, list⟩ := list q
  have off := sol.off; have oK := T.on β; have oΓ := sol.on_Γ
  obtain ⟨V, φ, X, kφ, kX, sV, dV, oφ, range, rX, bal⟩ := Q.exists_balanced (T.mem β) T.rational pμ pθ
    (pμ.trans_le (by simpa using (C q).mean.mono fun y => (rank q y).ge.trans (excess_le_rk₂ ..))) pε ε₁ T.countable (((cA.union cU).union sol.countable).union cW) (by sites)
    oK T.on_space (T.le β) rank q list
  replace range p : ((Q.emb p).onMap φ).range = Q.emb p T.space := by simp [← range, Hom.map_image]
  have oψ p := on_onMap (Q.emb p) oφ
  have away p : letI := (C p).datum; On (C p).Y.sitesᶜ ((Q.emb p).onMap φ).graph :=
    On.mono (show On (allSites C)ᶜ _ by sites) (Set.compl_subset_compl.2 (subset_allSites p))
  refine ⟨_, ⟨V, X, _, _, kX, by sites, bal, ?_, fun p => ?_, fun p => ?_⟩, by dsimp only; sites, small, ⟨sol.ν, sol.sites, sol.Z, ((Q.emb q).onMap φ).preimage sol.Γ, sol.S,
    ⟨pν, sol.small, ε₂, ε₃⟩, ⟨sol.countable, by dsimp only; sites, sol.on, Class.HasMap.preimage (On.inr (oψ q)) (by dsimp only; sites), by dsimp only; sites⟩, sol.reads,
    sol.exc_eq, ?_, box.mono fun y h => ?_, sol.le, sol.rk_le, sol.inside.trans (by gcongr; nlinarith), ?_⟩, ?_, fun p => ?_⟩
  · simpa [Lin.Map.preimage, relPreimage] using Q.map .fst (Q.inf (Q.comap .snd (T.mem β)) (Q.const φ.graph))
  · have := T.old β p; unfold Lin.Map.preimage relPreimage; infer_instance
  · let := (C p).datum; have r := reads_preimage (T.reads β p) _ (away p); rwa [← r.value_eq] at r
  · grw [le_top (a := Q.emb q X), ← excess_range₂, range, sol.corank]; simp [rX]
  · simpa using (Lin.Map.preimage_mono _ (by simpa using h)).trans (preimage_sup_pow ((Q.emb q).onMap φ) (T.K β q y) _ (sol.on y))
  · let := (C q).datum; rw [Chart.span, ← jet_lat _ ((C q).weight_mono DE), left_sup, ball_left, ← Lax.map_left]; exact sol.spans
  · let := (C q).datum; exact few.preimage _ (range q).le (away q)
  let := (C p).datum
  obtain ⟨few, G, rG, near⟩ := line p
  have r := (range_diag (κ := Fin N) _).trans (congrArg _ (range p))
  have e y := preimage_diag ((Q.emb p).onMap φ) ((T.le β p y).trans (range p).ge) (oB p y) (by sites) (by sites)
  simp only [← e]
  exact ⟨few.preimage _ r.le (on_diag (away p)), (diag _ ((Q.emb p).onMap φ)).preimage G, by rwa [← excess_range₂, r, rX],
    ((C p).mean.mono fun y => Lin.Map.excess_preimage_le₄ ..).trans near⟩

omit [n.AtLeastTwo] [Finite ι] in
theorem Common.Near.lattice {G : Family C (Unit ⊕ m)} {s} (h : Q.Near η G) (o : ∀ p y, On U (G p y)) (l : s ∈ Set.Icc 0 θ) :
    Q.Lattice U θ η fun p y => related θ s (G p y) :=
  ⟨_, inferInstance, .inl, (ball θ).prod (ball s), G, (Q.spanned_ball θ).prod (Q.spanned_ball s),
    ⟨by grw [l.2, ball_prod], by grw [← l.2, ← l.1, ball_prod]⟩, by sites, h, o, by simp [related]⟩

omit [Finite ι] in
theorem Common.IsSection.mono {V q h c s} (k : Q.IsSection U θ e l u w q h c s) (o : U ⊆ V) (i : e ≤ η) : Q.IsSection V θ η l u w q h c s :=
  ⟨k.near.mono i, fun p y => (k.above p y).trans (by gcongr), fun p y => On.mono (k.on p y) o, k.denom, fun p => (k.num p).imp_right i.trans'⟩

set_option maxHeartbeats 400000 in
theorem Twigs.IsLine.descend {X : Twigs Q} {N k : ℕ} {q B I o} {t a : Fin (N + 1) → Tuple C} {T : FrameWithKernels Q} {b ε u γ' δ₀ ρ c γ₂ ξ k₀ : ℝ} (h : X.IsLine U θ η w q t a B)
    (hI : Q.Lattice U θ η I) (sol : T.Solves o (B o) (fun y => (rowAt (t · o) y).submodulePreimage (I o y)) U (fun _ => ε) (w + fun _ => ε) θ (γ ^ 2) k₀ (l - b * θ))
    (mT : T ∈ X.frames δ₀) (cU : U.Countable) (dT : Disjoint U T.sites) (few : ∀ p, ∀ᶠ β in T.thin, letI := (C p).datum
      HasFewSections₂ (C p).Y ((Q.emb p T.space).pow _) (fun y => B p y ⊔ (T.K β p y).pow _) ((C p).div fun _ => u + δ₀) (T.μ β * ((C p).vol (w + fun _ => u + δ₀ + δ₀) + e)) (T.μ β * e) ∧
      ∃ G, exc ((Q.emb p T.space).pow _) G ≤ ((C p).vol (w + fun _ => δ₀) / (C p).vol (fun _ => δ₀) + 1) * rk T.space ∧
        ((C p).mean fun y => exc G (B p y ⊔ (T.K β p y).pow _)) ≤ T.μ β * e)
    (gen : ∀ p, (C p).Generates θ γ₂ u w (a · p)) (pw : ∀ k, 0 < w k) (pb : 0 < b) (pε : 0 < ε) (pu : 0 < u) (g' : 0 < γ') (pc : 0 < c) (g : 0 < γ) (pθ : 0 < θ) (pe : 0 < e)
    (pη : 0 < η) (hk : k₀ ≤ k) (hu : ∀ p, k * ((C p).vol (fun _ => ε) - (C p).vol (fun _ => ε - u) + (C p).vol (w + fun _ => ε) * u) ≤ b / 2)
    (hγ' : ∀ p, (C p).vol (w + fun _ => ε) * (γ' * k) ≤ b / 2) (hδ₀ : ∀ p, (C p).vol (w + fun _ => u + δ₀ + δ₀) ≤ (C p).vol (w + fun _ => u) + (C p).vol (fun _ => u) * u / 4 ∧
      (C p).vol (fun _ => ε + δ₀) ≤ (C p).vol (fun _ => ε) + (C p).vol (fun _ => ε) * γ' / 2)
    (hρ : ∀ p, (C p).vol (w + fun _ => δ₀) / (C p).vol (fun _ => δ₀) + 1 ≤ ρ) (ec : (ρ + 1) / c = u) (g₁ : γ ≤ 1 / 2)
    (hγ : ∀ p, γ * ((C p).vol (w + fun _ => ε) * (3 * k + 7 * c + 9) + 1 + 4 * b) ≤ b) (hγ₂ : ∀ p, γ₂ * (C p).vol 1 ≤ (C p).vol (fun _ => u) * u / 4) (ξ₂ : ξ ≤ u * θ)
    (hξ : ∀ p, (C p).vol (w + fun _ => ε) * (ξ + k * ξ) ≤ b * θ / 2) (e₁ : e ≤ γ) (e₂ : 2 * e ≤ u) (e₃ : 21 * (θ + 1) * e ≤ ξ ∧ 8 * (N + 1 : ℕ) * e ≤ ξ)
    (he : ∀ p, e + (C p).vol (w + fun _ => ε) * e ≤ (C p).vol (fun _ => ε) * γ' / 2 ∧
      θ * e + 7 * (θ + 1) * e * (2 * (C p).vol ((fun _ => u) + w) + (C p).vol fun _ => u) ≤ θ * ((C p).vol (fun _ => u) * u / 4))
    (η₁ : η ≤ e) (η₂ : η ≤ δ₀) (η₃ : 4 * c * (Fintype.card (Fin (N + 1)) * η + η) ≤ γ) (η₄ : 2 * (Fintype.card (Fin (N + 1)) * η + η) ≤ u) :
    ∃ (V : Set Site) (h c s : Fin k → Tuple C), V.Countable ∧ Disjoint (allSites C) V ∧ (∀ j, Q.IsSection V θ ξ (θ * u) (fun _ => u) w q (h j) (c j) (s j)) ∧
      (∀ p, ((C p).mean fun y => clip θ (values (h · p) y) (I p y)) ≤ 4 * u * θ) ∧ l - 4 * b * θ ≤ (C o).reach θ (fun _ => ε - u) (w + fun _ => u) (s · o) := by
  obtain ⟨lB, on, near, line⟩ := h
  have : Nonempty ι := ⟨o⟩
  let := (C o).datum
  have oB p y := (on p y).1
  have DE : (fun _ => ε) ≤ w + fun _ => ε := le_add_of_nonneg_left fun k => (pw k).le
  obtain ⟨_, S, dS, ⟨μ₁, μ₂⟩, ⟨sol⟩, f₁, f₂⟩ := T.exists_stem (ρ := ρ) sol DE pθ g (g₁.trans (by norm_num)) cU dT oB (P := fun μ => 7 * μ ≤ e ∧ k₀ * μ ≤ 1)
    ((near_zero (by simpa using pe)).and (near_zero (by simp))) ((X.few mT ε pε e pe).mono fun _ h => h o) fun p =>
      (few p).mono fun _ => And.imp_right <| .imp fun _ => And.imp_left (·.trans (mul_le_mul_of_nonneg_right (hρ p) (rk_nonneg _)))
  clear few
  rw [show (fun _ : Fin 2 => u + δ₀) = (fun _ => u) + fun _ => δ₀ from rfl] at f₂
  have pμ := (S.balanced o).pos.1
  have dU : Disjoint (allSites C ∪ S.U) U := (Set.disjoint_iUnion_left.2 fun p => (line p).1).union_left dS
  have rB p := X.reads p (X.line lB) cU (line p).1 (oB p)
  have it p y : (rowAt (t · p) y).act (ball 0) ≤ ball 0 := (act_rowAt ..).trans_le (Finset.sup_le fun i _ => ((line p).2.choose_spec.integral y).2 i)
  have ot p y := on_rowAt (t := (t · p)) (on p y).2.2
  obtain ⟨M, sM, iM, oM, rM, inside, big⟩ := S.exists_sections (t := fun p => rowAt (t · p)) (I := I) (ρ := ρ) (ξ := 2 * e) sol cU dU (X.mem (X.line lB))
    (rB o) oB (fun p y => ⟨it p y, ot p y, hI.le p y⟩) (hI.lattice_preact (near_rowAt near) it ot pθ) (by positivity) g (g₁.trans (by norm_num)) g'
    (nonneg_of_mul_nonneg_left ((rk_nonneg _).trans sol.rk_le) sol.small.1) pc η₃ (μ₂.trans (by simp)) DE f₁ (by linear_combination S.μ * ((hδ₀ o).2 + (he o).1))
    fun p => (f₂ p).2.imp fun G => And.imp_right fun h => by
      have oA := (S.balanced p).on
      refine ((C p).mean.mono (g := fun y => exc G (B p y ⊔ (S.A p y).pow _) + S.μ * dist (rowAt (t · p) y).ker (B p y)) fun y => ?_).trans (by
        grw [Weight.map_add, Weight.const_mul, h, (line p).2.choose_spec.kernel, show η ≤ e from η₁]; linarith)
      have : On U (rowAt (t · p) y).ker := Class.HasMap.preimage (ot p y) (Class.bot _)
      have e := (S.balanced p).exc_eq y; rw [excess_of_ge₂ le_top] at e; simp at e
      grw [excess_triangle₄ _ (B p y ⊔ (S.A p y).pow _), excess_sup_pow₂ (by sites) (by sites), e, excess_le_dist₂ (B p y), dist_comm, mul_comm]
  obtain ⟨V, h, d, s, cV, dV, sec, all⟩ := S.exists_functions (k := k) (u := fun _ => u) (v := fun _ => δ₀) (d := θ * u) (fun p => (line p).2) near cU dU
    (fun p y => ⟨oB p y, (on p y).2.2⟩) rB (fun _ => pu) (fun k => (pw k).le) pη.le (fun _ => η₂) η₁ μ₁ (e₁.trans (g₁.trans (by norm_num))) e₃ (fun p => (f₂ p).1)
    (fun p => add_nonneg ((C p).vol_nonneg _) pe.le) (fun p => by linear_combination (gen p).le + θ * ((hδ₀ p).1 + hγ₂ p + u / 4 * (C p).vol_nonneg fun _ => u) + (he p).2) sM iM oM (by grw [rM, hk])
  refine ⟨V, h, d, s, cV, dV, sec, fun p => ?_, ?_⟩
  · have := ((all p).1 _ (hI.le p)).trans (inside p)
    rw [mul_assoc, mul_le_mul_iff_right₀ pμ, ec] at this
    linear_combination this + θ * (e₂ + η₄) + ξ₂
  have out := (all o).2 fun _ => ε - u
  have top := (C o).reach_le (fun j => ((sec j).num o).1) pθ.le fun _ => ε - u
  rw [show ((fun _ => ε - u) + (w + fun _ => u)) = w + fun _ => ε by ext; simp; ring] at out top
  rw [show ((fun _ => ε - u) + fun _ => u) = fun _ : Fin 2 => ε by ext; simp] at out
  have pW := (C o).vol_nonneg (w + fun _ => ε)
  grw [hk] at big
  have z : 0 ≤ (C o).span θ (fun _ => ε) (w + fun _ => ε) (fun y => B o y ⊔ (S.A o y).pow _) (Q.mod o M) := len_nonneg ..
  generalize (C o).span θ (fun _ => ε) (w + fun _ => ε) (fun y => B o y ⊔ (S.A o y).pow _) (Q.mod o M) = σ at *
  generalize (C o).reach θ (fun _ => ε - u) (w + fun _ => u) (s · o) = R at *
  replace out : (1 - γ) * σ ≤ S.μ * (R + b * θ) := by linear_combination out + σ * e₁ + S.μ * (θ * hu o + hξ o)
  exact le_of_mul_le_mul_left (by
    linear_combination big + (1 + 4 * γ) * out + 4 * γ * σ * g₁ + S.μ * (4 * γ * top + θ * (hγ' o + hγ o + pb.le / 2))) pμ

theorem Twigs.Slow.stage {X : Twigs Q} (slow : X.Slow) (pw : ∀ k, 0 < w k) {b} (pb : 0 < b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ k > 0, ∀ᶠ u in 𝓝[>] (0 : ℝ),
    ∃ a' > 0, ∃ γ > 0, ∃ δ > 0, ∀ N, ∀ θ ≥ 1, ∀ ξ > 0, ∀ᶠ η in 𝓝[>] 0, ∀ (U : Set Site) (q : Tuple C) (t a : Fin (N + 1) → Tuple C) (B), U.Countable →
      X.IsLine U θ η w q t a B → (∀ p, ∀ δ' ∈ Set.Icc δ δ⁻¹, (C p).Generates θ γ δ' w (a · p)) →
      ∀ (κ : Type) [Fintype κ] (G : Family C (Unit ⊕ κ)), Q.Near η G → (∀ p y, On U (G p y)) → ∀ r ∈ Set.Icc 0 θ,
      ∀ o l, (C o).Holds θ a' l w (q o) (fun y => related θ r (G o y)) → ∃ (V : Set Site) (h c s : Fin k → Tuple C), V.Countable ∧ Disjoint (allSites C) V ∧
        (∀ j, Q.IsSection V θ ξ (θ * u) (fun _ => u) w q (h j) (c j) (s j)) ∧
        (∀ p, ((C p).mean fun y => clip θ (values (h · p) y) (related θ r (G p y))) ≤ 4 * u * θ) ∧
        l - 4 * b * θ ≤ (C o).reach θ (fun _ => ε - u) (w + fun _ => u) (s · o) := by
  filter_upwards [slow w pw b pb, self_mem_nhdsWithin] with ε ⟨k₀, slow⟩ (pε : 0 < ε)
  obtain ⟨k, pk, hk⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop k₀)).exists
  have pV p {x} (h : 0 < x) := (C p).vol_pos (w := fun _ => x) fun _ => h
  refine ⟨k, pk, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun p => near_zero (g := fun _ => b / 2)
    (f := fun u => k * ((C p).vol (fun _ => ε) - (C p).vol (fun _ => ε - u) + (C p).vol (w + fun _ => ε) * u)) (by simp; positivity)] with u (pu : 0 < u) hu
  obtain ⟨γ', g', hγ'⟩ := exists_small (eventually_all.2 fun p => near_zero (f := fun x => (C p).vol (w + fun _ => ε) * (x * k)) (g := fun _ => b / 2) (by simp; positivity))
  obtain ⟨δ₀, pδ₀, hδ₀⟩ := exists_small (eventually_all.2 fun p => (near_zero (f := fun x => (C p).vol (w + fun _ => u + x + x))
    (g := fun _ => (C p).vol (w + fun _ => u) + (C p).vol (fun _ => u) * u / 4) (by simpa using mul_pos (pV p pu) pu)).and
      (near_zero (f := fun x => (C p).vol fun _ => ε + x) (g := fun _ => (C p).vol (fun _ => ε) + (C p).vol (fun _ => ε) * γ' / 2) (by simpa using mul_pos (pV p pε) g')))
  obtain ⟨ρ, pρ, hρ⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun p => eventually_ge_atTop ((C p).vol (w + fun _ => δ₀) / (C p).vol (fun _ => δ₀) + 1))).exists
  obtain ⟨c, pc, ec⟩ : ∃ c > 0, (ρ + 1) / c = u := ⟨(ρ + 1) / u, by positivity, by field_simp⟩
  obtain ⟨γ, g, g₁, hγ⟩ := exists_small ((near_zero (f := id) (g := fun _ => 1 / 2) (by simp)).and (eventually_all.2 fun p =>
    near_zero (f := fun x => x * ((C p).vol (w + fun _ => ε) * (3 * k + 7 * c + 9) + 1 + 4 * b)) (g := fun _ => b) (by simp; positivity)))
  obtain ⟨a', pa, γ₁, pγ₁, δ₁, pδ₁, slow⟩ := slow δ₀ pδ₀ (γ ^ 2) (by positivity)
  obtain ⟨γ₂, pγ₂, le, hγ₂⟩ := exists_small ((near_zero (f := id) (g := fun _ => γ₁) pγ₁).and (eventually_all.2 fun p =>
    near_zero (f := (· * (C p).vol 1)) (g := fun _ => (C p).vol (fun _ => u) * u / 4) (by simpa using mul_pos (pV p pu) pu)))
  have mem {x : ℝ} (p : 0 < x) : ∀ᶠ δ in 𝓝[>] 0, x ∈ Set.Icc δ δ⁻¹ := (near_zero (g := fun _ => x) p).and (tendsto_inv_nhdsGT_zero.eventually_ge_atTop x)
  obtain ⟨δ, pδ, m₁, m₂⟩ := exists_small ((mem pδ₁).and (mem pu))
  refine ⟨a', pa, γ₂, pγ₂, δ, pδ, fun N θ θ₁ ξ' pξ' => ?_⟩
  have pθ := one_pos.trans_le θ₁
  obtain ⟨ξ, pξ, ξ₁, ξ₂, hξ⟩ := exists_small ((near_zero (f := id) (g := fun _ => ξ') pξ').and ((near_zero (f := id) (g := fun _ => u * θ) (mul_pos pu pθ)).and
    (eventually_all.2 fun p => near_zero (f := fun x => (C p).vol (w + fun _ => ε) * (x + k * x)) (g := fun _ => b * θ / 2) (by simp; positivity))))
  obtain ⟨e, pe, e₁, e₂, e₃, he⟩ := exists_small (p := fun e => e ≤ γ ∧ 2 * e ≤ u ∧ (21 * (θ + 1) * e ≤ ξ ∧ 8 * (N + 1 : ℕ) * e ≤ ξ) ∧ ∀ p,
      e + (C p).vol (w + fun _ => ε) * e ≤ (C p).vol (fun _ => ε) * γ' / 2 ∧
      θ * e + 7 * (θ + 1) * e * (2 * (C p).vol ((fun _ => u) + w) + (C p).vol fun _ => u) ≤ θ * ((C p).vol (fun _ => u) * u / 4))
    ((near_zero g).and <| (near_zero (by simp; positivity)).and <| ((near_zero (by simp; positivity)).and (near_zero (by simp; positivity))).and <| eventually_all.2 fun p =>
      (near_zero (by simpa using mul_pos (pV p pε) g')).and (near_zero (by simpa [pθ] using mul_pos (pV p pu) pu)))
  filter_upwards [slow (N + 1) θ θ₁, X.product_line_bound pw δ₀ pδ₀ (u + δ₀) (by positivity) e pe, self_mem_nhdsWithin, near_zero (f := id) (g := fun _ => e) pe,
    near_zero (f := id) (g := fun _ => δ₀) pδ₀, near_zero (f := fun η => 4 * c * (Fintype.card (Fin (N + 1)) * η + η)) (g := fun _ => γ) (by simp; positivity),
    near_zero (f := fun η => 2 * (Fintype.card (Fin (N + 1)) * η + η)) (g := fun _ => u) (by simp; positivity)]
    with η slow few (pη : 0 < η) η₁ η₂ η₃ η₄ U q t a B cU ⟨lB, on, near, line⟩ gen κ _ G nG oG r hr o l holds
  obtain ⟨T, mT, dT⟩ := X.exists_frame cU δ₀ pδ₀
  obtain ⟨sol⟩ := slow U q t a B cU ⟨lB, on, near, line⟩ (fun p => (gen p _ m₁).trans' (by gcongr; exact le)) κ G nG oG r hr T mT dT o l holds
  obtain ⟨V, h, d, s, cV, dV, sec, rest⟩ := Twigs.IsLine.descend (X := X) ⟨lB, on, near, line⟩ (nG.lattice oG hr) sol mT cU dT (few T mT B lB · U cU (line _).1 dT (on _ · |>.1))
    (gen · _ m₂) pw pb pε pu g' pc g pθ pe pη hk hu hγ' hδ₀ hρ ec g₁ hγ hγ₂ ξ₂ hξ e₁ e₂ e₃ he η₁ η₂ η₃ η₄
  exact ⟨V, h, d, s, cV, dV, fun j => (sec j).mono subset_rfl ξ₁, rest⟩

end SteinbergForms.Canonical
