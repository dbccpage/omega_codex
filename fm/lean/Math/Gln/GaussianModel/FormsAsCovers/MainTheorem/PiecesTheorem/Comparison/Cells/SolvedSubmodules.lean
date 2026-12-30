import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.AgreeingCells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LengthError

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Maass Summit.Prime.Strong Yoneda
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Fibres.Finer.FibreRefinement (AgreeOnGerms IsBoundedField AllFit germWindow)

local notation "Cvx" => Grand.Limit.IsConvex
variable {𝔽 P : Type} [OpField 𝔽] [Limit.Divisors P] {d n : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} [Consts 𝕐.C 𝔽] [Serves 𝕐.C 𝔽] {𝕊 : Exchange 𝕐.C 𝔽}
  {𝕋 : NearSectionPair H 𝕊} {B : Ground} {A A' : B.Tame tripleUltrafilter} {o : Deg H}

omit [NeZero d] in
open Model Model.Over CategoryTheory in
theorem matrix_within {T : NearSectionPair H 𝕊} {N : Sites T A} (within : N.Within A') {M M' : 𝕐.Mod H} {L : Flat fun _ => M} {L' : Flat fun _ => M'} {a k l} {U : T.Sited L N.order a k}
    {V : T.Sited L' N.order a l} {f : M ⟶ M'} {Z} (h : NearSectionPair.IsMatrix f U.1 V.1 Z) (t : IsTaut M) (t' : IsTaut M') (g : T.Generates L a) (g' : T.Generates L' a) :
    ∀ i j, N.Φ (Z i j) ∈ Set.range A'.ι := Link.Near.tame (N := within.link) fun ε p => by
  obtain ⟨ρ, z, lt⟩ := exists_rat_btwn (div_pos p three_pos)
  obtain ⟨n, pos, x, y⟩ := ((eventually_gt_atTop 0).and (((g.tendsto_dim U.1).eventually_lt_const (lt_add_of_pos_left _ z)).and
    ((g'.tendsto_dim V.1).eventually_lt_const (lt_add_of_pos_left _ z)))).exists
  rw [div_lt_iff₀ (by positivity), ← area_diag n.cast_nonneg, ← Rat.cast_natCast] at x y
  obtain ⟨_, _, _, w, base, c, -, first, -⟩ := U.low ((T.Rk_letters L ..).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dim_nonneg).2 x))
  obtain ⟨_, _, _, _, -, c', low, -, last⟩ := V.low ((T.Rk_letters L' ..).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dim_nonneg).2 y))
  obtain ⟨_, e, -⟩ := h.exists_matrix_map_image_eq t t' fun i => (U.mem (base i)).1
  replace first := first.mul Z
  rw [h.one, ← Matrix.mul_assoc, e] at first
  obtain ⟨W, e⟩ := Link.exists_tame (N := within.link) (x := V.one) fun _ _ => within.const _
  exact (((Link.Near.frac (N := within.link) (ε := 0) ⟨W, by rw [e, sub_self, Mx.rk_zero]⟩ last).frac
    (V.coords.obeys.frac_frame (T.isRow L' a) (c · · |>.poly) _ (c' · · |>.poly) low)).frac first).imp fun _ l => by linarith

omit [NeZero d] in
theorem map_within {N : Sites 𝕋 A} (within : N.Within A') {M M' : 𝕐.Mod H} {L : Model.Over.Flat fun _ => M} {L' : Model.Over.Flat fun _ => M'} {a k l} {R : N.Row L a k} {R' : N.Row L' a l}
    {f : M ⟶ M'} {Z} (h : NearSectionPair.IsMatrix f R.1.1 R'.1.1 Z) (t : Model.Over.IsTaut M) (t' : Model.Over.IsTaut M') {x : Matrix _ _ (Op A.L)}
    (e : x.map A.ι = (R'.U.map (emb (Up 𝕐.C) (Up 𝔽)) * Z * R.V.map (emb (Up 𝕐.C) (Up 𝔽))).map N.Φ) (r c) : A.ι (x r c) ∈ A'.ι.toRingHom.range := by
  rw [← Matrix.map_apply (f := A.ι) (M := x), e, Matrix.map_mul, Matrix.map_mul]; simp only [Matrix.mul_apply]
  exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (Subring.sum_mem _ fun i _ => Subring.mul_mem _ (within.const _) (matrix_within within h t t' R.generates R'.generates i j)) (within.const _)

theorem isOver_one {ι : Type} [Fintype ι] [DecidableEq ι] {𝔸 : ι → Window 𝕏.self H d} {R Q : Inner 𝕐 H A} {g : ι → Deg H}
    (F : Q.Folding fun l : Finset (Fin (d + 1)) × ι => g l.2 + l.1.card • (𝔸 l.2).h) {π : R.Map Q} {φ : Op A'.L →ₒ Op A.L} (val : ∀ x, A.ι (φ x) = A'.ι x)
    (consts : ∀ u : _ → B.E, (∀ q, u q ∈ B.consts) → UltraPower.mk tripleUltrafilter u ∈ Set.range A'.ι) (entries : ∀ a : Deg H, Cvx a.1 → ∀ r c, A.ι (π.app a r c) ∈ Set.range A'.ι) :
    F.IsOver π φ 1 := fun i r c => by
  have down {x} (m : A.ι x ∈ Set.range A'.ι) : x ∈ φ.toRingHom.range := m.imp fun _ e => A.ι.injective ((val _).trans e)
  rw [one_smul, Matrix.mul_apply]
  refine φ.toRingHom.range.sum_mem fun j _ => Subring.mul_mem _ (down ?_) (down (entries _ (F.isConvex i) j c))
  obtain ⟨x, e⟩ := (F.const ⟨i, j⟩).1
  obtain ⟨u, k, m⟩ := Q.κ_mem x
  exact Set.mem_of_eq_of_mem ((congrArg A.ι e).symm.trans k) (consts u m)

open FormsAsCovers.Tuples FormsAsCovers.Labels in
theorem exists_kernel_in {V : Tuple A} {σ : SitedFieldEmbedding A'.L A.L} {Y T} (h : V.IsSubOn T (σ Y)) : ∃ T x, (OpHom.ofFEmb σ x).ker = σ Y ∧ V.IsKernel T (OpHom.ofFEmb σ x) := by
  have d₁ := Set.disjoint_left.1 B.disjoint; have d₂ := Set.disjoint_left.1 h.2
  have on : On (B.rows ∪ T) Y := σ.on_iff.1 h.lies
  obtain ⟨x, rfl, l⟩ := exists_ker (B.countable.mono Set.subset_union_right) (On.mono on (by clear * - d₁ d₂; grind))
  obtain ⟨S, sub, few, l⟩ := l.exists_countable
  have ker : (OpHom.ofFEmb σ x).ker = σ x.ker := Op.ker_map (x := x) σ.toHom
  exact ⟨T ∪ S \ B.rows, x, ker, h.1.union (few.mono Set.sdiff_subset), Set.disjoint_left.2 (by clear * - d₂ sub; grind), (OpHom.ofFEmb σ).lies_iff.2 (l.mono (by clear * -; grind)),
    fun a m k => ker ▸ h.keeps a m (k.mono (by simp))⟩

set_option maxHeartbeats 1600000 in
theorem eventually_solved (d K : ℕ) [NeZero d] (wide : Generic.reach d ≤ K + 2 * d + 2) {C : ℝ} (C0 : 0 ≤ C) : ∀ᶠ n : ℕ in atTop, ∃ (W₀ : ℕ) (E₀ : ℝ), ∀ [NeZero n] {B : Ground}
    {𝔽 P ι : Type} [OpField 𝔽] [Limit.Divisors P] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} [Generic.HasStandard (𝕏.self.all.axes H)] [Generic.HasStandard (𝕐.all.axes H)]
    [Consts 𝕐.C 𝔽] [Serves 𝕐.C 𝔽] {𝕊 : Exchange 𝕐.C 𝔽} {𝕋 : NearSectionPair H 𝕊} {A A' : B.Tame tripleUltrafilter} {N : Sites 𝕋 A} {M : 𝕐.Mod H} {flat : Model.Over.Flat fun _ => M} {o : Deg H} {k : Deg H → ℕ}
    {R : ∀ a : Deg H, Cvx a.1 → N.Row flat (a + o) (k a)} [Fintype ι] [DecidableEq ι] {𝔸 : ι → Window 𝕏.self H d} {Q : Inner 𝕐 H A} {g : ι → Deg H}
    {F : Q.Folding fun l : Finset (Fin (d + 1)) × ι => g l.2 + l.1.card • (𝔸 l.2).h} {p : Q.Poles N.splits} {f f₀} {Θ : Ray 𝕏.self H n} [Algebra ℚ (Op A.L)] [Algebra ℚ (Op A'.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {W} {l L ε : ℝ} (S : (F.under (.root 𝕐)).Term (p.under (.root 𝕐)) ((Sites.inner R).under (.root 𝕐)) f₀ Θ W)
    (π : (Sites.inner R).Map Q) (Ξ : Θ.Above 𝕐) {O : ∀ c, CellChoice f₀ c} (μ : ∀ c, (O c).StrongRankData K Θ.D C l L ε Θ.Φ) (ρ : ∀ c, (S.weak (O c)).FiniteModuleReading (K + 2 * d + 2)) {V : Tuple A} {m}
    {D : V.SharedSiteConstants m} {C₁ E δ : ℝ} (t : D.tuple.Test C₁) {σ : SitedFieldEmbedding A'.L A.L} {c c' X}, AgreeOver N o Ξ.ray A' (cond · c c') → Model.Over.IsTaut M → Model.Over.IsRegular M →
    (Sites.inner R).IsReady N.splits f Ξ.ray → (∀ x, f x ∈ B.consts) → W₀ ≤ W → S.π.app = π.app → (∀ x, A.ι (OpHom.ofFEmb σ x) = A'.ι x) → F.IsOver π (OpHom.ofFEmb σ) 1 →
    ε ∈ Set.Ioc 0 1 → 0 ≤ l → S.tuple.ops ⊆ V.ops → S.tuple.d = V.d → (∀ x ∈ F.ops p, x ∈ V.ops) →
    (∀ c X Y, t.t c X Y = -(μ c).τ (-1) ((ρ c).mod (S.sub (O c) Y) (S.sub (O c) X)) / E) → E₀ ≤ E → 2 ≤ C₁ → V.irr ⊤ + ε ≤ δ → D.tuple.IsSub X → σ.range X →
    t.val c' X ≤ t.val c X + C₁ * D.tuple.irr X + δ := by
  filter_upwards [eventually_agreeing d K wide C0] with n ⟨W₀, E₀, main⟩
  refine ⟨W₀, max E₀ 1, ?_⟩
  intro _ B 𝔽 P ι _ _ 𝕏 𝕐 H _ _ _ _ 𝕊 𝕋 A A' N M flat o k R _ _ 𝔸 Q g F p f f₀ Θ _ _ _ W l L ε S π Ξ O μ ρ V m D C₁ E δ t σ c c' X agree taut reg ready mem large same val one small l0 ops diff
    letters eq big two slack ⟨_, sub⟩ low
  obtain ⟨X, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 low
  obtain ⟨T, z, e, kernel⟩ := exists_kernel_in sub
  have ker : S.tuple.IsKernel T (OpHom.ofFEmb σ z) := ⟨kernel.1, kernel.2, kernel.3, fun x m => kernel.4 x (ops m)⟩
  replace main := main S π Ξ (c := (cond · c c')) (O := fun _ => O _) (fun _ => μ _) (fun _ => ρ _) agree taut reg ready mem large same val one ⟨z, rfl⟩ ker
    ⟨(kernel.2.mono_left Set.subset_union_left).subset_compl_right, kernel.3, fun x m l => keeps_ker.1 (kernel.4 x (letters x m) l)⟩ small l0
  have value (c : B.Cell tripleUltrafilter) : t.val c (σ X) = t.t c ⊥ (c.space (A.ι (OpHom.ofFEmb σ z))) := by
    rw [← t.on_limit .bot (kernel.cellKoszulLength_bot_eq_irr_ker N.splits c).1 bot_le, c.limit_space A N.splits, ← e, ← Ground.Cell.map_emb, Op.ker_map]
    exact congrArg (t.on c · _) ultralimit_bot.symm
  have i₁ := ker.irr_nonneg' N.splits c; have i₀ := S.tuple.kernel_zero.irr_nonneg' N.splits c
  rw [Tuple.ker_zero'] at i₀
  rw [show S.tuple.irr = V.irr by unfold Tuple.irr; rw [diff]] at main i₀ i₁
  rw [e] at main i₁
  have last {a b x y r s : ℝ} (p : |a - b| ≤ E₀ * (x + y + ε)) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (r0 : 0 ≤ r) (s0 : 0 ≤ s) (half : s ≤ 2⁻¹) (le : y + ε ≤ δ) :
      -b / E ≤ -a / E + C₁ * ((1 - s) * x + s * r) + δ := by
    have ε0 := small.1
    have k : (a - b) / E ≤ x + y + ε := (div_le_iff₀' (one_pos.trans_le (le_of_max_le_right big))).2
      ((le_of_abs_le p).trans (mul_le_mul_of_nonneg_right (le_of_max_le_left big) (by positivity)))
    have l : x / 2 ≤ (1 - s) * x + s * r := by linarith only [mul_nonneg s0 r0, mul_le_mul_of_nonneg_right half x0]
    rw [sub_div] at k; rw [neg_div, neg_div]; linarith only [k, le, mul_le_mul two l (by positivity) (zero_le_two.trans two)]
  rw [value, value, eq, eq, D.irr_eq (D.isSub_iff.1 ⟨_, sub⟩)]
  exact last main i₁ i₀ (rk_nonneg _) (by positivity) (inv_anti₀ two_pos (le_add_of_nonneg_left m.cast_nonneg)) slack

end FormsAsCovers.Summit.Prime.Inner.Folding
