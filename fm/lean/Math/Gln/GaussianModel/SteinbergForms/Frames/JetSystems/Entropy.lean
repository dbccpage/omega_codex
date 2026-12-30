import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.Entropy.InducedInclusions
import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.Entropy.FrameHulls
import Gln.GaussianModel.MaassForms.Variety.Degree.ProductDistribution

noncomputable section

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {T : Frame Ω G P} {E E' α β ψ : Cell G} {N A B N' A' B' C Q : Ω.Sub Unit} {X Y Z X' Y' Z' : Sys Ω} {ε δ w σ τ : ℝ}

variable (v)

theorem jetVar_nonneg (E X) : 0 ≤ v.jetVar E X := div_nonneg (v.acts_nonneg ..) (Sys.rank_nonneg X)

theorem jetVar_mul_le (e : S.IsCell E) (x : X.Over v.const v.field) (y : Y.Over v.const v.field) :
    v.jetVar E (X * Y) ≤ v.jetVar E X + v.jetVar E Y := by
  obtain ⟨N, A, N', A', R, -, oN, oA, oN', oA', rfl, rfl⟩ := X.exists_pair Y
  have ⟨n, a, p⟩ := Sys.over_sys.1 x
  have ⟨n', a', p'⟩ := Sys.over_sys.1 y
  have h := v.acts_mul e a n' a' ((On R).inf oN oA) oA oN' oA'
  have k := v.acts_mul e a' n a ((On Rᶜ).inf oN' oA') oA' (by rwa [compl_compl]) (by rwa [compl_compl])
  simp only [pow_unit] at h k
  rw [inf_comm _ N, sup_comm A'] at k
  rw [sys_mul oN oA oN' oA', jetVar_sys e (v.field.sup a a'), jetVar_sys e a, jetVar_sys e a', excess_inf_sup_of_on_compl₂ oN oA oN' oA', Degree.kernel_mul oN oA oN' oA']
  grw [v.acts_sup_le e (v.field.sup a a'), h, k]
  exact le_of_eq (by field_simp)

theorem jetVar_pow_le (e : S.IsCell E) (x : X.Over v.const v.field) (m : ℕ) : v.jetVar E (X ^ m) ≤ m * v.jetVar E X := by
  induction m with
  | zero => rw [_root_.pow_zero, Sys.one_def, jetVar_sys e v.field.bot]; simp [v.acts_bot e v.field.bot]
  | succ m h => rw [_root_.pow_succ]; push_cast; linarith [v.jetVar_mul_le e (x.pow m) x]

theorem jetEnt_nonneg (E X) : 0 ≤ v.jetEnt E X := intervalIntegral.integral_nonneg zero_le_one fun _ t =>
  div_nonneg (Real.iInf_nonneg fun _ => add_nonneg (exc_nonneg ..) (mul_nonneg (inv_nonneg.2 t.1) (v.acts_nonneg ..))) (Sys.rank_nonneg X)

theorem jetEnt_le_mul (e : S.IsCell E) (x : X.Over v.const v.field) (y : Y.Over v.const v.field) : v.jetEnt E X ≤ v.jetEnt E (X * Y) :=
  jetEnt_le_of_into e x (x.mul y) (into_mul v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) X y)

theorem exists_into_jets (p : 0 < ε) : ∃ δ > 0, ∀ {E} {X Y Z X' Y' Z' : Sys Ω}, S.IsCell E → X.Over v.const v.field → Y.Over v.const v.field →
    Z.Over v.const v.field → Into v.const δ X Y → v.jetEnt E (Z * Y) ≤ v.jetEnt E Z + δ → v.IsJetSys E Z Z' → v.IsJetSys E (Z * X) X' →
      v.IsJetSys E (Z * Y) Y' → Into v.const ε Z' X' ∧ Into v.const ε X' Y' := by
  refine ⟨ε / 8, by positivity, fun {E X Y Z X' Y' Z'} e x y z i gain jz jx jy => ?_⟩
  obtain ⟨W, w, exact, there, back⟩ := JetsInto.exists_exact (δ := 3 * ε / 8) e x y z i (by linarith)
  have lo := v.jetEnt_le_mul e z w
  have hi := jetEnt_le_of_into e (z.mul w) (z.mul y) (exact.mul_left Z)
  have a : v.JetsInto E (ε / 8) Z (Z * W) :=
    .of_jetEnt e z (z.mul w) (into_mul v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) Z w) (by linarith)
  have b : v.JetsInto E (ε / 8) (Z * W) (Z * Y) := .of_jetEnt e (z.mul w) (z.mul y) (exact.mul_left Z) (by linarith)
  exact ⟨a.trans e back (z.mul w) jz jx ε (by linarith), there.trans e b (z.mul w) jx jy ε (by linarith)⟩

theorem thin_has_jets (p : 0 < ε) : ∃ δ > 0, ∀ {ψ : Cell G} {w : Width}, S.nhd ∈ 𝓝ˢ ψ.supp → ψ ≠ 0 → (2 * S.bound) • ψ.peak ≤ w →
    ∀ᶠ β in G.thin, ∀ {X Y Z : Sys Ω}, v.Has δ w β X → Z.Over v.const v.field → v.jetEnt ψ (Z * X) ≤ v.jetEnt ψ Z + δ →
      v.IsJetSys ψ (Z * X) Y → v.Has ε w ψ Y := by
  obtain ⟨δ, δ0, tight⟩ := v.exists_into_jets (half_pos p)
  refine ⟨_, half_pos δ0, fun {ψ w} u n wide => ?_⟩
  have e : S.IsCell ψ := ⟨subset_of_mem_nhdsSet u, n⟩
  obtain ⟨φ, i, small, peak, area⟩ := ψ.exists_outside u (lt_min (peak_pos.2 n).least (mul_pos (div_pos p (by norm_num : (0 : ℝ) < 5)) e.pos))
  grw [min_le_right] at area
  filter_upwards [i.margin_left, Cell.tendsto_star_thin.eventually S.thin_isCell, Cell.tendsto_area_thin.eventually_le_const e.pos]
    with β g b tiny X Y Z has z ent j
  have x := has.over
  obtain ⟨T, m, rfl, f, into⟩ := has.into δ (half_lt_self δ0)
  have pad := v.over_pad m f has.ne_zero
  have fits : S.Fits T φ := ⟨f.mem, small, fun k => by
    have := (peak k).trans (add_le_add_right ((min_le_left ..).trans (ψ.peak.least_le k)) _)
    have w : 2 * S.bound * ψ.peak k ≤ _ := wide k
    exact le_trans (show S.bound * φ.peak k ≤ _ by nlinarith [S.bound_pos]) w⟩
  obtain ⟨Z', a⟩ := v.exists_isJetSys e z
  obtain ⟨U, a'⟩ := v.exists_isJetSys b z
  obtain ⟨M, k⟩ := v.exists_isJetSys e (z.mul pad)
  have free := v.into_jets_mul_pad (ε := ε / 2) m fits f b e g i.le tiny
    (by linarith [(div_le_iff₀ e.pos (a := 1 + ε / 5) (b := φ.area)).2 (by linarith)]) z a' k
  replace fits := fits.mono i.le
  simpa using (has_pad m fits n).trans ((v.into_bundle m fits n (a'.over b z)).trans (free.trans
    (tight e pad x z into (by linarith) a k j).2)) (j.over e (z.mul x))

end SteinbergForms.Variety.Var
