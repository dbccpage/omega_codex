import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.Main
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.ResidueFieldJets
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Rulings
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.CommonClass.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.CommonClass.ResidueFieldJets

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf Algebraicity₂

variable {K F : Ground} (O : Origin₃ K) {δ : ℝ}

theorem Origin₃.eventually_stage {A : ℕ} {P : Ball → Prop} (a : 1 ≤ A) (p : 0 < δ) (h : ∀ᶠ B in atTop, P B) :
    ∀ᶠ E in atTop, ∃ B, B.members = E ∧ P B ∧ O.Small B ∧ ∀ᶠ k in atTop, ∃ θ, ∀ {L} (f : K.Hom L), (O.map f).Stage B A δ k θ := by
  have large (c : ℝ) : ∀ᶠ k : ℕ in atTop, c ≤ k := tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨M, le, wide⟩ := ((eventually_ge_atTop A).and (large (A ^ 2 / δ))).exists
  obtain ⟨B, h⟩ := eventually_atTop.1 (h.and O.eventually_small)
  filter_upwards [O.eventually_hasTails (δ := δ / M) (div_pos p (mod_cast a.trans le)), eventually_ge_atTop B.members] with E ⟨C, short⟩ sub
  obtain ⟨β, short, b0, b1⟩ := (short.and (Ioc_mem_nhdsGT B.pos)).exists
  obtain ⟨h, small⟩ := h ⟨E, β, b0⟩ ⟨sub, b1⟩
  refine ⟨_, rfl, h, small, ?_⟩
  filter_upwards [eventually_ge_atTop M, large (β⁻¹ ^ C), large (6 * Varieties.trimConst ^ 2), large (4 / δ), eventually_all.2 fun i => large (1 + (K.S.cls (O.prod E)).1 i)]
    with k mk ck tk dk deg
  have ⟨_, _, _⟩ := And.intro (show 0 < k by omega) (And.intro small.weight_pos (two_pos.trans_le Varieties.two_le_trimConst))
  obtain ⟨θ, t0, thin⟩ := Degree.exists_small (fun θ => θ * (2 * (k + k * k ^ 22) + θ)) (b := ((1 / k ^ 2) ^ 2 / Varieties.trimConst) ^ 2 / 3 * O.weight ⟨E, β, b0⟩)
    (by simp only [zero_mul]; positivity)
  refine ⟨θ, fun f => ⟨small.map f, fun i => ?_, ⟨a, tk, (div_le_iff₀' p).1 dk⟩, t0, by rwa [small.proper.weight_map], M, le, mk, (div_le_iff₀ p).1 wide, _, ck, short b0 f⟩⟩
  rw [O.prod_map, Balls.sysMap_eq]
  exact le_of_eq_of_le (congrArg (1 + ·.1 i) (f.change.cl_cls (O.fixed_prod E)).symm) (deg i)

theorem exists_shared₃ (e : K.Hom F) {a D} {δ : ℝ} (n : Nef (a, D)) (n' : Nef (a, -D)) (p : 0 < δ) :
    ∀ᶠ E in atTop, ∃ C > 0, ∀ᶠ k in atTop, ∃ ε > 0, ∀ (Q : Residue e) (γ), Nef γ → dist (Q.near.cl γ) (Q.far.cl (a, D)) ≤ ε →
      Nonempty (Shared₃ O Q (a + 1, D) δ E C k) := by
  have large (c : ℝ) : ∀ᶠ k : ℕ in atTop, c ≤ k := tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  have up {D} (n : Nef ((a, D) : F.S.SystemClass₂)) : Nef ((a + 1, D) : F.S.SystemClass₂) := by simpa using n.add (F.S.nef_rulings zero_le_one)
  have a0 : ∀ i, 0 ≤ a i := n.fst_nonneg
  obtain ⟨η, ⟨e0, e1⟩, ε, ⟨p0, p1⟩, far⟩ := (O.map e).eventually_remembers (δ := δ / 5) (up n) (up n')
    (by have := n.norm_snd_sq_le; simp only [dot_self, Pi.add_apply, Pi.one_apply] at this ⊢; linarith [a0 0, a0 1]) (by simpa using a0) (by positivity)
  obtain ⟨A, a1, top⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun i => large (a i + 1 + 1))).exists
  filter_upwards [O.eventually_stage a1 e0 far]
  rintro _ ⟨B, rfl, far, small, stage⟩
  obtain ⟨C, c1, c2, c3, c4⟩ := ((eventually_ge_atTop 22).and ((large (Varieties.trimConst * A)).and ((large (2 / B.radius)).and
    (large (dot (K.S.cls (O.prod B.members)) (K.S.cls (O.prod B.members)) / (B.radius * O.weight B)))))).exists
  refine ⟨C, by omega, ?_⟩
  filter_upwards [far, stage, eventually_ge_atTop (7 * A), large (20 * A / δ)] with k far ⟨θ, stage⟩ k1 k2
  have ⟨k0, t0⟩ := And.intro (show 0 < k by omega) (stage e).pos
  obtain ⟨r, r0, r1, r2, r3⟩ : ∃ r > 0, r ≤ ε ∧ r ≤ θ / 48 / k ^ 22 ∧ r ≤ δ / 5 := ⟨min ε (min (θ / 48 / k ^ 22) (δ / 5)), by positivity, by simp⟩
  obtain ⟨X, x, near⟩ := (up n).exists_near r0
  refine ⟨r, r0, fun Q γ nef close => ?_⟩
  obtain ⟨X', x', near'⟩ := (nef.add (Q.N.S.nef_rulings zero_le_one)).exists_near r0
  have iso {L M : Ground} (f : L.Hom M) (α) : ‖f.cl α‖ = ‖α‖ := by simp [Prod.norm_def]
  replace close : ‖Q.near.cl (Q.N.S.cls X') - Q.far.cl (F.S.cls X)‖ ≤ r + r + r := le_of_eq_of_le (congrArg _ (by ext <;> simp <;> ring))
    (norm_sub_le_of_le (norm_add_le_of_le ((iso Q.near _).trans_le near'.le) ((dist_eq_norm ..).ge.trans close)) ((iso Q.far _).trans_le near.le))
  have d (i) : _ ≤ a i + 1 + r := x.deg_le near.le i
  obtain ⟨u, G, pos, lim, g, norm, size, var, terms⟩ := exists_near_terms₃ Q small stage x x' (fun i => by linarith [d i, top i]) (fun i => by
    have : (Q.N.S.cls X').1 i - (F.S.cls X).1 i ≤ _ := le_of_abs_le ((norm_le_pi_norm _ i).trans ((norm_fst_le _).trans close))
    linarith [d i, top i, x.cls_fst i, x'.cls_fst i]) (by linear_combination k ^ 22 * close + 3 * (le_div_iff₀ (by positivity)).1 r2)
    (far (stage e) top x (near.trans_le r1))
  rify at k1 a1
  refine ⟨u, pos, lim, k ^ 22, Nat.le_self_pow (by simp) k, Nat.pow_le_pow_right k0 c1, G, g, size, norm.mono (by push_cast; linear_combination k ^ 22 * c2),
    fun {β} b0 b1 => ?_, terms.mono fun n ⟨Y, y, y'⟩ => ?_⟩
  · have lt : β < B.radius := by have := B.pos; linear_combination β * (div_le_iff₀ B.pos).1 c3 + B.radius * b1 + b0
    exact (var ⟨_, β, b0⟩ ⟨le_rfl, lt.le⟩ lt).trans (add_le_add (mul_le_mul_of_nonneg_right c4 b0.le) (by field_simp; linarith))
  have u0 := pos n
  have s : (0 : ℝ) < k ^ 22 * u n := by positivity
  refine ⟨(k ^ 22 * u n : ℝ)⁻¹ • F.S.cls Y, (nef_cls Y).smul (by positivity), (norm_sub_le_norm_sub_add_norm_sub _ (F.S.cls X) _).trans ?_, ?_⟩
  · rw [← inv_smul_smul₀ s.ne' (F.S.cls X), ← smul_sub, inv_smul_smul₀ s.ne', norm_smul_of_nonneg (by positivity)]
    grw [y, near, r3]
    field_simp
    nlinarith [(div_le_iff₀ p).1 k2]
  · rw [map_smul, Nat.cast_pow, ← smul_sub, norm_smul_of_nonneg (by positivity)]
    grw [y']
    field_simp
    linarith

end RankTwoForms
