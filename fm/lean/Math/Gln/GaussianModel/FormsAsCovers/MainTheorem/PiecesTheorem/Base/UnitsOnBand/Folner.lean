import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.CokernelBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.BandEquation
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Laurent Lin.Sub Filter Topology MeasureTheory
open Grand.Volume (Exact)

section
variable {L L' Ω : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] {Y Z : GaussianFoundations.Flow} {e : GaussianFoundations.Curve L Y} {c : GaussianFoundations.Curve L' Z}
  [RegularDivisors L] [MovingDivisors e] [Graphs e] [PurePlaces e] [GraphHeights e] [GraphBoxes e] [RegularDivisors L'] [MovingDivisors c] [Graphs c] [PurePlaces c]
  [GraphHeights c] [GraphBoxes c] [Products Ω] (D : Doubled Ω c) [Exact D.k] {φ : Y → ℝ} {X : Ω.Sub Unit} {ε ρ : ℝ} {A : L.Sub Unit}
local notation "𝔸" => funs c

set_option backward.isDefEq.respectTransparency false in
theorem exists_values (a : e.Alg A) (bdl : Bdl A) (pos : 0 < ε) :
    ∃ δ > 0, ∀ (F : Factor e.square) ⦃α⦄, On F.sitesᶜ A → Thin δ 1 α → F.width * exc (F.Γ A) (A ⊔ F.K α) ≤ ε * mass α := by
  obtain ⟨δ, d, h⟩ := e.exists_drift_le a pos
  refine ⟨δ / 2, half_pos d, fun F α off thin => ?_⟩
  have c := F.const_Γ A
  obtain ⟨y, fine, m, n, v, small⟩ := ((Curve.fine (c := e)).and <| (e.eventually_dom (e.alg_of_const c)).and <| (e.eventually_dom a).and <| (eventually_comap.1 F.val_K).and <|
    e.excMod_graph_le a a thin.1 fun σ p => h _ (by rw [← dist_inv_inv, inv_inv, inv_one]; linarith [thin.3 p.ne']) _ (by linarith [thin.2 σ])).exists
  obtain ⟨k, v⟩ := v ⟨y, fine⟩ rfl α thin.1
  have up := F.excess_le_length (e.square.alg_reg a) bdl off (y.const A) (y.on off) 0 (e.square.graph ⟨y, fine⟩ α)
  rw [zero_add, show F.van 0 = ⊤ by simp, inf_top_eq, ← v] at up
  change F.width * exc (F.Γ A) (y A ⊔ y (F.K α)) ≤ Graphs.excMod (Subtype.val (e.square.graph ⟨y, fine⟩ α)) A (y A) at up
  rw [e.square_graph _ thin.1, ← y.map_const c, ← y.emb.map_sup n k, y.emb.exc_apply_apply m (Class.sup _ n k)] at up
  exact up.trans small

namespace CurveEmbeddingData
variable {k : FactorDiagonalFamily e} (g : CurveEmbeddingData k c)

theorem translate_row (n u) (a : IsProfile φ) : translate c u (g.row n φ) = g.row n (Y.shift (g.q u) φ) :=
  (𝔸).incl.eq_iff.1 ((incl_translate ..).trans (by rw [g.incl_row n a, g.incl_row n (a.shift _)]; exact g.tr n u a))

theorem exists_translates (x : D.plane.B X) (p : IsProfile φ) (n i) (m : ℕ) : ∃ ψ, IsProfile ψ ∧ mass ψ = mass φ + m * mass (k.α i) ∧
    rk (X ⊓ D.leg false (g.row n φ)) ≤ rk (X ⊓ D.leg false (g.row n ψ)) + m * exc X (D.leg true (g.row n (k.α i))) := by
  induction m with
  | zero => exact ⟨φ, p, by simp⟩
  | succ m ih =>
    obtain ⟨ψ, q, eq, le⟩ := ih
    have a := (k.diagonal i).thin.1
    obtain ⟨u, far⟩ := g.q.surjective.exists.1 (exists_distant q a)
    refine ⟨_, q.add (a.shift (g.q u)), by rw [mass_add q (a.shift _), mass_shift, eq]; push_cast; ring, ?_⟩
    have := (excess_mono₃ (inf_le_left (b := D.leg false (g.row n ψ))) le_rfl).trans ((D.val u).excess_spec_le X (D.leg true (g.row n (k.α i))))
    rw [show D.val u X = X from (D.extends_val u).fast x, show D.val u (D.leg true _) = D.leg false (g.row n (Y.shift (g.q u) (k.α i))) from ((D.extends_val u).slow _).trans
      (congrArg (D.leg false ·) (g.translate_row n u a)), excess_eq_rank_sub_rank_inf₂, inf_assoc,
      show D.leg false (g.row n ψ) ⊓ D.leg false (g.row n _) = D.leg false (g.row n (ψ + Y.shift (g.q u) (k.α i))) from
        ((congrArg (g.leg D false ·) (K_add _ q (a.shift _) far)).trans ((g.leg ..).map_inf (g.mem_K n q) (g.mem_K n (a.shift _)))).symm] at this
    push_cast; linarith

theorem corank_le {Q : Ω.Sub Unit} {K : (𝔸).lin.Sub Unit} {n i : ℕ} (h : Nice φ) (heavy : 0 < mass φ) (z : 0 ≤ ρ) (wide : mass φ + ρ + mass (k.α i) ≤ n) (x : D.plane.B X)
    (q : D.plane.B Q) (bdl : Bdl A) (r : rk K = rk A) (o : On (k.F n).sitesᶜ K) (o' : On (k.F n).sitesᶜ X) (onto : X ⊔ D.leg true K = ⊤) (pos : 0 ≤ ε)
    (val : exc Q (D.leg true (g.row n (k.α i) ⊔ K)) ≤ ε * (1 - rk (g.row n (k.α i))))
    (sec : ∀ ψ, IsProfile ψ → (n + 1) * rk (Q ⊓ D.leg false (g.row n ψ)) = h0 ⊥ A (n + 1 - mass ψ)) :
    (n + 1) * (1 - rk (D.leg false (g.row n φ) ⊔ (Q ⊔ X))) ≤ ht A + h0 ⊥ A ρ - (ρ - mass (k.α i)) * rk (X ⊓ D.leg true K) + (mass φ + mass (k.α i)) * ε := by
  have a := (k.diagonal i).thin.1; have μ := (k.diagonal i).mass_pos
  obtain ⟨χ, p, eq, top⟩ : ∃ χ, IsProfile χ ∧ mass χ = n + 1 - (mass φ + ρ) ∧ D.leg false (g.row n φ) ⊔ D.leg false (g.row n χ) = ⊤ := by
    obtain ⟨u, far⟩ := exists_distant h.1 h.1
    have p := (h.1.shift u).smul (div_nonneg (show 0 ≤ n + 1 - (mass φ + ρ) by linarith) heavy.le)
    refine ⟨_, p, by simp [heavy.ne'], ((g.leg D false).map_sup (g.mem_K n h.1) (g.mem_K n p)).symm.trans ?_⟩
    rw [← (k.F n).K_inf h.1 p ((mass_mono (h.1.sup p) (h.1.add p) (sup_le (le_add_of_nonneg_right p.1) (le_add_of_nonneg_left h.1.1))).trans
      (by simp [mass_add h.1 p, heavy.ne', k.width]; linarith)), show φ ⊓ _ = 0 from le_antisymm (fun σ => by obtain e | e := far σ <;> simp [e]) (h.1.inf p).1]
    simp
  obtain ⟨m, lo, hi⟩ : ∃ m : ℕ, m * mass (k.α i) ≤ mass φ ∧ mass φ < (m + 1) * mass (k.α i) :=
    ⟨_, (le_div_iff₀ μ).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ μ).1 (Nat.lt_floor_add_one _)⟩
  obtain ⟨ψ, s, big, few⟩ := g.exists_translates D (Class.inf _ q x) p n i (m + 1)
  have ind {X : Ω.Sub Unit} (o : On (k.F n).sitesᶜ X) := (On.indep_compl ((D.leg true).on (g.on_row n a)) o).symm
  have cell : exc (Q ⊓ X) (D.leg true (g.row n (k.α i))) ≤ (1 - rk (g.row n (k.α i))) * (rk (X ⊓ D.leg true K) + ε) := by
    have u := inf_join_pow (ind ((D.leg true).on o)) (ind o'); have v := exc_sup_pow_of_indep (ind (Class.inf _ ((D.leg true).on o) o')) (ind (Class.bot _))
    simp only [pow_unit, bot_sup_eq, excess_bot₂, Emb.rk_eq] at u v; rw [Hom.map_sup, sup_comm] at val
    have s := excess_mono₃ (le_refl (Q ⊓ X)) ((inf_le_inf_left _ (le_sup_left (a := X))).trans_eq u)
    have t := excess_inf_right_le Q (D.leg true K ⊔ D.leg true (g.row n (k.α i))) X
    have := excess_triangle₄ (Q ⊓ X) (D.leg true K ⊓ X ⊔ D.leg true (g.row n (k.α i))) (D.leg true (g.row n (k.α i)))
    rw [inf_comm X]; rw [exc.eq_1 (_ ⊔ _), sup_right_idem, ← exc] at this; linarith
  have low := (sec ψ s).trans_le (h0_mono' (Class.bot _) bot_le le_rfl (show n + 1 - mass ψ ≤ ρ by push_cast at big; linarith)); have many := (le_h0_bot bdl le_rfl _).trans (sec χ p).ge
  have size := g.rk_K (n := n) p; have unit := g.corank_eq (n := n) a (by linarith); have meet := rk_meet_pow (On.indep_compl ((D.leg false).on (g.on_row n p)) o').symm
  rw [min_eq_left (by linarith), ← g.rk_row n p, ← (D.leg false).rk_eq, eq] at size; rw [pow_unit] at meet; rw [eq, ← r] at many
  have gen := rk_sup_add_inf X (D.leg true K); have t := rk_nonneg (X ⊓ D.leg true K)
  generalize D.leg false (g.row n χ) = V, D.leg false (g.row n φ) = P, D.leg false (g.row n ψ) = W at *
  have one : exc ⊤ (P ⊔ (Q ⊔ X)) ≤ exc V (Q ⊓ V ⊔ X ⊓ V) := by
    grw [← top, excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, zero_add]; exact excess_mono₃ le_rfl (le_sup_of_le_right (sup_le_sup inf_le_left inf_le_left))
  have two := rk_sup_add_inf (Q ⊓ V) (X ⊓ V)
  rw [excess_of_ge₂ le_top, excess_of_ge₂ (sup_le inf_le_right inf_le_right)] at one; rw [← inf_inf_distrib_right] at two
  simp only [onto, rk_top, Nat.card_unique, Nat.cast_one, Emb.rk_eq, Nat.cast_succ m] at one gen few
  linear_combination (n + 1 : ℝ) * (one - two - meet + few + (m + 1 : ℝ) * cell + rk_mono (inf_le_inf_right W (inf_le_left (a := Q) (b := X)))) + low + many - (1 - rk X) * size +
    (rk (X ⊓ D.leg true K) + ε) * ((m + 1 : ℝ) * unit + lo) + (mass φ + ρ) * gen

theorem colength_le (b : BandWithDisjointSites c) (h : Nice φ) (heavy : 0 < mass φ) (top : g.scale • φ ∘ g.q ≤ b.ψ) (z : 0 ≤ ρ) (alg : e.Alg A) (bdl : Bdl A) (a : g.dom A)
    (sec : ∀ n, g.dom ((k.F n).Γ A) ∧ c.C (g.emb ((k.F n).Γ A))) (x : D.plane.B X) (o : ∀ n, On (k.F n).sitesᶜ A) (o' : ∀ n, On (k.F n).sitesᶜ X) (onto : X ⊔ g.leg D true A = ⊤) :
    b.k * (1 - rk (b.val D (g.leg D true A) ⊔ b.val D X ⊔ D.leg false (b.ideal (g.scale • φ ∘ g.q)))) ≤ g.scale * (ht A + h0 ⊥ A ρ - ρ * rk (X ⊓ g.leg D true A)) := by
  obtain ⟨K, eq⟩ : ∃ K, g.leg D true A = D.leg true K := ⟨_, rfl⟩
  have off (n) : On (k.F n).sitesᶜ K := (D.leg true).eq_iff.1 eq ▸ (𝔸).toLin.on (g.mem_alg a) (g.emb.on a (o n))
  rw [eq] at onto ⊢; rw [show b.val D (D.leg true K) = D.leg false (b.jet K) from (b.extends_val D).slow K, show b.val D X = TestsBoundedBy.move b.j X from (b.extends_val D).fast x]
  have s := (g.scale_mem (g.bddAbove D)).1
  refine le_of_forall_pos_le_add fun γ pos => ?_
  obtain ⟨N, first⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (g.scale * mass φ)).eventually_le_const (by simpa using half_pos pos : _ < γ / 2)).exists
  have one := N.cast_add_one_pos (α := ℝ); have χ := h.smul (inv_pos.2 one).le
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (half_pos pos) (N * (g.scale * (1 + 2 * mass ((N + 1 : ℝ)⁻¹ • φ)) + 2 * b.k + 1) + g.scale * (rk (X ⊓ D.leg true K) + mass φ + 1))
  obtain ⟨⟨δ, d, val⟩, η, q, light⟩ := And.intro (exists_values alg bdl p) (Thin.mass_le Y (lt_min p one_pos))
  obtain ⟨i, climb, fine, thin⟩ := ((g.eventually_climb D b χ (by rw [mass_smul]; positivity) N (by rwa [smul_inv_smul₀ one.ne']) p x K).and
    ((FactorDiagonalFamily.eventually_le d).and (FactorDiagonalFamily.eventually_le q))).exists
  obtain ⟨n, climb, wide⟩ := (climb.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass φ + ρ + mass (k.α i)))).exists
  have y := (k.diagonal i).thin; have μ := mass_nonneg y.1; have unit := g.corank_eq (n := n) y.1 (by linarith); have w := k.width n
  obtain ⟨light, light'⟩ := le_min_iff.1 (light _ _ (y.mono thin))
  replace val : exc (g.leg D false ((k.F n).Γ A)) (D.leg true (g.row n (k.α i) ⊔ K)) ≤ ε * (1 - rk (g.row n (k.α i))) := by
    have := val _ (o n) (y.mono fine)
    rw [← (g.leg D true).exc_apply_apply (sec n).1 (Class.sup _ a (g.mem_K n y.1)), (g.leg ..).map_sup a (g.mem_K n y.1), eq, ← g.leg_const D (sec n), sup_comm, w, ← unit, mul_left_comm] at this
    rw [Hom.map_sup]; exact le_of_mul_le_mul_left this n.cast_add_one_pos
  obtain ⟨ξ, v, low, climb⟩ := climb (g.leg D false _) (D.plane.fast_mem _) val
  have few := g.corank_le D (Q := g.leg D false _) h heavy z wide x (D.plane.fast_mem _) bdl (by rw [← (D.leg true).rk_eq, ← eq, (g.leg ..).rk_eq a]) (off n) (o' n) onto p.le val fun ψ p => by
    rw [← w, ← (k.F n).rk_Γ_K _ p le_rfl ⟨e.square.alg_reg alg, o n⟩, (k.F n).T_width, inf_top_eq, ← (g.leg D false).rk_eq (Class.inf _ (sec n).1 (g.mem_K n p)),
      (g.leg ..).map_inf (sec n).1 (g.mem_K n p)]; rfl
  have t := g.mem_T n (w := mass (k.α i)) (.inr ⟨.inl i, rfl⟩)
  have proj := b.corank_le D (g.on_row n y.1) ((𝔸).toLin.on (g.mem_alg t.1) (g.emb.on t.1 ((k.F n).on_T _))) (off n) (o' n) (g.scalar t)
    (by rw [row, CurveEmbeddingData.K, ← (𝔸).toLin.map_inf (g.alg n y.1) (g.mem_alg t.1), ← g.emb.map_inf (g.mem_K n y.1) t.1, (k.F n).K_inf_T_eq_bot y.1 (by linarith) le_rfl]; simp)
    (mul_left_cancel₀ n.cast_add_one_ne_zero (by rw [unit, (𝔸).toLin.rk_eq (g.mem_alg t.1), g.emb.rk_eq t.1, ← w, (k.F n).rk_T (by linarith), max_eq_left μ]))
    ((h.lift g.q).smul s.le).1 top
  have u := ((χ.lift g.q).smul s.le).1; have r := g.corank_pos n i
  have le : g.scale • ((N + 1 : ℝ)⁻¹ • φ) ∘ g.q ≤ b.ψ := fun σ => (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (h.1.1 _) (inv_le_one_of_one_le₀ (by simp))) s.le).trans (top σ)
  have start := rk_mono (sup_le_sup_right (le_sup_of_le_left (b := TestsBoundedBy.move b.j X) ((D.leg false).mono (b.jet.mono (le_sup_left (a := g.row n (k.α i)) (b := K)))))
    (D.leg false (b.ideal (g.scale • ((N + 1 : ℝ)⁻¹ • φ) ∘ g.q)))); have thick := b.rk_ideal' u le
  rw [← Hom.map_sup, Emb.rk_eq] at start; rw [mass_smul, show mass (_ ∘ g.q) = _ from integral_lift g.q χ.2, mass_smul] at thick; rw [smul_inv_smul₀ one.ne'] at climb
  replace low := rk_mono (sup_le_sup_right (g.row_anti D (n := n) v h.1 ((low.trans (smul_le_smul_of_nonneg_right (lt_add_one _).le χ.1.1)).trans_eq (smul_inv_smul₀ one.ne' φ)))
    (g.leg D false ((k.F n).Γ A) ⊔ X))
  have := rk_nonneg (X ⊓ D.leg true K)
  exact le_of_mul_le_mul_left (by linear_combination climb + (b.k : ℝ) * (proj + start - b.jet.rk_eq (g.row n (k.α i)) + b.rk_jet_inf (g.row n (k.α i)) u le -
    rk_sup_add_inf (b.jet (g.row n (k.α i))) (b.ideal (g.scale • ((N + 1 : ℝ)⁻¹ • φ) ∘ g.q))) + (1 - rk (g.row n (k.α i))) *
      (g.scale * (few + (n + 1 : ℝ) * low + rk (X ⊓ D.leg true K) * light + ε * light') + small.le + first - thick)) r
end CurveEmbeddingData
end

open GaussianFoundations.Integers in
theorem FactorDiagonalFamily.balanced {L L₁ : Lin} [World L] [Grand.Arith L] [World L₁] [Sheaves L₁] [Places L₁] {Y : GaussianFoundations.Flow} {M : Integers.Cover (Grand.thetaCode L) Y} {S : Realisation M L₁}
    (kit : FactorDiagonalFamily S.curve) {A : L₁.Sub Unit} (alg : S.curve.Alg A) (bdl : Bdl A) : ∀ᶠ p in S.ext.copies, ∀ (s : Sight kit p) ⦃φ X ρ⦄, Nice φ → 0 < mass φ →
      s.g.scale • φ ∘ s.g.q ≤ s.b.ψ → 0 ≤ ρ → s.D.plane.B X → letI K := s.emb ((Powers.CoverField.of M).leg₁ (Powers.Bands.back M p A))
      s.g.scale * (mass φ * exc X K - (ht A + h0 ⊥ A ρ - ρ * rk (X ⊓ K))) ≤ s.b.k * exc (s.φ X) (s.φ K ⊔ s.ideal (s.g.scale • φ ∘ s.g.q)) := by
  obtain ⟨T, t, on⟩ := exists_on A
  have count := Set.countable_iUnion (kit.F · |>.countable)
  obtain ⟨π, -, apart⟩ := exists_copy Set.countable_empty t count (by simp)
  have o := (on_image_perm (g := π)).2 on
  filter_upwards [Powers.Bands.incl_back S alg, eventually_countable_forall.2 fun n => Powers.Bands.incl_back S (S.curve.alg_of_const ((kit.F n).const_Γ (perm π A)))]
    with p a sec s φ X ρ h heavy top z x
  obtain ⟨a, eq⟩ := s.leg_back a
  rw [show s.emb ((Powers.CoverField.of M).leg₁ _) = _ from eq true]
  have a' := s.g.dom.perm_mem π a; have move := (s.g.leg s.D true).map_perm π a
  have pos := (s.g.scale_mem (s.g.bddAbove s.D)).1; have q := ((h.lift s.g.q).smul pos.le).1; have size := s.b.rk_ideal s.D q top
  have flat : rk (s.φ (s.g.leg s.D true A) ⊓ s.ideal (s.g.scale • φ ∘ s.g.q)) = rk (s.g.leg s.D true A) * rk (s.ideal (s.g.scale • φ ∘ s.g.q)) := by
    obtain ⟨K, e⟩ : ∃ K, s.g.leg s.D true A = s.D.leg true K := ⟨_, rfl⟩
    rw [e, show s.φ (s.D.leg true K) = s.D.leg false (s.b.jet K) from (s.b.extends_val s.D).slow K]; simp only [← Hom.map_inf, Emb.rk_eq, s.b.rk_jet_inf K q top]
  generalize s.g.leg s.D true A = K at *
  obtain ⟨e, -, idem, range, const⟩ := (s.D.residues s.z le_rfl).exists_proj (X ⊔ K)
  obtain ⟨τ, fix, off⟩ : ∃ τ, perm τ K = perm π K ∧ On (⋃ n, (kit.F n).sites)ᶜ (perm τ (X ⊔ e.ker)) := by
    obtain ⟨f, -, -, same, -⟩ := (s.D.residues s.z le_rfl).exists_proj (perm π (X ⊔ e.ker))
    obtain ⟨g, fix, off⟩ := Near.Diagonal.exists_move (t.image π) count apart.symm (Nominal.lies f)
    refine ⟨g * π, ?_, ?_⟩ <;> rw [perm_mul]
    exacts [On.fixed (move ▸ (s.g.leg ..).on a' o) fix, by simpa [same] using show On _ (g • f).range from Class.map _ (Op.lies_iff.1 off)]
  have main := s.g.colength_le s.D s.b.toBandWithDisjointSites h heavy top z (S.curve.alg_perm.2 alg) (by simpa) a'
    (fun n => ⟨(s.leg_back (sec n)).1, (s.copies ((kit.F n).Γ (perm π A))).2 ▸ s.R.const (p.neutral (sec n).1 (S.curve.C.neutral ((kit.F n).const_Γ _)))⟩)
    (SubField.perm_mem _ τ (Class.sup _ x (SubField.sup_left const))) (fun n => On.mono o (apart.mono_left (Set.subset_iUnion (kit.F · |>.sites) n)).subset_compl_left)
    (fun n => On.mono off (Set.compl_subset_compl.2 (Set.subset_iUnion (kit.F · |>.sites) n))) (by
      rw [move, ← fix, ← Hom.map_sup, sup_right_comm, ← range, top_unique (a := e.range ⊔ e.ker) fun v _ => Lin.Sub.mem_sup.2
        ⟨fun _ => e (v ()), Op.mem_range.2 ⟨_, rfl⟩, v - fun _ => e (v ()), by simp [← Op.mul_apply, idem], by simp⟩, Lax.map_top])
  have keep : ∀ u ∈ s.b.sites, (s.b.g⁻¹ * TestsBoundedBy.spare τ * s.b.g) u = u := fun u m => let ⟨_, e⟩ := s.b.odd ⟨u, m, rfl⟩; s.b.g.injective (by simp [← e])
  have turn := s.D.box_perm (ι := Unit) (g := τ) s.b.toBandWithDisjointSites (fun u => s.b.g.injective (by simp [s.b.even])) keep
  rw [move, ← fix, turn, turn, ← On.fixed ((s.D.leg false).on (s.b.on_ideal _)) keep, ← Hom.map_sup, ← Hom.map_sup, ← Hom.map_inf, Emb.rk_eq, Emb.rk_eq, ht_perm π bdl,
    h0_perm'] at main
  have fast {X : s.Ω.Sub Unit} : s.D.plane.B X → s.φ X = TestsBoundedBy.move s.b.j X := (s.b.extends_val s.D).fast
  have meet := rk_meet_pow (s.b.indep s.D e.ker (s.g.scale • φ ∘ s.g.q))
  rw [fast (Class.sup _ x (SubField.sup_left const)), Hom.map_sup, ← fast x] at main; rw [mass_smul, show mass (_ ∘ s.g.q) = _ from integral_lift s.g.q h.2] at size
  have r : rk (TestsBoundedBy.move s.b.j e.ker) = 1 - rk (X ⊔ K) := by rw [Emb.rk_eq, Op.rk_ker, ← range]; rfl
  have same := s.φ.rk_eq K; have more := rk_mono (inf_le_inf_right K (le_sup_left (a := X) (b := e.ker))); have k := s.b.pos
  simp only [Sight.ideal, Sight.φ, pow_unit] at flat same meet main ⊢
  generalize s.b.val s.D K = U, s.b.val s.D X = V, TestsBoundedBy.move s.b.j e.ker = C, s.D.leg false (s.b.ideal _) = I at flat same meet main size r ⊢
  have cut := excess_mono₃ (le_refl C) (le_sup_of_le_right (a := V) (le_sup_right (a := U) (b := I)))
  rw [exc, excess_eq_rank_sub_rank_inf₂, show C ⊔ (V ⊔ (U ⊔ I)) = U ⊔ (V ⊔ C) ⊔ I by ac_rfl, meet, r] at cut; simp only [exc]
  linear_combination main + (s.b.k : ℝ) * (cut + rk_sup_add_inf U I - flat + same) + s.g.scale * ρ * more + (rk (X ⊔ K) - rk K) * size

end FormsAsCovers.Summit.Prime
