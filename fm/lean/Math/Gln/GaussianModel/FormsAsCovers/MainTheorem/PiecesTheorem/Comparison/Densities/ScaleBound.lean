import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.IntersectionValue

noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Laurent Lin.Sub Filter Topology
open Grand.Volume (Exact)
variable {L L' Ω : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] {Y Z : GaussianFoundations.Flow} {e : GaussianFoundations.Curve L Y} {c : GaussianFoundations.Curve L' Z}
  [RegularDivisors L] [MovingDivisors e] [Graphs e] [PurePlaces e] [GraphHeights e] [GraphBoxes e] [RegularDivisors L'] [MovingDivisors c] [Graphs c] [PurePlaces c]
  [GraphHeights c] [GraphBoxes c] {ξ φ : Y → ℝ} {i n : ℕ} {X : L.Sub Unit}
namespace CurveEmbeddingData
variable {k : FactorDiagonalFamily e} (g : CurveEmbeddingData k c) (D : Doubled Ω c)
local notation "𝔸" => funs c
variable [Products Ω] [Exact D.k]

omit [Products Ω] [Exact D.k] in
include D in
theorem scale_le : g.scale ≤ 6 := by
  obtain ⟨δ, z, light⟩ := Thin.mass_le Y one_half_pos
  obtain ⟨φ, x, half⟩ : ∃ φ : Y → ℝ, Nice φ ∧ mass φ = 1 / 2 := let ⟨φ, h⟩ := (e.square.eventually_diagonal z).exists
    ⟨_, Nice.smul ⟨h.thin.1, h.continuous⟩ (div_pos one_half_pos h.mass_pos).le, (mass_smul ..).trans (div_mul_cancel₀ _ h.mass_pos.ne')⟩
  have μ := one_half_pos.trans_eq half.symm; have l := half.le
  refine csSup_le g.nonempty_scales fun s m => le_trans (b := 3 / mass φ) ((le_div_iff₀ μ).2 ?_) (by norm_num [half])
  obtain ⟨f, width, -⟩ := exists_frame c ⌊s * mass φ⌋₊.succ_pos Set.countable_empty
  have lift : mass (φ ∘ g.q) = _ := integral_lift g.q x.2; have y := (x.lift g.q).smul (div_pos f.pos μ).le; have t := ((x.lift g.q).smul m.1.le).1
  obtain ⟨b, rfl, eq⟩ : ∃ b : BandWithDisjointSites c, b.toFrame = f ∧ b.ψ = (f.k / mass φ) • φ ∘ g.q := by
    obtain ⟨b, e⟩ := exists_band_of_frame_of_isProfile f y.1 y.2 (by simp [lift, μ.ne'])
    obtain ⟨g, h⟩ := exists_perm_on TestsBoundedBy.odd b.factor.countable
    exact ⟨⟨b, TestsBoundedBy.even.trans g.symm.toEmbedding, Set.range_subset_iff.2 fun s m => by simpa using h _ m⟩, e⟩
  have le : s • φ ∘ g.q ≤ b.ψ := eq ▸ smul_le_smul_of_nonneg_right ((le_div_iff₀ μ).2 (width ▸ (Nat.lt_succ_floor _).le)) (x.lift g.q).1.1
  obtain ⟨i, into, thin, one⟩ := ((g.eventually_into b m x (inv_pos.2 b.pos)).and ((FactorDiagonalFamily.eventually_le z).and (FactorDiagonalFamily.eventually_le one_pos))).exists
  obtain ⟨n, into⟩ := into.exists
  replace into := into IsOpenProfile.zero.profile t t.1 le (by simp)
  have d := k.diagonal i; have l' := light _ _ (d.thin.mono thin); have v := g.mem_T n (Set.mem_insert ..); have a := g.mem_K n d.thin.1; have p := g.mem_K n x.1
  have wide : 1 ≤ (k.F n).width := by simp [k.width]
  have const := g.scalar v; have incl := (𝔸).incl_toLin (g.mem_alg v.1)
  generalize (𝔸).toLin (g.emb ((k.F n).T 1)) = V at *
  have cut {φ} (p : IsProfile φ) : (𝔸).incl (g.row n φ ⊓ V) = g.emb ((k.F n).K φ ⊓ (k.F n).T 1) := by rw [Hom.map_inf, incl, g.incl_row n p, g.emb.map_inf (g.mem_K n p) v.1, K]
  have rank {φ} (p : IsProfile φ) (l : mass φ ≤ 1) : (n + 1) * rk (g.row n φ ⊓ V) = 1 - mass φ := by
    rw [← (𝔸).incl.rk_eq, cut p, g.emb.rk_eq (Class.inf _ (g.mem_K n p) v.1), ← k.width, (k.F n).rk_K_T p wide, max_eq_left (sub_nonneg.2 l)]
  obtain ⟨bdl, low⟩ := cut d.thin.1 ▸ g.ht_le (Class.inf _ a v.1) (Class.inf _ ((k.F n).bundle_kernel_of_finite d.fin) (e.C.bundle_of_constant ((k.F n).const_T 1)))
  obtain ⟨σ, far⟩ := g.q.surjective.exists.1 (exists_distant x.1 d.thin.1)
  have y := d.thin.1.shift (g.q σ)
  have deep := b.rk_meet_le D bdl (D.plane.fast_mem (g.row n φ ⊓ V))
  rw [pow_unit, pow_unit, Nat.card_unique, Nat.cast_one, one_mul] at deep
  replace deep := deep.trans (add_le_add ((D.plane.isNear_res σ).rk_le _ (D.plane.fast_mem _)) le_rfl)
  change rk (D.leg false (b.jet _) ⊓ TestsBoundedBy.move b.j (D.leg false _)) ≤ rk (D.leg false (translate c σ _) ⊓ D.leg false _) + _ at deep
  have fix : b.jet V = TestsBoundedBy.move b.j V := (D.leg false).eq_iff.1 (((b.place D).const const).symm.trans (by rw [map_move, (D.const const).2]))
  have meet : translate c σ (g.row n (k.α i) ⊓ V) ⊓ (g.row n φ ⊓ V) = g.row n (φ + Y.shift (g.q σ) (k.α i)) ⊓ V := (𝔸).incl.eq_iff.1 <| by
    simp only [Hom.map_inf, incl_translate, c.tr_const const, g.incl_row n x.1, g.incl_row n d.thin.1, g.incl_row n (x.1.add y), K, g.tr n σ d.thin.1, K_add _ x.1 y far,
      g.emb.map_inf p (g.mem_K n y)]
    order
  rw [← map_move, ← Hom.map_inf, ← Hom.map_inf, meet, Emb.rk_eq, Emb.rk_eq, Hom.map_inf _ _ V, fix, inf_assoc, ← Hom.map_inf, inf_of_le_right inf_le_right, inf_comm,
    ← sub_le_iff_le_add', le_div_iff₀ b.pos] at deep
  rw [b.ideal_zero, inf_top_eq] at into
  have up := (excess_triangle₄ _ _ (b.jet (g.row n (k.α i)))).trans (add_le_add ((excess_mono₃ ((TestsBoundedBy.move b.j).mono (inf_le_left (b := V))) le_rfl).trans into) le_rfl)
  rw [excess_eq_rank_sub_rank_inf₂, Emb.rk_eq, excess_of_ge₂ le_sup_left] at up
  have height := (k.F n).ht_K_T d.fin (by linarith) wide; have r := g.rk_K (n := n) d.thin.1; have r' := rank (x.1.add y); have pos := b.pos
  rw [min_eq_left (by linarith [k.width n]), ← g.rk_row n d.thin.1] at r; rw [mass_add x.1 y, mass_shift] at r'; rw [k.width, d.comass] at height
  have ρ := d.mass_pos
  refine le_of_mul_le_mul_left ?_ ρ
  linear_combination (n + 1 : ℝ) * (deep + low + (b.k : ℝ) * (up + rk_sup_add_inf (b.jet (g.row n (k.α i))) (b.ideal (s • φ ∘ g.q)) - b.rk_jet_inf (g.row n (k.α i)) t le) +
    (1 - rk (g.row n (k.α i))) * (mul_inv_cancel₀ pos.ne' + b.rk_ideal' t le - mass_smul (t := s) (φ := φ ∘ g.q) - s * lift)) + height +
    d.E_le + mass (k.α i) * (one + ρ.le) + b.k * (r' (by linarith) - rank x.1 (by linarith)) + (1 + b.k - s * mass φ) * r

end FormsAsCovers.Summit.Prime.CurveEmbeddingData
