import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.LocalEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.InvariantProfile
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Laurent Lin.Sub Filter Topology
open Grand.Volume (Exact)
variable {L L' Ω : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] {Y Z : GaussianFoundations.Flow} {e : GaussianFoundations.Curve L Y} {c : GaussianFoundations.Curve L' Z}
  [RegularDivisors L] [MovingDivisors e] [Graphs e] [PurePlaces e] [GraphHeights e] [GraphBoxes e] [RegularDivisors L'] [MovingDivisors c] [Graphs c] [PurePlaces c]
  [GraphHeights c] [GraphBoxes c] {ξ φ : Y → ℝ} {i n : ℕ} {X : L.Sub Unit}

theorem FactorDiagonalFamily.exists_leading (k : FactorDiagonalFamily e) (p : IsProfile ξ) (i n : ℕ) (u) : ∃ m ≠ n, ∃ l, letI D := (k.F n).Γ ((k.F m).K (k.γ i)); letI B := (k.F m).K (Y.shift u (k.α l))
    D ≤ (k.F n).K (k.α i) ⊔ (k.F m).K (k.α l) ∧ D ⊓ (k.F n).K ξ ≤ (k.F n).K (ξ + Y.shift u (k.α i)) ⊔ B ∧ (1 - rk B) * rk (D ⊓ (k.F n).K ξ) ≤ exc (D ⊓ (k.F n).K ξ) B ∧
      (n + 1) * (1 - rk D) ≤ (1 + 1 / (i + 1)) * mass (k.α i) := by
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (sub_pos.2 (le_sup_right.trans_lt (k.close i))) (n + 1)
  obtain ⟨m, wide, ne⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_sections ((k.F n).alg_K _) ((k.F n).bundle_kernel_of_finite (k.fin i).adj) pos)).and (eventually_ne_atTop n)).exists
  obtain ⟨δ, z, lead⟩ := Factor.leading e.square (k.within i) (k.fin i).1
  obtain ⟨l, thin⟩ := (FactorDiagonalFamily.eventually_le z).exists
  refine ⟨m, ne, l, ?_⟩
  have d := k.disjoint ne; have x := (k.diagonal l).thin.mono thin; have zero := (IsOpenProfile.zero (Z := Y)).profile; have w := k.width n; have w' := k.width m
  have light : mass (k.α l) ≤ (k.F m).width := by
    obtain ⟨_ | j, e⟩ := k.unit l <;> push_cast at e <;> nlinarith [mass_nonneg x.1, m.cast_nonneg (α := ℝ)]
  generalize k.F n = F at *; generalize k.F m = H at *
  have out {A : L.Sub Unit} (o : On F.sites A) := On.mono o d.subset_compl_left
  refine ⟨by simpa [(k.diagonal i).adj, sup_comm] using lead d x zero zero, by simpa [(k.diagonal i).adj, sup_comm] using lead d (x.shift u) zero p, ?_, ?_⟩ <;>
    rw [Factor.symm d (k.fin i).1]
  · have q := x.1.shift u; have c := H.const_Γ (F.K (Y.adj (k.γ i)))
    obtain ⟨y, a, a', f, h⟩ := ((e.square.eventually_dom (e.square.const_alg c)).and ((e.square.val_const c).and (F.val_K.and H.val_K))).exists
    have o := out (Class.inf _ (F.on_K (Y.adj (k.γ i))) (F.on_van (e.square.graph y ξ)))
    have alg := Class.inf _ (F.alg_K (Y.adj (k.γ i))) (e.square.const_alg (F.const_van (e.square.graph y ξ)))
    have same := (H.rk_sections (J := e.square.graph y (Y.shift u (k.α l))) (e.square.alg_reg alg) o le_rfl).trans
      (e.square.degree_graph y q ▸ (H.rk_Γ_K _ q le_rfl ⟨e.square.alg_reg alg, o⟩).symm)
    simp only [H.T_width, inf_top_eq, mul_right_inj' H.width_pos.ne'] at same
    have mem := Class.inf _ a (f _ p).1
    rw [excess_eq_rank_sub_rank_inf₂, ← (e.square.val y).rk_eq mem, ← (e.square.val y).rk_eq (Class.inf _ mem (h _ q).1), (e.square.val y).map_inf mem (h _ q).1, (e.square.val y).map_inf a (f _ p).1,
      a', (f _ p).2, (h _ q).2, ← H.Γ_const (F.const_van _) (out (F.on_van _)), ← H.Γ_inf, same, ← excess_eq_rank_sub_rank_inf₂]
    exact one_sub_rk_mul_rk_le_excess H alg o q (by simpa)
  · have r := (le_max_left ..).trans (F.rk_K (k.fin i).adj.profile).ge
    rw [mass_adj, w] at r
    linear_combination (n + 1 : ℝ) * wide H (by linarith) (out (F.on_K _)) + r + small.le

theorem BandWithDisjointSites.rk_jet_inf (b : BandWithDisjointSites c) (A : (funs c).lin.Sub Unit) {φ} (p : IsProfile φ) (l : φ ≤ b.ψ) : rk (b.jet A ⊓ b.ideal φ) = rk A * rk (b.ideal φ) := by
  have := b.rk_jets_inf (b.isOff A) p l
  rwa [pow_unit, ← b.incl_jet, ← b.incl_ideal, ← Hom.map_inf, Emb.rk_eq, Emb.rk_eq, Emb.rk_eq, Emb.rk_eq] at this

theorem BandWithDisjointSites.rk_ideal' (b : BandWithDisjointSites c) {φ} (p : IsProfile φ) (l : φ ≤ b.ψ) : b.k * rk (b.ideal φ) = b.k - mass φ := by rw [← (funs c).incl.rk_eq, b.incl_ideal, b.rk_K p l]

namespace CurveEmbeddingData
variable {k : FactorDiagonalFamily e} (g : CurveEmbeddingData k c) (D : Doubled Ω c)
local notation "𝔸" => funs c

def leg (b : Bool) : PartialFieldEmb g.dom Ω := (D.leg b).compPartialFieldEmb ((𝔸).toLin.comp g.emb fun _ _ _ => g.mem_alg)

theorem scalar (h : g.dom X ∧ c.C (g.emb X)) : scalars c ((𝔸).toLin (g.emb X)) := (congrArg (c.C ·) ((𝔸).incl_toLin (g.mem_alg h.1))).mpr h.2

theorem leg_const (h : g.dom X ∧ c.C (g.emb X)) : g.leg D false X = g.leg D true X := (D.const (g.scalar h)).2

theorem mem_diag (m n i) : g.dom ((k.F m).Γ ((k.F n).K (k.γ i))) ∧ c.C (g.emb ((k.F m).Γ ((k.F n).K (k.γ i)))) := by simpa using g.mem_Γ m n i 0

theorem on_row (n) (p : IsProfile φ) : On (k.F n).sites (g.row n φ) := (𝔸).toLin.on (g.alg n p) (g.emb.on (g.mem_K n p) ((k.F n).on_K φ))

theorem corank_pos (n i) : 0 < 1 - rk (g.row n (k.α i)) := have d := k.diagonal i
  g.rk_row n d.thin.1 ▸ pos_of_mul_pos_right ((lt_min d.mass_pos n.cast_add_one_pos).trans_eq (g.rk_K d.thin.1).symm) n.cast_add_one_pos.le

theorem corank_eq (p : IsProfile φ) (l : mass φ ≤ n) : (n + 1) * (1 - rk (g.row n φ)) = mass φ := by rw [g.rk_row n p, g.rk_K p, min_eq_left (by linarith)]

variable [Products Ω] [Exact D.k]

theorem leading (p : IsProfile ξ) (wide : mass ξ + mass (k.α i) ≤ n) (σ) : (n + 1) * exc (D.leg false (g.row n (ξ + Y.shift (g.q σ) (k.α i))))
    (D.val σ (D.leg true (g.row n (k.α i)) ⊓ D.leg false (g.row n ξ))) ≤ 1 / (i + 1) * mass (k.α i) := by
  obtain ⟨m, ne, l, slow, fast, even, big⟩ := k.exists_leading p i n (g.q σ)
  have d := g.mem_diag n m i
  generalize (k.F n).Γ _ = N at *
  have x := (k.diagonal i).thin.1; have y := (k.diagonal l).thin.1; have y' := y.shift (g.q σ); have q := p.add (x.shift (g.q σ)); have mem := Class.inf _ d.1 (g.mem_K n p)
  have ind {X : Ω.Sub Unit} (o : On (k.F n).sites X) (b) {φ} (p : IsProfile φ) := On.indep o ((D.leg b).on (g.on_row m p)) (k.disjoint ne.symm)
  have a := (D.leg true).on (g.on_row n x); have b := (D.leg false).on (g.on_row n p); have b' := (D.leg false).on (g.on_row n q)
  replace slow : g.leg D false (N ⊓ (k.F n).K ξ) ≤ _ := le_of_le_of_eq (by
    rw [(g.leg D _).map_inf d.1 (g.mem_K n p), g.leg_const D d, pow_unit]
    exact inf_le_inf (((g.leg D true).mono d.1 (Class.sup _ (g.mem_K n x) (g.mem_K m y)) slow).trans_eq ((g.leg D _).map_sup (g.mem_K n x) (g.mem_K m y))) le_sup_left)
    (inf_join_pow (ind a true y) (ind b true y))
  have o := Class.inf _ a b
  generalize D.leg true (g.row n (k.α i)) ⊓ D.leg false (g.row n ξ) = W at *
  have o' : On (k.F n).sites (D.val σ W) := o.imp fun _ h => ⟨h.1, h.2.1, fun u fix => by rw [← D.val_perm, h.2.2 u fix]⟩
  have move : D.val σ (D.leg true (g.row m (k.α l))) = D.leg false (g.row m (Y.shift (g.q σ) (k.α l))) :=
    ((D.extends_val σ).slow _).trans (congrArg (D.leg false ·) ((𝔸).incl.eq_iff.1 ((incl_translate ..).trans (by rw [g.incl_row m y, g.incl_row m y']; exact g.tr m σ y))))
  have r := congrArg rk move
  rw [Spec.rk_eq] at r
  replace slow := ((D.extends_val σ).fast (D.plane.fast_mem _)).ge.trans <| ((D.val σ).mono slow).trans (eq_of_le_of_rk_le ((D.val σ).sup_le ..) (by
    rw [Spec.rk_eq, Lax.map_pow, move, rk_sup_pow (ind o _ y), rk_sup_pow (ind o' _ y'), r, Spec.rk_eq])).ge
  rw [Lax.map_pow, move] at slow
  have le := excess_mono₃ ((le_inf slow (by rw [pow_unit]; exact ((g.leg D false).mono mem (Class.sup _ (g.mem_K n q) (g.mem_K m y')) fast).trans_eq (
    (g.leg D _).map_sup (g.mem_K n q) (g.mem_K m y')))).trans_eq (inf_join_pow (ind o' false y') (ind b' _ y'))) (bot_sup_eq ((D.leg false (g.row m (Y.shift (g.q σ) (k.α l)))).pow Unit)).le
  grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, add_zero, exc_sup_pow_of_indep (ind (Class.inf _ o' b') _ y') (ind (Class.bot _) _ y'), excess_bot₂, pow_unit] at le
  rw [← (g.leg D false).exc_apply_apply mem (g.mem_K m y'), ← (g.leg D false).rk_eq (g.mem_K m y')] at even
  replace le := le_of_mul_le_mul_left (even.trans le) (show 0 < 1 - rk (D.leg false (g.row m _)) by rw [← r, Emb.rk_eq]; exact g.corank_pos ..)
  have u := g.corank_eq (n := n) q (by rwa [mass_add p (x.shift _), mass_shift]); have v := (le_max_left ..).trans ((k.F n).rk_K p).ge
  rw [mass_add p (x.shift _), mass_shift] at u; rw [k.width] at v; rw [excess_eq_rank_sub_rank_inf₂, inf_comm, Emb.rk_eq]
  linear_combination (n + 1 : ℝ) * (le - rk_sup_add_inf N ((k.F n).K ξ) + (by simpa using rk_le_card (N ⊔ (k.F n).K ξ) : rk (N ⊔ (k.F n).K ξ) ≤ 1)) + big + v - u

omit [Products Ω] [Exact D.k] in
include D in
theorem bddAbove : BddAbove g.scales := by
  obtain ⟨δ, z, light⟩ := Thin.mass_le Y one_half_pos
  obtain ⟨φ, h⟩ := (e.square.eventually_diagonal z).exists
  have x : Nice φ := ⟨h.thin.1, h.continuous⟩; have μ := h.mass_pos; have l := light _ _ h.thin
  refine ⟨3 / mass φ, fun s m => (le_div_iff₀ μ).2 ?_⟩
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

end CurveEmbeddingData
end FormsAsCovers.Summit.Prime
