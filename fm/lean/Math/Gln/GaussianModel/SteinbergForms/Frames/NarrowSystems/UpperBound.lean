import Gln.GaussianModel.SteinbergForms.Frames.NarrowSystems.LayerFiltration
import Gln.GaussianModel.SteinbergForms.Frames.RationalTowers.BoundedWidth

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell SteinbergRankThree.Including

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {T T₁ : Frame Ω G P} {E ψ Ψ : Cell G} {ε : ℝ}

theorem thin_bounds (m : T ∈ v.frames) (m₁ : T₁ ∈ v.frames) (e : S.IsCell ψ) (inner : E.Inside ψ) (outer : ψ.Inside Ψ) (p : 0 < ε) (l : ε ≤ 20⁻¹)
    (onto : (1 - ε) * (T₁.unit * Ψ.area) ≤ exc T₁.space (T₁.K v.pt E)) : ∀ᶠ φ : Cell G in G.thin, ∀ {N A Y}, (sys N A).Over v.const v.field →
      v.Absorbs (ε ^ 2) T (sys N A) → Into v.const ε (v.pad T₁ φ) (sys N A) → v.acts ψ Y A = 0 → φ.area * exc N Y ≤ (1 + ε) * Ψ.area * exc N A →
        ∃ X : Sys Ω, X.Over v.const v.field ∧ Into v.const (42 * ε) (sys N Y) X ∧ Bounds v.const (1 + 22 * ε) (v.pad T Ψ) X := by
  filter_upwards [S.thin_fits (v.subset m₁), Cell.thin_ne_zero, Cell.tendsto_star_thin.eventually
    (S.thin_isCell.and (inner.margin_left.and (thin_below (thin_share m p))))] with φ f₁ φ0 ⟨sφ, margin, share⟩ N A Y x absorbs into zero few
  wlog o : ∃ R : Set Site, R.Countable ∧ Disjoint T.sites R ∧ On R N ∧ On R A ∧ On R Y ∧ T₁.sites ⊆ R generalizing T₁ N A Y
  · obtain ⟨R, r, s, n, a, y⟩ := Site.exists_large ((Site.eventually_subset T₁.countable).and <| (eventually_on N).and <|
      (eventually_on A).and (eventually_on Y))
    obtain ⟨g, -, d⟩ := exists_copy Set.countable_empty r T.countable (by simp)
    simpa using this (T₁ := T₁.move g) (N := perm g N) (A := perm g A) (Y := perm g Y) (v.move_mem m₁ g) (by simpa) (f₁.move g) (by rwa [sys_perm])
      (by simpa) (by simpa) (by rwa [v.acts_perm e (Sys.over_sys.1 x).2.1]) (by simpa)
      ⟨_, r.image g, d, On.image n g, On.image a g, On.image y g, Set.image_mono s⟩
  obtain ⟨R, r, d, oN, oA, oY, sub⟩ := o
  have ⟨n, a, pos⟩ := Sys.over_sys.1 x
  obtain ⟨T₀, m₀, e₀, f₀, d₀, dR⟩ := (v.fresh_mem.and <| (v.fresh_fits e.1).and <| (v.fresh_fits f₁.small).and <|
    (v.fresh_disjoint T.countable).and (v.fresh_disjoint r)).exists
  have s₀ := f₀.star sφ.1
  have pφ := area_pos.2 φ0; have := T.unit_pos; have := T₀.unit_pos; have := T₁.unit_pos
  have less := area_mono outer.le
  have pΨ := e.pos.trans_le less
  obtain ⟨δ, δ0, most⟩ := φ.star.exists_lower_area (mul_pos p pφ)
  obtain ⟨η, η0, i⟩ := (φ.star.inside_lower δ0).exists_between
  rw [area_star] at most
  obtain ⟨α, ⟨B, Z, b, z, le, oB, oZ, h, large, small⟩, α0, f, f', out, s, inn⟩ := ((absorbs.petridis m x p (by linarith) oN oA d).and <|
    Cell.thin_ne_zero.and <| (S.thin_fits (v.subset m)).and <| (S.thin_fits e₀.mem).and <| outer.margin_left.and
      (Cell.tendsto_star_thin.eventually (S.thin_isCell.and i.margin_left))).exists
  have := area_pos.2 α0
  replace share := share _ (lower_le_self _ δ) (area_pos.1 (by nlinarith)) B b large
  obtain ⟨U, u, oU, -, top, rU⟩ := v.exists_compl_K m₀ (f'.star s.1) (r.union T.countable) (by sites)
  rw [area_star] at rU
  have lU : U ≤ T₀.space := le_sup_right.trans top.le
  have K := v.dom_K m d₀ α
  have oK := T.on_K v.pt α; have oT := T.on_space
  replace a : v.dom T₀ A := ⟨a, by sites⟩
  have KA := Class.sup _ K a
  obtain ⟨g, k, og, lg, gen, rg⟩ : ∃ g, v.const g ∧ On Rᶜ g ∧ g ≤ B ⊓ U ∧ B ⊓ U ≤ g ⊔ v.jets T₀ φ.star (T.K v.pt α) ∧
      rk g = exc (B ⊓ U) (v.jets T₀ φ.star (T.K v.pt α)) := by
    have oJ : On Rᶜ (v.jets T₀ φ.star (T.K v.pt α)) := by sites [v.on_jets m₀ s₀ K oK]
    obtain ⟨Q, q, l, -, s, k⟩ := v.rich.exists_compl_in (v.field_le_overfield_const (v.field_jets m₀ s₀ K)) (v.const.inf b u)
    generalize v.jets T₀ φ.star (T.K v.pt α) = J at *
    obtain ⟨g, e, o⟩ := exists_perm_off_family r (X := ![B ⊓ U, J]) (Fin.forall_fin_two.2 ⟨show On _ (B ⊓ U) by sites, oJ⟩) fun _ : Unit => Q
    have e₀ : perm g (B ⊓ U) = B ⊓ U := e 0
    have e₁ : perm g J = J := e 1
    exact ⟨perm g Q, v.const.perm_mem g q, o (), e₀ ▸ (perm g).mono l, by rw [← e₀, ← e₁, ← Hom.map_sup]; exact (perm g).mono (by order), by simpa⟩
  have sub' := lg.trans (inf_le_inf le lU)
  replace rg : rk g ≤ T₀.unit * φ.area * (T.unit * α.area) := by
    grw [rg, le, lU, v.excess_inf_space_jets m₀ s₀ K (v.const_space m) (by sites), S.exc_K f, area_star]
  replace gen : T₀.unit * α.area * ((1 - 4 * ε) * (T.unit * φ.area)) ≤ exc g (v.jets T₀ (φ.star.lower η) (T.K v.pt α)) := by
    have low := v.mul_excess_le_excess_inf_jets_of_const m₀ m (s₀.lower η) f' f s.1 inn le_rfl d₀ u top le (by sites) oB
    grw [← share, gen, excess_sup_le₂, excess_eq_zero₂.2 (le_sup_left.trans (v.jets_of_le m₀ s₀ K (lower_le_self _ η)).ge), add_zero] at low
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) low
    have : 0 ≤ 1 - 3 * ε := by linarith
    linear_combination (1 - 3 * ε) * T.unit * most + 3 * ε ^ 2 * T.unit * pφ.le
  have pg : 0 < rk g := (gen.trans (excess_le_rk₂ ..)).trans_lt' (have : 0 < 1 - 4 * ε := (by linarith); by positivity)
  obtain ⟨full, hf⟩ : ∃ c, c = T₀.unit * Ψ.area * (T.unit * α.area * exc N A) := ⟨_, rfl⟩
  have pf : 0 < full := by rw [hf]; positivity
  have fills : (1 - 8 * ε) * full ≤ exc (N ⊓ g) (v.jets T₀ ψ (T.K v.pt α ⊔ A)) := by
    obtain ⟨M, g', rM, oM, og', lg', thin, thick⟩ := v.exists_reduced m₀ e₀ K (v.const_space m) (by sites) sub' r dR (by sites) (by sites) og
    have : 0 ≤ 1 - 4 * ε := by linarith
    grw [← thick N A oN oA a.1, ← v.le_excess_inf_jets_of_thin_frame m₀ m₁ e₀ f₀ f₁ φ0 sφ.1 (inside_lower _ η0) margin r sub dR lg' og' oM oN oA x p into
      fun _ h => (gen.trans_eq (v.excess_jets_translate_of_const m₀ (s₀.lower η) (e₀.mono h) k K).symm).trans (thin _ h), ← onto, rM, S.exc_K f, less, hf]
    linear_combination (norm := (apply le_of_eq; field)) 4 * ε ^ 2 * pf.le.trans_eq hf
  obtain ⟨J, hJ⟩ : ∃ J, J = v.jets T₀ ψ (T.K v.pt α ⊔ A) ⊔ Z ⊓ U := ⟨_, rfl⟩
  have kills {C D} (h : v.acts ψ C D = 0) (c : On T₀.sitesᶜ C) (d : v.dom T₀ D) (l : D ≤ T.K v.pt α ⊔ A) : C ⊓ U ≤ J := by
    have := v.excess_jets_eq_acts m₀ e₀ d c
    rw [h, mul_zero, excess_eq_zero₂, pow_unit] at this
    grw [lU, this, v.jets_mono m₀ e₀ d KA l, hJ, ← le_sup_left]
  replace fills : (1 - 10 * ε) * full ≤ exc (N ⊓ g) J := by
    have : exc J (v.jets T₀ ψ (T.K v.pt α ⊔ A)) ≤ 2 * ε * full := by
      have := e.pos
      grw [hJ, sup_comm, Jets.excess_sup_self₈, lU, v.excess_inf_space_jets m₀ e₀ KA z (by sites), small, less, hf]; linarith
    linarith [excess_triangle₄ (N ⊓ g) J (v.jets T₀ ψ (T.K v.pt α ⊔ A))]
  have size : exc (B ⊓ U ⊓ N) J ≤ full := by
    grw [hJ, ← le_sup_left (b := Z ⊓ U), inf_right_comm, le, lU, v.excess_inf_space_jets m₀ e₀ KA (v.const.inf (v.const_space m) n) (by sites),
      excess_inf_sup_of_on_compl₂ oT oK (by sites) (by sites), S.exc_K f, less, hf]
  have incl : N ⊓ g ≤ B ⊓ U ⊓ N := by order
  have rank := fills.trans (excess_mono₃ incl le_rfl)
  have half := mul_le_mul_of_nonneg_right l pf.le
  have ov : (sys (B ⊓ U ⊓ N) J).Over v.const v.field := Sys.over_sys.2 ⟨by in_class,
    hJ ▸ v.field.sup (v.field_jets m₀ e₀ KA) (v.const_le (v.const.inf z u)), by linarith⟩
  refine ⟨_, ov, ?_, fun M o c bound Λ q => ?_⟩
  · have zero : N ⊓ g ⊓ Y ≤ J := le_trans (by order) (kills zero (by sites) a le_sup_right)
    have lo := Hulls.excess_le_add_inf₂ (N ⊓ g) J Y
    have hi : exc (N ⊓ g) Y ≤ (1 + ε) * full := by
      have := exc_nonneg N Y
      grw [excess_inf_eq_mul_rk₂ oN oY og, rg, hf]; linear_combination T₀.unit * (T.unit * α.area) * few
    rw [excess_eq_zero₂.2 zero] at lo
    have two := mul_le_mul_of_nonneg_left (show full ≤ 2 * exc (N ⊓ g) Y by linarith) p.le
    rw [← into_mul_const_left k (by rintro rfl; simp at pg), ← sys_inf oN oY og]
    refine (into_of_map (f := 1) (ε := 22 * ε) (δ := 20 * ε) v.rich (by linarith) Class.HasMap.one (by simpa using incl) ?_ (by linarith)
      (by positivity)).mono (by linarith)
    rw [Lin.Map.preimage_one, dist_comm, dist_kernel, excess_eq_zero₂.2 zero]; linarith
  have := o.pos; have := rk_nonneg N
  have main := (h.inf v.rich u (r.union T.countable) Set.subset_union_left (On.inr oB) oZ oU).rawHull_mul_le₂ (K := T.K v.pt Ψ ⊓ U) (A := ⊥) (J := J)
    (c := rk N / ((1 + ε) * exc N A)) v.rich r (v.const.inf b u) n (v.const.inf z u) (by sites [T.on_K v.pt Ψ]) (Class.bot _)
    (sup_le (kills (v.acts_K_eq_zero e m f out) (v.dom_K m d₀ _).2 K le_sup_left) bot_le) (by positivity) (le_of_eq (by rw [excess_bot₂]; field)) q o.source
  have c0 : 0 ≤ c := by simpa using bound 0 le_rfl
  have price : 0 ≤ rk N / ((1 + ε) * exc N A) * Λ := by positivity
  generalize rk N / _ * Λ = L at main price
  have src := Sys.source_mem_mul (v.source_pad m Ψ) o.source
  have thick : (v.pad T Ψ).rank ≤ T.unit * Ψ.area := by simpa [pad, T.K_zero] using T.exc_le v.pt (Cell.zero_le Ψ)
  grw [excess_eq_zero₂.2 (hJ ▸ le_sup_right : Z ⊓ U ≤ J), Sys.unnormalizedHull_mul_congr (A' := T.K v.pt Ψ) (v.const.inf b u) o.source price (by order),
    Sys.unnormalizedHull_mul_mono price (inf_le_inf_right U le) le_rfl, sys_inf oT (T.on_K ..) (by sites), mul_right_comm _ _ M, ← pad,
    Sys.unnormalizedHull_mul_const v.rich src (by simpa) (by simp) price, ← Sys.rank_mul_hull src price, Sys.rank_mul, Sys.rank_sys, excess_bot₂, rU] at main
  have := (v.pad T Ψ).rank_nonneg
  have := Sys.hull_nonneg (k := v.const) (X := sys (B ⊓ U ⊓ N) J * M) q
  grw [bound L price, thick, (ov.top.mul o).raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_sys, ← rank] at main
  have : (1 - 10 * ε) * (sys (B ⊓ U ⊓ N) J * M).hull v.const Λ ≤ (1 + ε) * c :=
    le_of_mul_le_mul_left (by subst hf; linarith) (mul_pos pf o.pos)
  exact le_of_mul_le_mul_left (by linear_combination this + 220 * ε * c * l) (show 0 < 1 - 10 * ε by linarith)

end SteinbergForms.Variety.Var
