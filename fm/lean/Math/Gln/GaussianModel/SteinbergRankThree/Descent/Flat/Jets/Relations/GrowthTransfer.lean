import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Relations.GeneralSectionComparison
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety

namespace SteinbergRankThree.Descent.Relations
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Sys Hodge Surface Surface.Var Divisor Filter Topology

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {U : Set G} {ψ χ γ : Profile G} {θ a c μ η w t : ℝ}

structure Thick (V : Hodge.Variety Ω) (w η : ℝ) (Z : Sys Ω) : Prop where
  width : V.Width Z (w + 2 * η)
  full {t : ℝ} : η ≤ t → t ≤ w → ∀ᶠ p in V.pads t, ∀ Λ ≥ 0, min Λ ((w + t) ^ 2) - 29 * w * η ≤ (p.1 * Z).hull V.const (p.2 * Λ) / p.2

variable [Complete Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} {T : Frame Ω G P}

variable (S) in
structure Small (η : ℝ) (ψ : Profile G) : Prop where
  ne : ψ ≠ 0
  small : tsupport ψ ⊆ S.nhd
  wide : S.bound * ψ.peak ≤ η

theorem Small.fits (h : Small S η ψ) (m : T ∈ S.frames) (l : η ≤ T.width) : S.Fits T ψ := ⟨m, h.small, h.wide.trans l⟩

theorem Small.pos (h : Small S η ψ) : 0 < η := (mul_pos S.bound_pos (peak_pos.2 h.ne)).trans_le h.wide

theorem Small.smul (h : Small S η ψ) (p : 0 < t) : Small S (η * t) (t • ψ) :=
  ⟨peak_pos.1 (by simpa [p] using peak_pos.2 h.ne), (tsupport_smul_subset ..).trans h.small, by
    rw [peak_smul, max_eq_left p.le]; linear_combination t * h.wide⟩

variable (S) in
def Cells (θ a c μ η : ℝ) (ψ : Profile G) : Prop := ∃ χ γ φ : Profile G, (∀ α ∈ [ψ, χ, γ, φ, φ.star], Small S η α) ∧ InGraphs χ ψ γ ∧ γ.Inside φ ∧
  a = ψ.area / φ.area / (1 + θ) ∧ c = η ^ 2 / γ.area / θ ∧ μ = (1 + θ) * (φ.area / γ.area) * (χ.area / ψ.area)

theorem Cells.smul (h : Cells S θ a c μ η ψ) (p : 0 < t) : Cells S θ a c μ (η * t) (t • ψ) := by
  obtain ⟨χ, γ, φ, s, i, j, h⟩ := h
  obtain ⟨δ, d, j⟩ := inside_iff.1 j
  refine ⟨t • χ, t • γ, t • φ, List.forall_mem_map.2 fun α m => (s α m).smul p, i.smul t, inside_iff.2 ⟨_, mul_pos p d, ?_⟩, ?_⟩
  · simpa [p, p.le, ← mul_add] using j
  · simpa [p.le, mul_comm η, mul_pow, mul_div_mul_left, p.ne'] using h

variable (S) in
theorem exists_cells (p : 0 < θ) (u : U ∈ 𝓝 1) : ∃ a ≥ 2, ∃ c ≥ 0, ∃ μ ∈ Set.Icc 0 ((1 + θ) ^ 3), ∃ (η : _) (ψ : Profile G), tsupport ψ ⊆ U ∧ Cells S θ a c μ η ψ := by
  have n := inv_mem_nhds_one _ S.nhd_mem
  obtain ⟨ψ, z, u, s, s'⟩ := (thin_ne_zero.and <| (thin_support u).and <| (thin_support S.nhd_mem).and (thin_support (interior_mem_nhds.2 n))).exists
  have a := area_pos.2 z
  obtain ⟨χ, i, s₁, a₁⟩ := ψ.exists_outside (subset_interior_iff_mem_nhdsSet.1 s') (mul_pos p a)
  obtain ⟨φ, z', s₂, s₃, j, a₂⟩ := (thin_ne_zero.and <| (thin_support S.nhd_mem).and <| (thin_support n).and <|
    i.inGraphs.and (tendsto_area_thin.eventually_le_const (u := ψ.area / (2 * (1 + θ))) (by positivity))).exists
  have b := area_pos.2 z'
  obtain ⟨δ, d, a₃⟩ := φ.exists_lower_area (ε := θ / (1 + θ) * φ.area) (by positivity)
  replace a₃ : φ.area / (1 + θ) ≤ (φ.lower δ).area := a₃.trans_eq' (by field)
  have := S.bound_pos; have := χ.star.area_nonneg; have := (φ.lower δ).area_nonneg
  refine ⟨_, ?_, _, ?_, _, ⟨?_, ?_⟩, S.bound * max χ.peak φ.peak, ψ, u, χ.star, φ.lower δ, φ, ?_, inGraphs_star.2 (j.mono le_rfl (φ.lower_le_self δ) le_rfl),
    φ.inside_lower d, rfl, rfl, rfl⟩
  · grw [a₂]; exact ge_of_eq (by field)
  iterate 2 positivity
  · grw [← a₃, area_star, a₁.2]; exact le_of_eq (by field)
  simp only [List.forall_mem_cons]
  refine ⟨⟨z, s, ?_⟩, ⟨area_pos.1 (by simpa using a.trans_le (area_mono i.le)), ?_, ?_⟩, ⟨area_pos.1 (a₃.trans_lt' (by positivity)),
    (tsupport_subset (φ.lower_le_self δ)).trans s₂, ?_⟩, ⟨z', s₂, ?_⟩, ⟨area_pos.1 (by simpa), ?_, ?_⟩, nofun⟩ <;>
      simp [S.bound_pos, tsupport_star_eq, Set.inv_subset, s₁, s₃, peak_mono i.le, peak_mono (φ.lower_le_self δ)]

variable [IsRich Ω] (v : S.Var) [v.Pointed] {N B : Ω.Sub Unit}

theorem Small.thick (h : Small S η χ) (m : T ∈ v.frames) (l : η ≤ T.width) : Thick v.variety T.width η (v.pad T χ) := by
  have f := h.fits (v.subset m) l
  have p := h.pos; have := T.width_pos
  refine ⟨(width_pad m f h.ne Level.bot_fixes).mono (by linarith [h.wide]), fun {t} a b => eventually_pads.2 fun Q q e => ?_⟩
  have s : v.Leaves ⊥ (fun _ : Unit => T) fun _ => χ := ⟨fun _ => m, fun _ => f, by simp, fun _ => h.ne⟩
  filter_upwards [s.le_hull v.tower.small (p.trans_le a) (w := T.width + t) (by simp [add_comm]) (by simp) (h.wide.trans a) (mul_pos this p)] with β k Λ l
  have := S.bound_pos; have := χ.peak_nonneg
  replace k := k Q q e Λ l
  rw [Fintype.prod_unique] at k
  rw [one_div_mul_eq_div, div_div_eq_mul_div, show v.variety.const = v.const from rfl]
  linear_combination k + 14 * (S.bound * χ.peak) * b + 28 * T.width * h.wide

theorem Cells.exists_base (h : Cells S θ a c μ η ψ) (θ0 : 0 < θ) (a2 : 2 ≤ a) (m : T ∈ v.frames) (l : η ≤ T.width) (l' : T.width ≤ w) (n : v.const N)
    (o : On T.sitesᶜ N) (b : v.dom T B) : ∃ Z Z' W : Sys Ω, Thick v.variety w η Z ∧ Thick v.variety w η Z' ∧ W.IsSub v.const Z' ∧ ∀ D, 0 < exc N B →
      (∀ᶠ p in v.variety.pads T.width, (p.1 * (Z * sys N B)).hull v.const (p.2 * (4 * a * w ^ 2)) / p.2 ≤ (w + T.width) ^ 2 + 2 * w * D) →
      ∃ᶠ q in v.variety.pads η, w ^ 2 - (29 + 8 * c) * w * η ≤ W.rank / Z'.rank * ((q.1 * W).hull v.const (q.2 * w ^ 2) / q.2) ∧
        W.rank / Z'.rank * ((q.1 * (W * sys (N ⊓ T.space) (v.jets T ψ B))).hull v.const (q.2 * (2 * w ^ 2)) / q.2) ≤
          (w + T.width) ^ 2 + 2 * w * (μ * (D + 15 * η) + 23 * η) := by
  obtain ⟨χ, γ, φ, s, i, j, ea, rfl, rfl⟩ := h
  simp only [List.forall_mem_cons] at s
  obtain ⟨sψ, sχ, sγ, sφ, star, -⟩ := s
  have η0 := sψ.pos; have w0 := T.width_pos.trans_le l'
  obtain ⟨T', m', rfl⟩ := v.exists_frame w0
  obtain ⟨Q, q, rfl⟩ := v.exists_frame η0
  have f {α} (s : Small S _ α) := s.fits (v.subset m) l
  have f' {α} (s : Small S _ α) := s.fits (v.subset m') (l.trans l')
  have tχ := sχ.thick v m' (l.trans l'); have tγ := sγ.thick v m' (l.trans l')
  obtain ⟨W, sub, corank, tame⟩ := v.exists_tame_pad q m' (sφ.fits (v.subset q) le_rfl) (f' sφ) star.small j sφ.ne θ
  refine ⟨_, _, W, tχ, tγ, sub, fun D x few no => ?_⟩
  have := area_pos.2 sψ.ne; have := area_pos.2 sχ.ne; have := area_pos.2 sγ.ne; have := area_pos.2 sφ.ne
  have := T.unit_pos; have := T'.unit_pos; have := Q.unit_pos; have := T.width_pos
  have Λ0 : 0 ≤ 2 * T'.width ^ 2 / ((1 + θ) * φ.area) := by positivity
  obtain ⟨α, fα, few, many, gap⟩ := ((v.tower.thin_fits m).and <| (eventually_pads.1 few T m rfl).and <| (eventually_pads.1 (tχ.full l l') T m rfl).and <|
    Level.thin_bot.le (v.thin_gap_jets m m' (f sψ) (f sχ) (f' sχ) i n o b Λ0
      (ε := T.unit * T'.unit * χ.area * exc N B * (1 + θ) * φ.area * Q.width / (2 * T'.width)) (by positivity))).exists
  obtain ⟨β, fβ, no, low, high, tame⟩ := ((v.tower.thin_fits q).and <| (eventually_pads.1 no Q q rfl).and <|
    (eventually_pads.1 (tγ.full le_rfl (l.trans l')) Q q rfl).and <| (Width.hull_le v.tower.small η0 (Width.mul (sψ.thick v m l).width tγ.width)
      (ε := T'.width * Q.width / (1 + 2 * T'.width ^ 2)) (by positivity)).and (Level.thin_bot.le tame)).exists
  have := area_pos.2 fα.ne_zero; have := area_pos.2 fβ.ne_zero
  have r := v.excess_inf_space_jets₂ m (f sψ) b n o
  rw [Lin.Sub.pow_unit] at r
  have J : (sys (N ⊓ T.space) (v.jets T ψ B)).Over v.const ⊤ := over_sys.2 ⟨Class.inf _ n (v.const_space m), trivial, by rw [r]; positivity⟩
  have c₁ := v.source_pad m; have c₂ := v.source_pad m'; have c₃ := v.source_pad q; have c₄ := sub.source; have c₅ := J.source
  have c₆ := (source_mem_sys (A := B)).2 n
  replace gap := Gap.rawHull_mul_le_of_tame gap sub (V := v.pad Q β) (t := (1 + θ) * φ.area / β.area) (by convert tame using 1; rw [v.rank_pad fβ.fits]; field) J (c₃ β)
    (by positivity) Λ0
  have cut := (sub.mul_left (c₃ β)).unnormalizedHull_le_add (Λ := T'.width ^ 2 / β.area) (by positivity)
  simp (disch := first | positivity | simp only [source_mem_mul, c₁, c₂, c₃, c₄, c₅, c₆]) only [← Sys.rank_mul_hull] at gap cut
  simp only [rank_mul, size_mul, v.size_pad Q, v.rank_pad, fα.fits, fβ.fits, f sψ, f' sχ, f' sγ, rank_sys, r] at gap cut no
  simp only [one_div_mul_eq_div, show v.variety.const = v.const from rfl] at no few many low
  refine no ⟨?_, ?_⟩
  · replace low := low _ (sq_nonneg T'.width)
    rw [min_eq_left (by gcongr; linarith)] at low
    linear_combination (norm := (apply le_of_eq; field)) low + cut / (Q.unit * T'.unit * γ.area) +
      Q.width ^ 2 / γ.area / θ * (corank / T'.unit + 4 * Q.width * (l + l'))
  · replace many := many (2 * a * T'.width ^ 2) (by positivity)
    replace high := high Q q rfl (2 * T'.width ^ 2) (by positivity)
    rw [min_eq_right (by grw [l', ← a2]; linarith)] at many
    rw [show (1 + θ) * φ.area / β.area * (2 * T'.width ^ 2 / ((1 + θ) * φ.area)) = 2 * T'.width ^ 2 / β.area by field, mul_assoc 2 (_ / _),
      show 2 * T'.width ^ 2 / ((1 + θ) * φ.area) * (ψ.area / α.area) = 2 * a * T'.width ^ 2 / α.area by rw [ea]; field,
      show 2 * (2 * a * T'.width ^ 2 / α.area) = 4 * a * T'.width ^ 2 / α.area by ring, mul_assoc (v.pad T α)] at gap
    linear_combination (norm := (apply le_of_eq; field)) gap / (Q.unit * T'.unit * γ.area * T.unit * ψ.area * exc N B) + high +
      (1 + θ) * (φ.area / γ.area) * (χ.area / ψ.area) * (few + many) + Q.width * (35 * l' + 25 * l)

end SteinbergRankThree.Descent.Relations
