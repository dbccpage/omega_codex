import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.BoundedFlag
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.Deficits

namespace SteinbergForms.HodgeMetricFramesVote

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P J : Type} [MulAction G P] [Fintype J] [LinearOrder J] {S : Variety Ω G P}
  {F : S.Ground} {W T : Frame Ω G P} {X : Setup F} {β Φ ν ν' : Cell G} {e : ℝ}

omit [IsRich Ω] in
theorem Star.Cuts.near {s : Star F W} {V : J → _} {t} (c : s.Cuts X V t β Φ) {A : J → Ω.Sub Unit} (y)
    (h : ∀ j ψ, max (exc (W.K (X.pt y) ψ ⊓ A j) (s.ties ⊔ W.K (X.pt y) ψ ⊓ V j y)) (exc (W.K (X.pt y) ψ ⊓ V j y) (s.ties ⊔ W.K (X.pt y) ψ ⊓ A j)) ≤ e) :
    (∀ j ∈ t, exc (W.K (X.pt y) β ⊓ A j) (below s.ties (W.space ⊓ A ·) j) ≤ e + Fintype.card J * e) ∧
      ∀ j ∉ t, exc (W.space ⊓ A j) (below (s.ties ⊔ W.K (X.pt y) Φ) (W.space ⊓ A ·) j) ≤ e + Fintype.card J * e := by
  have b := excess_below_le_card_mul fun j => le_of_max_le_right (h j 0)
  have a (j) := le_of_max_le_left (h j 0)
  rw [W.K_zero] at a b
  refine ⟨fun j m => (excess_triangle₄ ..).trans (add_le_add ?_ (b j)), fun j m => ?_⟩
  · exact (excess_mono₃ le_rfl (sup_le le_sup_left (c.inside y j m))).trans (le_of_max_le_left (h j β))
  · rw [below, sup_right_comm]
    refine (excess_triangle₄ ..).trans (add_le_add ?_ ((excess_sup_right_le ..).trans (b j)))
    exact (excess_mono₃ le_rfl (sup_le (le_sup_of_le_left le_sup_left) (c.outside y j m))).trans (a j)

theorem Star.relations {s r : Star F W} {d} (fits : (s.mul r d).Fits) {x} (g : F.Generic x) {ι : J → Type} [∀ j, Finite (ι j)] {f : ∀ j, Ω.Map (ι j) Unit}
    {A : J → Ω.Sub Unit} {K : Ω.Sub Unit} {t : Finset J} {δ : ℝ} (o : ∀ j, On r.sitesᶜ (f j).graph) (range : ∀ j, (f j).range = W.space ⊓ A j)
    (a : ∀ j, On s.sites (A j)) (all : univ.sup (W.space ⊓ A ·) = W.space ⊓ s.space) (core : S.Fits W Φ) (ok : On r.sites K) (le : K ≤ r.space)
    (thin : W.space ⊓ K ≤ r.ties ⊔ W.K x β ⊓ r.space) (cell : exc r.space K ≤ r.mass + δ) (p : 0 ≤ e)
    (h : (∀ j ∈ t, exc (W.K x β ⊓ A j) (below s.ties (W.space ⊓ A ·) j) ≤ e) ∧
      ∀ j ∉ t, exc (W.space ⊓ A j) (below (s.ties ⊔ W.K x Φ) (W.space ⊓ A ·) j) ≤ e) :
    let Q j := r.space.pow (ι j) ⊓ (f j).preimage (below (s.ties ⊔ r.ties) (W.space ⊓ A · ⊓ r.space) j)
    let C j := (f j).preimage (below (s.ties ⊔ W.K x Φ) (W.space ⊓ A ·) j)
    ∑ j ∈ t, (exc (K.pow _) (Q j) + exc (Q j) (C j ⊔ K.pow _)) ≤ 3 * (Fintype.card J * e) + W.unit * Φ.area * s.mass * δ ∧
      W.unit * Φ.area * s.mass - Fintype.card J * e ≤ ∑ j ∈ t, exc ⊤ (C j) := by
  have k : s.Fits := ⟨fits.1, fun i => (le_add_of_nonneg_right r.size_nonneg).trans (fits.2 i)⟩
  have ot := r.on_space; have ow := W.on_space; have os := s.on_star_relations; have z := r.apart
  refine sum_relations o range (by sites [W.on_K x Φ]) ot ok le p (fun j m => ?_) h.2 (all ▸ k.excess_star_jets core g) ?_ cell
  · have l := below_inf_le (Δ := s.ties) (X := (W.space ⊓ A ·)) (T := r.space) (by sites) (fun j => by sites [a j]) le_rfl j
    refine (excess_mono₃ ?_ ?_).trans (((excess_sup_right_le _ _ r.ties).trans (excess_inf_right_le _ _ r.space)).trans (h.1 j m))
    · have z := s.apart; have a := a j
      grw [inf_right_comm, thin, Indep.sup_inf (by sites [r.on_star_relations]) (by sites [W.on_K x β])]; order
    · grw [l, below, below, sup_right_comm]
  · rw [all, inf_assoc, mul_assoc]; exact fits.excess_star_jets core g

variable (F) in
def IsTwig (R : Set Site) (N : Ω.Sub Unit) (K : P → Ω.Sub Unit) (w μ : ℝ) : Prop :=
  ∀ W ∈ F.frames, Disjoint W.sites R → (∀ i, w ≤ W.width i) → ∀ ε > 0, ∃ (r : Star F W) (K' : P → Ω.Sub Unit), r.sites = R ∧ r.space = N ∧ r.mass = μ ∧ r.size = w ∧
    (∀ x, On R (K' x) ∧ K' x ≤ N ∧ exc N (K' x) ≤ μ + ε ∧ dist (K' x) (K x) ≤ ε) ∧
      ∀ᶠ γ : Cell G in G.thin, ∀ (x) (u : G), S.Fits W (γ.about u) → W.space ⊓ K' (u • x) ≤ r.ties ⊔ W.K x (γ.about u) ⊓ N

omit [IsRich Ω] in
theorem isTwig_box {T' : Frame Ω G P} {w : ℝ} (m : T ∈ F.frames) (m' : T' ∈ F.frames) (d : Disjoint T.sites T'.sites) (f : S.Fits T ν) (f' : S.Fits T' ν')
    (z : ν ≠ 0) (z' : ν' ≠ 0) (l : ∀ i, T.width i ≤ w) (l' : ∀ i, T'.width i ≤ w) :
    IsTwig F (T.sites ∪ T'.sites) (T.space ⊓ T'.space) (T.box T' · ν ν') (w + w) (T.unit * ν.area * (T'.unit * ν'.area)) := fun W mW off wide ε e => by
  obtain ⟨o, o'⟩ := Set.disjoint_union_right.1 off
  have u := T.unit_pos; have u' := T'.unit_pos; have a := ν.area_nonneg
  obtain ⟨δ, p, small⟩ := ((Continuous.tendsto' (f := fun δ => T.unit * (ν.area + δ) * (T'.unit * (ν'.area + δ))) (by fun_prop) 0
    (T.unit * ν.area * (T'.unit * ν'.area)) (by simp)).eventually_le_const (lt_add_of_pos_right _ e)).exists_gt
  obtain ⟨A, i, -, -, area⟩ := ν.exists_outside univ_mem p
  obtain ⟨B, i', -, -, area'⟩ := ν'.exists_outside univ_mem p
  have rank (x) : exc (T.space ⊓ T'.space) (T.box T' x A B) ≤ T.unit * ν.area * (T'.unit * ν'.area) + ε :=
    (Frame.excess_box_eq_mul d ..).trans_le ((mul_le_mul (by grw [T.excess_space_le₂, area]) (by grw [T'.excess_space_le₂, area']) (exc_nonneg ..) (by positivity)).trans small)
  refine ⟨.mul (.leaf m f z l T.countable le_rfl o) (.leaf m' f' z' l' T'.countable le_rfl o') d, (T.box T' · A B), rfl, rfl, rfl, rfl,
    fun x => ⟨T.on_box .., T.box_le .., rank x, ?_⟩, ?_⟩
  · have := rank x
    rw [← S.exc_K f x, ← S.exc_K f' x, ← Frame.excess_box_eq_mul d, excess_of_ge₂ (T.box_le ..), excess_of_ge₂ (T.box_le ..)] at this
    rw [dist_of_le (T.box_anti T' x i.le i'.le)]; linarith
  filter_upwards [i.margin_right, i'.margin_right] with γ h h' x g c
  have w₀ := (T.width_pos 0).trans_le (l 0)
  have p := S.le_D_sup (A := 0) (f.of_width_le c.mem fun i => by linarith [l i, wide i]) f o c x (by simpa using h.about g)
  have q := S.le_D_sup (A := 0) (f'.of_width_le c.mem fun i => by linarith [l' i, wide i]) f' o' c x (by simpa using h'.about g)
  rw [W.K_zero, ← Frame.K_smul] at p q
  have := W.on_space; have := T.on_space; have := T'.on_space; have := W.on_K x (γ.about g)
  show _ ≤ W.D T ν ⊔ W.D T' ν' ⊔ _
  grw [Frame.box, Indep.inf_sup (by sites [T.on_K (g • x) A]) (by sites [T'.on_K (g • x) B]), inf_comm T.space (T'.K ..), ← inf_assoc, ← inf_assoc, p, q,
    Indep.sup_inf (by sites [W.on_D T ν]) (by sites), Indep.sup_inf (by sites [W.on_D T' ν']) (by sites)]
  order

omit [Fintype J] [LinearOrder J] in
theorem exists_tile {n : ℕ} [Fintype J] {t : Fin n → Finset J} {d : J → ℝ} {m : Fin n → ℝ} {a c : ℝ} (h : Pairwise fun i j => Disjoint (t i) (t j))
    (d₀ : ∀ j, 0 ≤ d j) (a₀ : 0 < a) (c₀ : 0 ≤ c) (l : a ≤ ∑ i, m i) (k : ∑ j, d j ≤ a * c) : ∃ i, ∑ j ∈ t i, d j ≤ m i * c := by
  classical
  refine (exists_le_of_sum_le (nonempty_of_sum_ne_zero (a₀.trans_le l).ne') ?_).imp fun _ => And.right
  grw [← sum_biUnion (h.set_pairwise _), sum_le_univ_sum_of_nonneg d₀, k, l, sum_mul]

theorem Setup.exists_near (H : ∀ θ > 0, X.Chow θ) {θ : ℝ} (θ₀ : 0 < θ) :
    ∃ C > 0, ∃ M > 0, ∀ (D : Degrees X) {U N K w μ}, IsTwig F U N K w μ → U.Countable → Disjoint D.sites U →
    F.const N → 0 < w → ∀ B > 0, ∀ ε > 0, ∃ (u : G) (A 𝓖 ρ : _), X.Likely θ 𝓖 ∧ D.deficit B A ≤ M * (D.vol (B + C * w) - D.vol B) * μ ∧
      ((∀ y, ρ y ∈ Set.Icc 0 1) ∧ D.mean ρ ≤ ε) ∧ ∀ᶠ y in 𝓖, dist (A y) (K (u • X.pt y)) ≤ ρ y + ε := by
  obtain ⟨C, C₁, c, c₀, H⟩ := X.exists_flag H θ₀
  have C₀ := one_pos.trans C₁
  refine ⟨C, C₀, 3 * ((3 * C) ^ (2 * G.m) / c), by positivity, fun D U N K₀ w μ twig cU off const w₀ B B₀ ε e => ?_⟩
  obtain ⟨ε, rfl⟩ : ∃ a, ε = 8 * a := ⟨ε / 8, by ring⟩
  replace e : 0 < ε := by linarith
  obtain ⟨W, mW, width, R, sub, count, away, root⟩ : ∃ W ∈ F.frames, W.width = (fun _ => C * w) ∧
      ∃ R, W.sites ⊆ R ∧ R.Countable ∧ Disjoint (U ∪ D.sites) R ∧ X.Spanned 0 R fun _ => W.space := by
    obtain ⟨W, m, w⟩ := F.exists_frame (Width.pos_const.2 (mul_pos C₀ w₀))
    obtain ⟨R, l, c, s⟩ := X.spanned_const (F.const_space m) W.countable
    obtain ⟨g, d⟩ := Site.exists_disjoint c (cU.union D.countable)
    exact ⟨_, F.move_mem m g, w, _, Set.image_mono l, c.image g, d, s.move g⟩
  have apart := away.mono_left Set.subset_union_left
  have uW := W.unit_pos
  have cW := cap_pos W
  obtain ⟨r, K', rfl, rfl, rfl, rsize, larger, thin⟩ := twig W mW (apart.mono_right sub).symm (fun _ => width ▸ le_mul_of_one_le_left w₀.le C₁.le) ε e
  have μ₀ := r.mass_pos
  obtain ⟨n, Φ, β, u, J, _, _, tile, disjoint, total, core, H⟩ := H w w₀ W mW width _ thin
    (fun x u _ => by grw [(larger _).2.1, about_zero, W.K_zero, ← le_sup_right])
  set q : ℝ := Fintype.card J * (1 + Fintype.card J) * cap W with hq
  obtain ⟨δ, d₀ : 0 < δ, small⟩ := (eventually_mem_nhdsWithin.and <| eventually_all.2 fun t =>
    (eventually_mul_le (2 * q) (mul_pos uW (core t).1)).and (eventually_mul_le (3 * q) (mul_pos (mul_pos uW (core t).1) e))).exists
  obtain ⟨𝓖, likely, H⟩ := H δ d₀
  obtain ⟨s, V, d, size, cuts, has, j₀, top⟩ := H _ ((cU.union D.countable).union count)
  obtain ⟨d, dR⟩ := Set.disjoint_union_left.1 d
  have dT := d.mono_left Set.subset_union_left
  have m₀ := s.mass_pos
  have fits : (s.mul r dT.symm).Fits := ⟨mW, fun i => by rwa [width, Star.mul_size, rsize]⟩
  have fs : s.Fits := ⟨mW, fun i => by rw [width]; linarith⟩
  have choice (j) : ∃ A, (j = j₀ → A = s.top X) ∧ X.Spanned s.size s.sites A ∧ (∀ y, A y ≤ s.space) ∧
      ∀ᶠ y in 𝓖, s.Near δ (A y) (V j y) ∧ s.Near δ (V j y) (A y) := by
    obtain rfl | n := eq_or_ne j₀ j
    · have n : s.Near δ s.space s.space := .near_of_excess_le_mul_mass s.on_space s.on_space (by simp; positivity)
      exact ⟨_, fun _ => rfl, (has j₀).spanned, fun _ => le_rfl, .of_forall fun _ => by rw [top]; exact ⟨n, n⟩⟩
    · simpa only [n.symm, false_imp_iff, true_and] using (has j).near
  choose A top span le near using choice
  choose ι _ f form avoids range using fun j => ((root.inf (span j) dR).mono (b := C * w) (by linarith) (away.union_right d).subset_compl_left).exists_form
  have on (j y) : On r.sitesᶜ (f j y).graph := On.mono (avoids j y) (by simp)
  have oT := On.compl r.on_space off
  have all (y) : univ.sup (W.space ⊓ A · y) = W.space ⊓ s.space :=
    (Finset.sup_le fun j _ => inf_le_inf_left _ (le j y)).antisymm (le_sup_of_le (mem_univ j₀) (by rw [top j₀ rfl]))
  have sum := D.sum_le (Δ := s.ties ⊔ r.ties) (A := fun j y => W.space ⊓ A j y ⊓ r.space) B₀ (by positivity) form
    (fun j y => On.mono (avoids j y) (by simp)) fits.const (by sites [s.on_star_relations, r.on_star_relations]) const oT
    (fun j y => by rw [image_pow (On.indep_compl r.on_space (on j y)).symm, range, pow_unit]; rfl)
    fun y => (excess_mono₃ (Finset.sup_le fun j _ => by grw [le j y, inf_assoc]; rfl) le_rfl).trans fits.excess_star_le_mul_mass
  have gain := sub_nonneg.2 (D.vol_mono B₀ (mul_pos C₀ w₀).le)
  generalize D.vol (B + C * w) - D.vol B = v at gain sum ⊢
  obtain ⟨t, good⟩ := exists_tile (m := fun t => W.unit * (Φ t).area * s.mass) (a := W.unit * (w ^ (2 * G.m) * c) * s.mass)
    (c := (3 * C) ^ (2 * G.m) / c * v * r.mass) disjoint (fun j => D.nonneg (ι := ι j) _ B₀) (by positivity) (by positivity)
    (by grw [total, mul_sum, sum_mul]) (sum.trans_eq (show v * (cap W * (s.mass * r.mass)) = _ by
      rw [cap, G.vol_smul, width, G.vol_const]; field_simp; ring))
  obtain ⟨a₀, fΦ, fβ, margin⟩ := core t
  have rel := near |> eventually_all.2 |>.mono fun y n => s.relations (K := K' (u t • X.pt y)) (β := β t) fits (X.generic y)
    (on · y) (range · y) (fun j => (span j).on y) (all y) fΦ (larger _).1 (larger _).2.1
    (by simpa [about_about, fβ] using margin (X.pt y) (u t)) (larger _).2.2.1 (by positivity)
    ((cuts t).near y fun j ψ => max_le ((n j).1.excess_kernel_inf_le_of_near fs ..) ((n j).2.excess_kernel_inf_le_of_near fs ..))
  have one : W.unit * (Φ t).area * s.mass ≤ 1 := by grw [s.mass_le_one, mul_one, ← S.exc_K fΦ S.nonempty.some, excess_le_rk₂, rk_le_one]
  have e₁ := mul_le_mul_of_nonneg_right (small t).1 m₀.le
  have e₂ := mul_le_mul_of_nonneg_right (small t).2 m₀.le
  rw [hq] at e₁ e₂
  obtain ⟨N, lo, hi⟩ : ∃ N : ℕ, 2 ≤ N * (W.unit * (Φ t).area * s.mass) ∧ N * (W.unit * (Φ t).area * s.mass) ≤ 3 := by
    have p : 0 < W.unit * (Φ t).area * s.mass := by positivity
    exact ⟨_, (div_le_iff₀ p).1 (Nat.le_ceil _), by grw [Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ p.ne']; linarith⟩
  have copies (a : J → ℝ) : ∑ l : Fin N × tile t, a l.2 = N * ∑ j ∈ tile t, a j := by simp [Fintype.sum_prod_type, sum_attach]
  have N₀ := N.cast_nonneg (α := ℝ)
  let Q j y := r.space.pow (ι j) ⊓ (f j y).preimage (below (s.ties ⊔ r.ties) (W.space ⊓ A · y ⊓ r.space) j)
  let E j y := (f j y).preimage (below (s.ties ⊔ W.K (X.pt y) (Φ t)) (W.space ⊓ A · y) j)
  let K y := K' (u t • X.pt y)
  obtain ⟨Z, ρ, deficit, mean, dist⟩ := D.exists_near (J := Fin N × tile t) (Q := fun l => Q l.2) (C := fun l => E l.2) (K := K) (e := 6 * ε) B₀ e
    (cU.union D.countable) Set.subset_union_right const oT
    (fun l => .preimage (form _) (((Built.const fs.const).sup (.K _ mW fΦ)).sup (.finsetSup _ fun j => by
      simpa only [range, Pi.inf_apply] using Built.range (form j))))
    (fun l y => Class.HasMap.preimage (avoids _ y) (Class.sup _ (by sites [s.on_star_relations, W.on_K (X.pt y) (Φ t)])
      (Class.finsetSup _ fun j _ => by sites [W.on_space, (span j).on y]))) (fun _ => On.inl (larger _).1) (fun _ => (larger _).2.1) <| rel.mono fun y h => by
    rw [copies fun j => exc ((K y).pow _) (Q j y) + exc (Q j y) (E j y ⊔ (K y).pow _), copies fun j => exc ⊤ (E j y)]
    exact ⟨(mul_le_mul_of_nonneg_left h.1 N₀).trans (by linarith [mul_le_mul_of_nonneg_left e₂ N₀, mul_le_mul_of_nonneg_left hi e.le]),
      le_trans (by linarith [mul_le_mul_of_nonneg_left e₁ N₀]) (mul_le_mul_of_nonneg_left h.2 N₀)⟩
  refine ⟨u t, Z, 𝓖, ρ, likely, ?_, ⟨mean.1, mean.2.trans (by linarith)⟩, dist.mono fun y l => ?_⟩
  · grw [deficit, copies fun j => D.deficit B (Q j), show ∑ j ∈ tile t, D.deficit B (Q j) ≤ _ from good, ← mul_assoc, hi]; exact Eq.le (by ring)
  · exact (dist_triangle ..).trans ((add_le_add l (larger _).2.2.2).trans (by linarith))

end SteinbergForms.HodgeMetricFramesVote
