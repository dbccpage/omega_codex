import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.GenericPoint
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.FramedPieces

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Rotations Filter Topology MeasureTheory

theorem _root_.SteinbergRankThree.Rotations.sub_lower_apply {G : HaarGroup} (E : Profile G) {a : ℝ} (p : 0 < a) (g) : (E - E.lower a) g = min (E g) a := by
  have := E.nonneg g
  simp; grind

theorem _root_.SteinbergRankThree.Rotations.tendsto_part {G : HaarGroup} {F : Profile G → Profile G} {t τ : ℝ} (p : 0 < t) (l : ∀ E, F E ≤ E)
    (h : ∀ (E : Profile G) g, (E g ≤ τ → F E g ≤ t) ∧ (E g = τ → F E g = t)) :
    Tendsto F (plateau G τ) (plateau G t) ∧ Tendsto (fun E => (F E).area / volume.real (tsupport E)) (plateau G τ) (𝓝 (t ^ 2)) := by
  have fin (E : Profile G) := E.hasCompactSupport.measure_lt_top (μ := volume).ne
  have sub (E) : {g | F E g = t} ⊆ tsupport (F E) := fun g (e : _ = t) => subset_closure (by simp [e, p.ne'])
  have a (E : Profile G) : volume.real {g | E g = τ} ≤ volume.real {g | F E g = t} :=
    measureReal_mono (fun g => (h E g).2) (measure_ne_top_of_subset (sub E) (fin _))
  have b (E) := measureReal_mono (sub E) (fin _)
  have c (E) := measureReal_mono (tsupport_subset (l E)) (fin _)
  have k : ∀ᶠ E in plateau G τ, ∀ g, F E g ≤ t := plateau_bounds.mono fun E k g => (h E g).1 (k.2 g)
  have s := tendsto_share_plateau (G := G) (t := τ)
  refine ⟨tendsto_plateau (fun V n => (plateau_support n).mono fun E => (tsupport_subset (l E)).trans) k
    (s.squeeze' tendsto_const_nhds (.of_forall fun E => ?_) (.of_forall fun E => div_le_one_of_le₀ (b E) measureReal_nonneg)),
    Tendsto.squeeze' (mul_one (t ^ 2) ▸ s.const_mul (t ^ 2)) tendsto_const_nhds (.of_forall fun E => ?_) (k.mono fun E k => ?_)⟩
  · obtain e | q := (measureReal_nonneg (μ := volume) (s := {g | E g = τ})).eq_or_lt
    · rw [← e, zero_div]; positivity
    · exact div_le_div₀ measureReal_nonneg (a E) (by linarith [a E, b E]) (c E)
  · grw [← mul_div_assoc, le_area (ψ := F E) (V := {g | E g = τ}) p.le fun g e => ((h E g).2 e).ge]
  · have := (F E).peak_nonneg
    exact div_le_of_le_mul₀ measureReal_nonneg (sq_nonneg _) (by grw [area_le, c E, peak_le.2 k])

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {T T' T'' : Frame Ω G P} {β E E' : Profile G} {Y Z : Ω.Sub Unit} {V : Set G} {a τ d : ℝ}

theorem exists_deep (m : T ∈ v.frames) (m' : T' ∈ v.frames) (m'' : T'' ∈ v.frames) (b : S.Fits T β) (b' : S.Fits T' β) (w : S.bound * τ ≤ T.width)
    (d₁ : Disjoint T.sites T'.sites) (d₂ : Disjoint T.sites T''.sites) (d₃ : Disjoint T'.sites T''.sites)
    (y : v.const Y) (z : v.const Z) (oY : On T.sitesᶜ Y) (oZ : On T.sitesᶜ Z) (lY : Y ≤ T'.space) (lZ : Z ≤ T'.space) (p : 0 < a) (l : a ≤ τ)
    (nV : V ∈ 𝓝 1) (sm : tsupport β ⊆ V ∧ β.peak ≤ τ) (r : ∃ᶠ x in S.generic, v.Rational x ∧ Divides v.const x V τ T T')
    (h : Y = T'.space ∧ d ≤ τ ^ 2 * v.sizeAt τ (v.framed T' T'' β Y Z) - a ^ 2 * v.sizeAt a (v.framed T' T'' β Y Z) ∨
      Z = ⊥ ∧ ∃ t > 0, t + a < τ ∧ d ≤ t ^ 2 * v.sizeAt t (v.framed T' T'' β Y Z)) :
    ∃ (f : Profile G → ℝ) (d' : ℝ), d ≤ d' ∧ Tendsto f (plateau G τ) (𝓝 d') ∧ ∀ᶠ E : Profile G in plateau G τ, T.unit * f E ≤
      exc (Y ⊓ T.K v.pt (E - E.lower a)) (Z ⊔ T'.space ⊓ T''.K v.pt β ⊔ T.D T' β ⊔ T.K v.pt E) / volume.real (tsupport E) := by
  let q := v.framed T' T'' β Y Z
  have n := v.const_space m'
  have f : q.In v.field.toClass := ⟨v.const_le y, Class.sup _ (v.const_le z) (Class.inf _ (v.const_le n) (v.field_K m'' β)), v.field_K m' β⟩
  have e {E} (k : S.Fits T E) : exc (Y ⊓ T.space) (Z ⊔ T'.space ⊓ T''.K v.pt β ⊔ T.D T' β ⊔ T.K v.pt E) = T.unit * E.area * v.sizeOn E q := by
    rw [← v.excess_eq_sizeOn m k f.ker ⟨oY, Class.sup _ oZ (Class.inf _ (On.mono T'.on_space d₁.subset_compl_left) (v.dom_K m'' d₂ β).2),
      (v.dom_K m' d₁ β).2⟩, framed_ker, v.jets_K m k m' d₁ b b', ← sup_assoc]; rfl
  have fit : ∀ᶠ E in plateau G τ, S.Fits T E := by
    filter_upwards [plateau_support S.nhd_mem, plateau_peak] with E s k using ⟨b.mem, s, k ▸ w⟩
  have le (E : Profile G) : E - E.lower a ≤ E := fun g => by simp [E.nonneg g]
  obtain ⟨rfl, h⟩ | ⟨rfl, t, t₀, t₁, h⟩ := h
  · obtain ⟨u, k⟩ := tendsto_part (τ := τ) p le fun E g => by simp; grind
    refine ⟨_, _, h, (tendsto_area_plateau.mul (v.tendsto_sizeOn (p.trans_le l) f)).sub (k.mul ((v.tendsto_sizeOn p f).comp u)), fit.mono fun E k => ?_⟩
    suffices T.unit * E.area * v.sizeOn E q - T.unit * (E - E.lower a).area * v.sizeOn (E - E.lower a) q ≤ _ from
      (div_le_div_of_nonneg_right this measureReal_nonneg).trans_eq' (by simp only [Function.comp]; ring)
    rw [← e k, ← e (k.mono (le E))]
    have x : Z ⊔ T'.space ⊓ T''.K v.pt β ⊔ T.D T' β ≤ T'.space := by simp [lZ]
    generalize Z ⊔ T'.space ⊓ T''.K v.pt β ⊔ T.D T' β = X at x
    suffices exc (T'.space ⊓ T.space) (X ⊔ T.K v.pt E) ≤ _ + exc (T'.space ⊓ T.K v.pt (E - E.lower a)) (X ⊔ T.K v.pt E) from sub_le_iff_le_add'.2 this
    grw [excess_triangle₄ _ ((X ⊔ T.K v.pt (E - E.lower a)) ⊓ T'.space), Jets.excess_inf_of_le₈ inf_le_left, sup_inf_assoc_of_le _ x, inf_comm (T.K ..)]
    simp [exc, sup_assoc, sup_left_comm]
  · obtain ⟨u, k⟩ := tendsto_part (G := G) (τ := τ) t₀ (lower_le_self · (τ - t)) fun E g => by simp; grind
    refine ⟨_, _, h, k.mul ((v.tendsto_sizeOn t₀ f).comp u), ?_⟩
    filter_upwards [fit, plateau_support nV, plateau_peak] with E k s j
    suffices T.unit * (E.lower (τ - t)).area * v.sizeOn (E.lower (τ - t)) q ≤ _ from
      (div_le_div_of_nonneg_right this measureReal_nonneg).trans_eq' (by simp only [Function.comp]; ring)
    rw [← e (k.mono (lower_le_self E _))]
    have c (A B C : Ω.Sub Unit) := (Continuous.tendsto (by fun_prop : Continuous fun D => exc A (B ⊔ D ⊔ C)) _).comp (T.tendsto_D_lower T' β)
    refine le_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((c ..).mono_left inf_le_left) (eventually_mem_nhdsWithin.mono fun δ δ₀ => ?_)
    have rel {γ} (l : γ ≤ β) (E) := ((v.values_K m'' β).sup (v.values_const (v.const_D m m' d₁ (b.mono l) (b'.mono l)))).sup (v.values_K m E)
    have i (x N γ E) : exc (Y ⊓ N) (⊥ ⊔ T'.space ⊓ T''.K x β ⊔ T.D T' γ ⊔ T.K x E) = exc (Y ⊓ N) (T''.K x β ⊔ T.D T' γ ⊔ T.K x E) := by
      have h := sup_inf_pow (Frame.off_indep_space (T := T') (On.mono (T''.on_K x β) d₃.subset_compl_left))
        (Frame.off_indep_space (On.mono (T.on_K x E) d₁.subset_compl_right))
      rw [pow_unit] at h
      refine (excess_mono₃ le_rfl (by grw [inf_le_right, bot_sup_eq])).antisymm' ((excess_mono₃ le_rfl ?_).trans (Jets.excess_inf_of_le₈ (inf_le_left.trans lY)).le)
      rw [sup_right_comm, sup_comm, sup_inf_assoc_of_le _ (T.D_le_right ..), h]; order
    simp only [Function.comp, i]
    exact le_of_tendsto_of_tendsto_of_frequently (v.tendsto_excess₂ (v.values_const (Class.inf _ y (v.const_space m))) (rel (lower_le_self β δ) _))
      (v.tendsto_excess₂ ((v.values_const y).inf (v.values_K m _)) (rel le_rfl E)) (r.mono fun x ⟨r, h⟩ =>
        h (a := τ - t) y (r _ m'' β) oY (On.mono (T''.on_K x β) (d₂.union_left d₃).subset_compl_left) lY (by simp [s, j, sm]) (inside_lower β δ₀) (le E)
          ((peak_le (c := a).2 fun g => by simp; grind).trans_lt (by linarith)) fun g => by simp; grind)

variable {v} in
theorem Rotates.turns (h : v.Rotates) : v.Turns := by
  obtain ⟨C, V, nV, F, hF, many, h⟩ := h
  refine ⟨C, V, nV, F, hF, many, fun {s t τ η c d T₁ T₂ φ φ' α U q R} s₀ t₀ l η₀ ητ r f o deep fr d₁₂ cU oU lU sm hs ht hα hc => ?_⟩
  have τ₀ := η₀.trans_le ητ
  have a₀ : 0 < t + 3 * s := by positivity
  simp only [List.forall_mem_cons] at fr sm
  obtain ⟨⟨F₁, w₁, f₁, r₁⟩, ⟨F₂, w₂, f₂, r₂⟩, -⟩ := fr
  obtain ⟨W, wR, cW, oU⟩ := On.exists_countable oU
  have cR := (T₁.countable.union T₂.countable).union cW
  have fE (u) : (v.equation T₁ T₂ α U u u).In v.field.toClass :=
    have k {T} (m : T ∈ F) : v.field (T.K (u • v.pt) α) := v.act_K u (hF m) α ▸ v.act.mem u (v.field_K (hF m) α)
    ⟨v.const_le cU, k F₁, k F₂⟩
  have cell {t : ℝ} : ∀ᶠ E in plateau G t, S.IsCell E := by filter_upwards [plateau_support S.nhd_mem, plateau_ne_zero] with E a b using ⟨a, b⟩
  have := plateau_neBot (G := G) τ₀
  have c₀ : 0 ≤ c := (hc 1).trans' (ge_of_tendsto (v.tendsto_sizeOn τ₀ ((fE 1).mul f)) (cell.mono fun E e => v.sizeOn_nonneg e ((fE 1).mul f).ker))
  set ρ := exc U (T₁.K v.pt φ ⊔ T₂.K v.pt φ')
  have ρ₀ : 0 ≤ ρ := exc_nonneg ..
  suffices ∀ ε > 0, ρ * (d - 2 * τ ^ 2 * ε) * η ^ 4 ≤ (τ / s) ^ C * τ ^ 6 * (c + 4 * ε) from
    le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left inf_le_left)
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left inf_le_left) (eventually_mem_nhdsWithin.mono this)
  intro ε e
  have o' : q.In (On (T₁.sites ∪ T₂.sites ∪ W)ᶜ) :=
    have l := ((r₁.union_left r₂).union_left (Set.subset_compl_iff_disjoint_right.1 wR)).subset_compl_left
    ⟨On.mono o.src l, On.mono o.rel l, On.mono o.ker l⟩
  have small : ∀ᶠ β : Profile G in thin G, tsupport β ⊆ V ∧ β.peak ≤ τ := (thin_support nV).and (tendsto_peak_thin.eventually_le_const τ₀)
  obtain ⟨β, sβ, T₃, F₃, T₄, F₄, Y, Z, w₃, f₃, f₄, d₃, d₄, d₃₄, YZ, side, κ, κ₀, near⟩ : ∃ β : Profile G, (tsupport β ⊆ V ∧ β.peak ≤ τ) ∧
      ∃ T ∈ F, ∃ T' ∈ F, ∃ Y Z, C * τ ≤ T.width ∧ S.Fits T β ∧ S.Fits T' β ∧ Disjoint T.sites (T₁.sites ∪ T₂.sites ∪ W) ∧
      Disjoint T'.sites (T₁.sites ∪ T₂.sites ∪ W) ∧ Disjoint T.sites T'.sites ∧ (∀ X ∈ [Y, Z], v.const X ∧ On (T₁.sites ∪ T₂.sites ∪ W)ᶜ X ∧ X ≤ T.space) ∧
      (Y = T.space ∧ d ≤ τ ^ 2 * v.sizeAt τ q - (t + 3 * s) ^ 2 * v.sizeAt (t + 3 * s) q ∨ Z = ⊥ ∧ ∃ b > 0, b + (t + 3 * s) < τ ∧ d ≤ b ^ 2 * v.sizeAt b q) ∧
      ∃ κ > 0, ∀ {E p}, S.IsCell E → p.In v.field.toClass → p.In (On (T₁.sites ∪ T₂.sites ∪ W)) →
        |v.sizeOn E (p * v.framed T T' β Y Z) - κ * v.sizeOn E (p * q)| ≤ κ * ε := by
    obtain ⟨x, k⟩ | ⟨x, k⟩ := deep
    · obtain ⟨β, a, T, b, T', c, Y, Z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, y, h⟩ := (small.and (v.exists_framed hF many cR f o' (C * τ) e)).exists
      exact ⟨β, a, T, b, T', c, Y, Z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, .inl ⟨y x, k⟩, h⟩
    · obtain ⟨β, a, T, b, T', c, Y, Z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, y, h⟩ := (small.and (v.exists_framed_free hF many cR f o' (C * τ) e x)).exists
      exact ⟨β, a, T, b, T', c, Y, Z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, .inr ⟨y, k⟩, h⟩
  obtain ⟨y, oY, lY⟩ := YZ Y (by simp)
  obtain ⟨z, oZ, lZ⟩ := YZ Z (by simp)
  obtain ⟨RY, -, cY, oY'⟩ := On.exists_countable oY
  obtain ⟨RZ, -, cZ, oZ'⟩ := On.exists_countable oZ
  obtain ⟨T₀, F₀, w₀, d₀⟩ := many (C * τ ⊔ S.bound * τ ⊔ S.bound * α.peak) _ ((cR.union (T₃.countable.union T₄.countable)).union (cY.union cZ))
  simp only [sup_le_iff, Set.disjoint_union_right] at w₀ d₀ d₃ d₄
  obtain ⟨⟨⟨⟨d₀₁, d₀₂⟩, dW⟩, d₀₃, d₀₄⟩, dY, dZ⟩ := d₀
  replace oY' := On.mono oY' dY.subset_compl_left
  replace oZ' := On.mono oZ' dZ.subset_compl_left
  have f₀ : S.Fits T₀ β := ⟨v.subset (hF F₀), f₃.small, by nlinarith [S.one_le_bound, sβ.2, w₀.1.2]⟩
  let T := ![T₀, T₁, T₂, T₃, T₄]
  have m (i) : T i ∈ v.frames := hF (by fin_cases i <;> assumption)
  have dj : Pairwise fun i j => Disjoint (T i).sites (T j).sites := fun i j n => by
    obtain ⟨⟨_, _⟩, -⟩ := d₃; obtain ⟨⟨_, _⟩, -⟩ := d₄
    fin_cases i <;> fin_cases j <;> first | cases n rfl | assumption | exact Disjoint.symm ‹_›
  replace h := h.mono fun x h => And.intro h.1 (h.2 (T := fun i => T i.castSucc) (τ := τ)
    (by simp [Fin.forall_fin_succ, T, F₀, F₁, F₂, F₃, w₀, w₁, w₂, w₃]) (dj.comp_of_injective (Fin.castSucc_injective _)))
  have fF : (v.framed T₃ T₄ β Y Z).In v.field.toClass :=
    ⟨v.const_le y, Class.sup _ (v.const_le z) (Class.inf _ (v.const_le (v.const_space (m 3))) (v.field_K (m 4) β)), v.field_K (m 3) β⟩
  have lim {b p} (b₀ : 0 < b) (x : p.In v.field.toClass) (o) : |v.sizeAt b (p * v.framed T₃ T₄ β Y Z) - κ * v.sizeAt b (p * q)| ≤ κ * ε :=
    have := plateau_neBot (G := G) b₀
    le_of_tendsto ((v.tendsto_sizeOn b₀ (x.mul fF)).sub ((v.tendsto_sizeOn b₀ (x.mul f)).const_mul κ)).abs (cell.mono fun _ e => near e x o)
  have one {b} (b₀ : 0 < b) (l : b ≤ τ) : |b ^ 2 * v.sizeAt b (v.framed T₃ T₄ β Y Z) - κ * (b ^ 2 * v.sizeAt b q)| ≤ τ ^ 2 * (κ * ε) := by
    have k (p : JetPiece Ω) : ⟨⊤, ⊥, ⊥⟩ * p = p := by ext1 <;> simp
    have := lim (p := ⟨⊤, ⊥, ⊥⟩) b₀ ⟨Class.top _, Class.bot _, Class.bot _⟩ ⟨Class.top _, Class.bot _, Class.bot _⟩
    rw [k, k] at this
    grw [mul_left_comm, ← mul_sub, abs_mul, abs_sq, this, l]
  obtain ⟨g, d', le, tg, hg⟩ := v.exists_deep (d := κ * (d - 2 * τ ^ 2 * ε)) (hF F₀) (hF F₃) (hF F₄) f₀ f₃ w₀.1.2 d₀₃ d₀₄ d₃₄ y z oY' oZ' lY lZ a₀ l nV sβ
    (h.mono fun _ h => ⟨h.1, h.2.1⟩) <| side.imp (.imp_right fun k => by nlinarith [abs_le.1 (one τ₀ le_rfl), abs_le.1 (one a₀ l)]) <|
      .imp_right fun ⟨b, b₀, x, k⟩ => ⟨b, b₀, x, by nlinarith [abs_le.1 (one b₀ (by linarith)), (by positivity : 0 < τ ^ 2 * (κ * ε))]⟩
  have u₀ := T₀.unit_pos
  suffices T₀.unit * (ρ * d') ≤ T₀.unit * ((τ / s) ^ C * τ ^ 6 / η ^ 4 * (κ * (c + 4 * ε) + 4 - 4 * 1)) by
    grw [mul_le_mul_iff_right₀ u₀, ← le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
    exact le_of_mul_le_mul_left (by linarith) κ₀
  refine le_of_tendsto_of_tendsto ((tg.const_mul ρ).const_mul _) ((((tendsto_share_plateau.const_mul 4).const_sub _).const_mul _).const_mul _) ?_
  filter_upwards [hg, plateau_support nV, plateau_peak, plateau_nhdsSet S.nhd_mem, plateau_support (T₄.eventually_K_smul β (mul_pos κ₀ e)), cell]
    with E hg sE pE nE kE cE
  have vol : 0 < volume.real (tsupport E) := pos_of_mul_pos_right (cE.pos.trans_le E.area_le) (sq_nonneg _)
  have off {X : Ω.Sub Unit} (a : On (T₁.sites ∪ T₂.sites ∪ W)ᶜ X) (b : On T₀.sitesᶜ X) : On (T₀.sites ∪ T₁.sites ∪ T₂.sites)ᶜ X :=
    On.mono (On.inter a b) fun _ => by simp +contextual
  have o₁ (x ψ) : On (T₁.sites ∪ T₂.sites ∪ W) (T₁.K x ψ) := On.mono (T₁.on_K x ψ) (by simp [Set.union_assoc])
  have o₂ (x ψ) : On (T₁.sites ∪ T₂.sites ∪ W) (T₂.K x ψ) := On.mono (T₂.on_K x ψ) fun _ h => by simp [h]
  have k := v.generic_turns (E := E) (E' := E - E.lower (t + 3 * s)) (c := κ * (c + 4 * ε)) m dj (β := β) (by simp [T, f₀, f₃, f₄]) y z (off oY oY') (off oZ oZ') lY lZ
    (h.mono fun _ h => ⟨h.1, h.2.2 s₀ t₀ l⟩) (by simpa [T, f₁, f₂] using ⟨f₀.mem, f₁.small, w₀.2⟩) w₀.1.2 cU
    (On.mono oU (dW.union_left d₃.2).subset_compl_left) lU (by simpa [sE, pE, sm, sβ] using ⟨by linarith, by linarith⟩) nE hs ht
    (fun g => by rw [sub_lower_apply E a₀]; simpa using le_of_lt) η₀ ητ hα (by positivity) fun u => (v.eventually_node (α := α) (β := β) (c := κ * (c + ε)) m cU y z E.hasCompactSupport τ₀ (mul_pos κ₀ e)
      (fun u => show v.sizeAt τ (v.equation T₁ T₂ α U u u * v.framed T₃ T₄ β Y Z) ≤ _ by
        have := lim τ₀ (fE u) ⟨On.mono oU (by simp), o₁ _ _, o₂ _ _⟩
        nlinarith [abs_le.1 this, hc u]) u).mono fun ψ h g n => (h g n).imp_left fun h => h.trans (by have := kE n v.pt; change _ + dist (T₄.K ..) (T₄.K ..) ≤ _; linarith)
  have oo {X : Ω.Sub Unit} {A} (a : On A X) (d : Disjoint A (T₁.sites ∪ T₂.sites ∪ W)) := On.mono a d.subset_compl_right
  have x₀ := (d₀₁.union_right d₀₂).union_right dW
  have x₃ := (d₃.1.1.union_right d₃.1.2).union_right d₃.2
  simp only [T, Matrix.cons_val] at k
  rw [excess_inf_sup_of_on_compl₂ (On.mono oU (by simp)) (Class.sup _ (o₁ _ _) (o₂ _ _))
    (Class.inf _ oY (oo (T₀.on_K ..) x₀)) (Class.sup _ (Class.sup _ (Class.sup _ oZ (Class.inf _ (oo T₃.on_space x₃)
      (oo (T₄.on_K ..) ((d₄.1.1.union_right d₄.1.2).union_right d₄.2)))) (oo (T₀.on_D ..) (x₀.union_left x₃))) (oo (T₀.on_K ..) x₀))] at k
  rw [mul_left_comm]
  grw [hg, ← mul_div_assoc, div_le_iff₀ vol]
  exact k.trans_eq (by field_simp)

end SteinbergRankThree.Surface.Var
