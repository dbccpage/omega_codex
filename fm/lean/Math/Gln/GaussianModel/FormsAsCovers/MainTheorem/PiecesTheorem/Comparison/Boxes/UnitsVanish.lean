import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.Poles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.EffectiveThetas

noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Integers GaussianFoundations.Laurent Lin.Sub Filter Topology MeasureTheory Powers Powers.Bands
open Grand (Arith thetaCode)
open FormsAsCovers.Cover (Formula)

variable {L L₁ : Lin} [World L] [Arith L] [World L₁] [Sheaves L₁] [Places L₁] {Y : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Y} {S : Realisation M L₁} {ι : Type} [Finite ι]
  {φ : Y → ℝ} {ε : ℝ}

local notation "𝔽" => CoverField.of M

variable (S) in
theorem eventually_grafts {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (k : FactorDiagonalFamily S.curve) (q : Onto Z Y) (le : M.field ≤ N.field) (act : ∀ u (X : L.Sub Unit), M.field X → N.act u X = M.act (q u) X) :
    ∀ᶠ p : Copy L₁ L in S.ext.copies, ∀ {L₂ : Lin} [World L₂] [Sheaves L₂] [Places L₂] (R : Realisation N L₂),
      ∃ g : CurveEmbeddingData k R.curve, g.q = q ∧ ∀ ⦃ι : Type⦄ [Finite ι] (X : L₁.Sub ι), (g.dom X ↔ p.dom X ∧ M.field (p X)) ∧ g.emb X = R.ext (p X) := by
  have const {X : L₁.Sub Unit} (x : S.curve.C X) : ∀ᶠ p : Copy L₁ L in S.ext.copies, (p.dom X ∧ M.field (p X)) ∧ Neutral (p X) :=
    (Powers.Bands.incl_back S (S.curve.alg_of_const x)).mono fun p h => ⟨⟨h.1, h.2 ▸ M.field.incl_mem _⟩, p.neutral h.1 (S.curve.C.neutral x)⟩
  filter_upwards [eventually_countable_forall.2 fun n => eventually_separable S (k.F n).isSeparable_K (Set.forall_mem_image.2 fun _ _ => (k.F n).alg_K _) fun u =>
      Set.forall_mem_image.2 fun φ p => ⟨_, IsProfile.shift p u, ((k.F n).tr_K p u).symm⟩,
    eventually_countable_forall.2 fun t : ℕ × ℕ × ℕ × ℚ => const ((k.F t.1).const_Γ ((k.F t.2.1).K (Y.shift (Y.real t.2.2.2) (k.γ t.2.2.1)))),
    eventually_countable_forall.2 fun n => (eventually_countable_ball ((Set.countable_range (mass ∘ Sum.elim k.α k.γ)).insert 1)).2 fun w _ => const ((k.F n).const_T w)] with p K Γ T L₂ _ _ _ R
  let f : PartialFieldEmb ⟨p.dom, p.closed, fun g _ => p.dom_perm g⟩ L := ⟨p.emb, fun g _ => p.map_perm g⟩
  replace K (n φ) (h : IsProfile φ) := K n _ ⟨φ, h, rfl⟩
  exact ⟨⟨into f M.field, R.ext.toFieldEmbedding.compPartialFieldEmb (f.restrict fun _ _ _ h => (into_apply.1 h).1), q, fun n _ h => into_apply.2 ⟨(K n _ h).1, (K n _ h).2.1⟩,
    fun h => R.alg (le (into_apply.1 h).2), fun n u _ h => (R.tr_ext (le (K n _ h).2.1) u).trans (congrArg (R.ext ·) ((act u _ (K n _ h).2.1).trans
      (((K n _ h).2.2 _).symm.trans (congrArg (p ·) ((k.F n).tr_K h _))))),
    fun h b => have l := p.ht_le (into_apply.1 h).1 b; ⟨R.ext.bdl_iff.2 l.1, (R.ext.ht_eq l.1).trans_le l.2⟩,
    fun m n i t => (Γ (m, n, i, t)).imp into_apply.2 (R.const ·), fun n w m => (T n w m).imp into_apply.2 (R.const ·)⟩, rfl, fun _ _ _ => ⟨into_apply, rfl⟩⟩

theorem exists_turned (f : Formula S.curve ι) : ∃ g : Formula S.curve ι, (∀ y, g.first y = f.second y) ∧ (∀ y, g.second y = f.first y) ∧ ∀ p, g.copy p = (𝔽).swap (f.copy p) := by
  unfold Formula.first Formula.second Formula.copy
  induction f with
  | left X a b => exact ⟨.right X a b, by simp⟩
  | right X a b => exact ⟨.left X a b, by simp⟩
  | inf _ _ a b => obtain ⟨⟨f, a⟩, g, b⟩ := And.intro a b; exact ⟨.inf f g, by simp [a, b]⟩
  | sup _ _ a b => obtain ⟨⟨f, a⟩, g, b⟩ := And.intro a b; exact ⟨.sup f g, by simp [a, b]⟩
  | map m _ a => obtain ⟨f, a⟩ := a; exact ⟨.map m f, by simp [a]⟩
  | comap m _ a => obtain ⟨f, a⟩ := a; exact ⟨.comap m f, by simp [a]⟩
  | perm g _ a => obtain ⟨f, a⟩ := a; exact ⟨.perm g f, by simp [a]⟩
  | relComp _ _ a b => obtain ⟨⟨f, a⟩, g, b⟩ := And.intro a b; exact ⟨.relComp f g, by simp [a, b]⟩

theorem has_turned {f g : Formula S.curve (Unit ⊕ Unit)} {D} (a : ∀ y, g.first y = f.second y) (b : ∀ y, g.second y = f.first y) (h : f.Has D ε) : g.Has D.flip ε := by
  have same {ι : Type} [Finite ι] (f : Formula S.curve ι) : ∀ᶠ y in S.curve.generic, rk (f.second y) = rk (f.first y) := f.exists_rk.choose_spec.mono fun _ h => h.2.trans h.1.symm
  filter_upwards [h, same f, same (.map .fst f), same (.map .snd f), same (.comap .inl f), same (.comap .inr f)] with y h e₁ e₂ e₃ e₄ e₅
  rw [a, b, show D.flip.flip = D by simp [FormsAsCovers.Cover.Triple.flip]]
  refine ⟨?_, h.2.symm⟩
  have := h.1
  simp only [Formula.first, Formula.second, Formula.eval] at e₁ e₂ e₃ e₄ e₅ this ⊢
  cases this; constructor <;> simpa only [e₁, e₂, e₃, e₄, e₅]

theorem continuous_of_mem {D} (m : D ∈ FormsAsCovers.Cover.triples S) : Continuous D.1 :=
  Submodule.span_induction (p := fun D _ => Continuous (Prod.fst D)) (fun _ h => (FormsAsCovers.Cover.Effective.band h).continuous) continuous_const (fun _ _ _ _ => .add)
    (fun c _ _ h => h.const_smul c) m

variable (Y) in
theorem exists_seq_nice_approx_mass : ∃ χ : ℕ → Y → ℝ, (∀ i, Nice (χ i)) ∧ ∀ {φ}, Nice φ → ∀ δ > 0, ∃ i, χ i ≤ φ ∧ mass φ < mass (χ i) + δ := by
  obtain ⟨χ, prof, dense⟩ := FormsAsCovers.Cover.GraphMeasures.exists_dense Y
  have nice (i) : Nice (χ i) := ⟨⟨(prof i).1, (prof i).integrable, (prof i).3⟩, (prof i).2⟩
  refine ⟨χ, nice, fun {φ} h δ pos => ?_⟩
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt pos (volume.real (tsupport φ))
  refine (dense ⟨h.1.1, h.2, h.1.3⟩ η p).imp fun i l => ⟨(l · |>.1), sub_lt_iff_lt_add'.1 (lt_of_le_of_lt ?_ lt)⟩
  refine (integral_sub h.1.2 (nice i).1.2).ge.trans ((integral_mono (h.1.2.sub (nice i).1.2)
    ((integrableOn_const (C := η) (IsCompact.measure_lt_top h.1.3).ne).integrable_indicator (isClosed_tsupport φ).measurableSet) fun y => ?_).trans_eq
      (integral_indicator_const η (isClosed_tsupport φ).measurableSet))
  exact Set.le_indicator_apply (fun _ => sub_le_iff_le_add'.2 (l y).2) fun m => sub_nonpos.2 ((image_eq_zero_of_notMem_tsupport m).trans_le ((prof i).1 y))

theorem FactorDiagonalFamily.all_vanish (kit : FactorDiagonalFamily S.curve) (rich : (consts S.curve).Rich) {D u} (h : FormsAsCovers.Cover.AreEquations S D u) : ∀ᶠ p in S.ext.copies,
    ∀ ⦃v φ χ⦄ (s : Sight kit p), ((D v).1, 0, 0) ∈ FormsAsCovers.Cover.triples S → Nice φ → 0 < mass φ → φ ≤ Y.adj (D v).1 ⊔ 0 → Nice χ → χ ≤ s.b.ψ → χ ≤ s.g.scale • φ ∘ s.g.q →
      ∀ γ > 0, ∀ᶠ i in atTop, ∃ a, Grand.matrixClass a = u p v i ∧ exc ((s.φ (s.emb ((𝔽).swap a.1.graph))).map .snd) (s.ideal χ) ≤ γ := by
  obtain ⟨⟨f, h⟩, θ, nice, dense⟩ := And.intro h (exists_seq_nice_approx_mass Y)
  choose g first second copy using fun j => exists_turned (f j)
  choose ε e van using fun n : ℕ => kit.formula_vanishes rich n.one_div_pos_of_nat
  filter_upwards [eventually_countable_forall.2 fun x : ℕ × ℕ => eventually_imp_distrib_left.2 fun h : ∃ D, (f x.1).Has D (1 / (x.2 + 1)) =>
      (f x.1).tied.choose_spec.1.nearIso (Eventually.mono h.choose_spec fun _ => And.left),
    eventually_countable_forall.2 fun x : ℕ × ℕ × ℕ => eventually_imp_distrib_left.2 fun h : ∃ y : _ × ℝ, (g x.1).Has y.1 y.2 ∧ y.2 ≤ ε x.2.1 ∧ Continuous y.1.1 ∧
      Integrable y.1.1 ∧ 0 < mass (θ x.2.2) ∧ θ x.2.2 ≤ y.1.1 ⊔ 0 => have k := h.choose_spec; van _ k.1 k.2.1 k.2.2.1 k.2.2.2.1 (nice _) k.2.2.2.2.1 k.2.2.2.2.2]
    with p iso van v φ χ s mem x heavy le y top low γ pos
  choose j has comp using h v
  have scale := (s.g.scale_mem (s.g.bddAbove s.D)).1; have := s.b.pos
  obtain ⟨⟨n, l⟩, i, sub, near⟩ := And.intro (FactorDiagonalFamily.eventually_le (show 0 < γ / 4 by linarith)).exists (dense x (mass φ ⊓ (s.b.k * (γ / 4) / s.g.scale)) (by positivity))
  filter_upwards [FactorDiagonalFamily.eventually_le (e n), FactorDiagonalFamily.eventually_le (show 0 < γ / 10 by linarith)] with k small tiny
  obtain ⟨a, eq, close⟩ := (comp k p).near (iso (j k, k) ⟨_, has k⟩)
  have up {φ} (h : Nice φ) := (h.lift s.g.q).smul scale.le
  have size {φ} (h : Nice φ) : mass (s.g.scale • φ ∘ s.g.q) = s.g.scale * mass φ := (mass_smul ..).trans (congrArg _ (integral_lift s.g.q h.2))
  have q : IsProfile (χ ⊓ s.g.scale • θ i ∘ s.g.q) := y.1.inf (up (nice i)).1
  have rest : exc (s.ideal (χ ⊓ s.g.scale • θ i ∘ s.g.q)) (s.ideal χ) ≤ γ / 4 := by
    have : mass χ + mass (s.g.scale • θ i ∘ s.g.q) ≤ mass (χ ⊓ s.g.scale • θ i ∘ s.g.q) + mass (s.g.scale • φ ∘ s.g.q) :=
      (integral_add y.1.2 (up (nice i)).1.2).ge.trans ((integral_mono (y.1.2.add (up (nice i)).1.2) (q.2.add (up x).1.2) fun u =>
        (min_add_max ..).ge.trans (add_le_add_right (max_le (low u) (mul_le_mul_of_nonneg_left (sub _) scale.le)) _)).trans_eq (integral_add q.2 (up x).1.2))
    rw [size x, size (nice i)] at this
    rw [excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (s.b.ideal_anti s.D q y.1 inf_le_left)]
    refine le_of_mul_le_mul_left ?_ s.b.pos
    linarith [s.b.rk_ideal s.D y.1 top, s.b.rk_ideal s.D q (inf_le_left.trans top), (lt_div_iff₀ scale).1 ((sub_lt_iff_lt_add'.2 near).trans_le inf_le_right)]
  specialize van (j k, n, i) ⟨((D v).flip, _), has_turned (first _) (second _) (has k), small, continuous_adj (continuous_of_mem mem :), (FormsAsCovers.Cover.hasDegrees_of_mem mem).adj,
    by linarith [near.trans_le (add_le_add_right inf_le_left _)], sub.trans le⟩ s q (inf_le_left.trans top) inf_le_right
  refine ⟨a, eq, ?_⟩
  grw [excess_triangle₄ _ (s.ideal (χ ⊓ s.g.scale • θ i ∘ s.g.q)), rest, excess_triangle₄ _ ((s.φ (s.emb ((g (j k)).copy p))).map .snd), van, excess_map_le₃, s.φ.excess_spec_le, copy, Emb.excess_hom_eq,
    Emb.excess_hom_eq, excess_le_dist₂, dist_comm]
  linarith

end FormsAsCovers.Summit.Prime
