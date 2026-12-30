import Gln.GaussianModel.SteinbergForms.Descent.Classes.PairingRankLimit
import Gln.GaussianModel.SteinbergForms.Descent.Classes.GramMatrices
import Gln.GaussianModel.SteinbergForms.Descent.Classes.Points

noncomputable section
namespace SteinbergForms.Cyc
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Descent.Points
open Nullstellensatz (FlatExt SeparablyClosed TypeOverField ElementIndices)

set_option linter.unusedSectionVars false

variable {Ω K N R M : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground}
  [Tensor K] [Complete K] [IsRich K] [Tensor N] [Complete N] [IsRich N] [Tensor R] [Complete R] [IsRich R] [Tensor M] [Complete M] [IsRich M]
  {j : PartialFieldEmb F.const K} {e : G → ℝ} {r : ℕ} {v w : ℝ}

theorem exists_uniform_limit {X : Type} [TopologicalSpace X] [MeasurableSpace X] {Q : X → ℝ → Prop} {s : Set X} (c : IsCompact s) (m : ∀ t x, Q t x → t ∈ s)
    (h : ∀ ε > 0, ∃ Φ : X → ℝ, Continuous Φ ∧ Measurable Φ ∧ ∀ t x, Q t x → |x - Φ t| ≤ ε) :
    ∃ Φ : X → ℝ, Continuous Φ ∧ Measurable Φ ∧ (∃ C, ∀ t, |Φ t| ≤ C) ∧ ∀ t x, Q t x → x = Φ t := by
  choose Φ a b l using fun n : ℕ => h ((1 / 2) ^ n) (by positivity)
  obtain ⟨C, k⟩ := c.exists_bound_of_continuousOn (a 0).continuousOn
  let cut (c x : ℝ) := max (-|c|) (min |c| x)
  have le (c x) : |cut c x| ≤ |c| := by simp [cut, abs_le]
  have eq {c x} (h : |x| ≤ c) : cut c x = x := by simp [cut, abs_le.1 (h.trans (le_abs_self c))]
  have s := (summable_geometric_two.mul_left 2).abs
  have bound (n : ℕ) (t) := le (2 * (1 / 2) ^ n) (Φ (n + 1) t - Φ n t)
  refine ⟨fun t => cut C (Φ 0 t) + ∑' n : ℕ, cut (2 * (1 / 2) ^ n) (Φ (n + 1) t - Φ n t), .add (by fun_prop) (continuous_tsum (by fun_prop) s bound),
    by fun_prop, ⟨_, fun t => (abs_add_le ..).trans (add_le_add (le ..) (tsum_of_norm_bounded (E := ℝ) s.hasSum (bound · t)))⟩, fun t x q => ?_⟩
  have d (n) : |Φ (n + 1) t - Φ n t| ≤ 2 * (1 / 2) ^ n := by
    grw [abs_sub_le _ x, abs_sub_comm, l _ t x q, l _ t x q, pow_succ]; linarith [pow_pos (one_half_pos (α := ℝ)) n]
  have sum := (s.of_norm_bounded (E := ℝ) (bound · t)).hasSum.tendsto_sum_nat
  simp only [eq (d _), Finset.sum_range_sub (Φ · t), eq (k t (m t x q))] at sum ⊢
  have : Tendsto (Φ · t) atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm ..).trans_le (l n t x q)) summable_geometric_two.tendsto_atTop_zero)
  linarith [tendsto_nhds_unique sum (this.sub_const _)]

theorem move_map (z : Cyc K F) (σ : SitedFieldEmbedding K N) (s) : (z.map σ).move s = (z.move s).map σ := by simp [Cyc.move, Cyc.map]

theorem IsBundle.exists_product {j' : PartialFieldEmb F.const R} {y : Cyc K F} {z : Cyc R F} (b : y.IsBundle j v) (c : z.IsBundle j' w) (n : Integrable e) :
    ∃ Φ : TypeOverField R (ElementIndices K) → ℝ, Continuous Φ ∧ Measurable Φ ∧ (∃ C, ∀ t, |Φ t| ≤ C) ∧ ∀ {M : Lin} [Tensor M] [Complete M] [IsRich M] {k : PartialFieldEmb F.const M} {σ ρ},
      Agrees j σ k → Agrees j' ρ k → Φ (jointType ρ σ) = pair k e (y.map σ) (z.map ρ) := by
  replace b := b.mono (le_max_left v w); replace c := c.mono (le_max_right v w)
  obtain ⟨U, u, p⟩ := b.exists_valid; obtain ⟨s, V, k, d, q⟩ := c.exists_apart u
  obtain ⟨t⟩ := exists_test F (width G (max v w)) (u.union k)
  have r (i) := (c.move s).root (t.wide i) Set.subset_union_right
  choose a h using fun i => (p.term (j := j)).exists_offset (q.term (j := j')) d (b.root (t.wide i) Set.subset_union_left) (r i)
  obtain ⟨Φ, c, m, l, h⟩ := exists_uniform_limit (Q := fun t x => ∃ (M : Lin) (_ : Tensor M) (_ : Complete M) (_ : IsRich M) (k : PartialFieldEmb F.const M) (σ ρ : _),
      Agrees j σ k ∧ Agrees j' ρ k ∧ jointType ρ σ = t ∧ pair k e (y.map σ) (z.map ρ) = x) Nullstellensatz.TermValueList.isCompact_box
    (by rintro _ _ ⟨_, _, _, _, _, _, _, -, -, rfl, -⟩; exact Nullstellensatz.Family.type_mem_box _) fun ε pos => by
      obtain ⟨f, w, l⟩ := t.exists_sum n y q r pos
      refine ⟨fun x => ∑ g ∈ f, w g * ∑ i, t.c i * ((a i g + meet ((y.term j).null j (t.M i)) (((z.move s).term j').null j' ((t.M i).translate g⁻¹)) x) /
        (y.frame.unit * z.frame.unit * (t.M i).unit)), by fun_prop, by fun_prop, ?_⟩
      rintro _ _ ⟨M, _, _, _, k, σ, ρ, x, x', rfl, rfl⟩
      rw [← pair_move s, move_map, (b.map x).pair_eq_test ((c.move s).map x') (p.map σ) (q.map ρ) d t]
      refine le_of_eq_of_le ?_ (l k (σ y.rel) (ρ.on q.on)).2
      congr 2; refine Finset.sum_congr rfl fun g _ => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      have := h i g (x.local .univ) x' (Set.subset_univ _)
      erw [(p.mono U.subset_univ).term_map, (q.mono V.subset_univ).term_map (x'.local _)] at this
      rw [meet_jointType]; exact congr(_ * ($this / _)).symm
  exact ⟨Φ, c, m, l, fun a b => (h _ _ ⟨_, _, _, _, _, _, _, a, b, rfl, rfl⟩).symm⟩

namespace FlatRankLe
variable (h : FlatRankLe j e r) (s : ∀ g, e g⁻¹ = e g)
include h s

theorem exists_basis : ∃ n, FlatRankLe j e n ∧ ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (i : SitedFieldEmbedding K N) (y : Fin n → Cyc N F),
    FlatExt i ∧ Bundles (i.compPartialFieldEmb j) y ∧ (gram (i.compPartialFieldEmb j) e y y).det ≠ 0 := by
  induction r with
  | zero => exact ⟨0, h, K, _, ‹_›, ‹_›, .id K, nofun, .refl K, nofun, by simp⟩
  | succ r ih =>
  by_contra no
  refine no (ih fun N _ _ _ i f => rankLe_iff.2 fun y z b c => ?_)
  by_contra n; exact no ⟨_, h, N, _, _, _, i, y, f, b, (h f).det_self s b c n⟩

theorem pair_conj (n : Integrable e) (cl : SeparablyClosed K) {u : SitedFieldEmbedding K R} {m : SitedFieldEmbedding K M} (flat : FlatExt m) {ρ ρ' : SitedFieldEmbedding R M} (c : ρ.comp u = m)
    (c' : ρ'.comp u = m) {x : Cyc M F} {z : Cyc R F} (bx : x.IsBundle (m.compPartialFieldEmb j) v) (bz : z.IsBundle (u.compPartialFieldEmb j) w) :
    pair (m.compPartialFieldEmb j) e x (z.map ρ) = pair (m.compPartialFieldEmb j) e x (z.map ρ') := by
  obtain ⟨r, h, N, _, _, _, i, y, f, b, det⟩ := h.exists_basis s
  obtain ⟨U, cu, inf⟩ := Nullstellensatz.exists_infinite_sites
  obtain ⟨I, 𝒰, _, -, A, -⟩ := exists_mod f cu inf
  have diag := SteinbergRankThree.Descent.flatExt_udiag K 𝒰
  have square {R : Lin} [Tensor R] (u : SitedFieldEmbedding K R) : (udiag 𝒰 R).comp u = (u.upow 𝒰).comp (udiag 𝒰 K) := by simp
  have bz' := bz.map (agrees_of_eq j (square u))
  choose Ψ cΨ mΨ bΨ eΨ using fun a => (b a).choose_spec.exists_product bz' n
  choose H _ _ bH eH using fun a c => (b a).choose_spec.exists_product (b c).choose_spec n
  have kunneth {E : Lin} [Tensor E] [Complete E] [IsRich E] {k : SitedFieldEmbedding K E} (f : FlatExt k) {σ : SitedFieldEmbedding N E} (c : σ.comp i = k) {x z v w}
      (p : IsBundle (k.compPartialFieldEmb j) x v) (q : IsBundle (k.compPartialFieldEmb j) z w) : pair (k.compPartialFieldEmb j) e x z =
        ∑ b, (∑ c, pair (k.compPartialFieldEmb j) e x ((y c).map σ) * (gram (i.compPartialFieldEmb j) e y y)⁻¹ c b) * pair (k.compPartialFieldEmb j) e ((y b).map σ) z := by
    have a := agrees_of_eq j c
    rw [← b.gram_map b a] at det ⊢
    exact congrFun₂ ((h f).kunneth (b.map a) (b.map a) det (fun _ : Unit => ⟨_, p⟩) fun _ : Unit => ⟨_, q⟩) () ()
  obtain ⟨_, t⟩ := A.support_nonempty (m.upow 𝒰)
  obtain ⟨p, rfl, fp, -⟩ := A.exists_flat t
  have up {ρ : SitedFieldEmbedding R M} (c : ρ.comp u = m) : (ρ.upow 𝒰).comp (u.upow 𝒰) = m.upow 𝒰 := by rw [← SitedFieldEmbedding.uprod_comp, c]
  have value {ρ : SitedFieldEmbedding R M} (c : ρ.comp u = m) : pair (m.compPartialFieldEmb j) e x (z.map ρ) =
      ∑ b, (∑ c, pair ((p.left.comp i).compPartialFieldEmb j) e (x.map (p.right.comp (udiag 𝒰 M))) ((y c).map p.left) * (gram (i.compPartialFieldEmb j) e y y)⁻¹ c b) *
        Ψ b (RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality.below (ρ.upow 𝒰) p.type) := by
    have a := agrees_of_eq j (σ := p.right.comp (udiag 𝒰 M)) ((congrArg p.right.comp (square m)).trans p.comm.symm)
    have q := bz.map (agrees_of_eq j c)
    rw [← (bx.mono (le_max_left v w)).pair_map (q.mono (le_max_right ..)) a,
      kunneth (p.comm ▸ (diag.trans (flatExt_ultrapower flat 𝒰)).trans fp) rfl (bx.map a) (q.map a)]
    congr! 2 with b
    rw [below_jointType, eΨ b (agrees_of_eq j rfl) (agrees_of_eq j (congr(p.right.comp (($(up c)).comp _)).trans p.comm.symm))]; simp [Cyc.map]
  rw [value c, value c']; congr! 2 with a
  refine A.conj_eq (Ψ := Ψ) (H := fun b w => ∑ c, H a c w * (gram (i.compPartialFieldEmb j) e y y)⁻¹ c b) (fun q f σ k => ?_) (SteinbergRankThree.Descent.separablyClosed_ultrapower 𝒰 cl)
    (flatExt_ultrapower (.of_comp ρ (c ▸ flat)) 𝒰) (cΨ a) (mΨ a) (bΨ a) bΨ (fun b => ?_) (up c) (up c') t
  · have l := agrees_of_eq j q.comm; have k' := agrees_of_eq j k
    simp only [Amalgam.type, eΨ _ l (agrees_of_eq j rfl), eΨ _ k' (agrees_of_eq j rfl), eH _ _ l k']
    exact kunneth ((diag.trans (flatExt_ultrapower (.of_comp ρ (c ▸ flat)) 𝒰)).trans f) k ((b a).choose_spec.map l) (bz'.map (agrees_of_eq j rfl))
  choose C l using bH a
  exact ⟨∑ c, C c * |(gram (i.compPartialFieldEmb j) e y y)⁻¹ c b|, fun t => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun c _ => by grw [abs_mul, l])⟩

end FlatRankLe
end SteinbergForms.Cyc
