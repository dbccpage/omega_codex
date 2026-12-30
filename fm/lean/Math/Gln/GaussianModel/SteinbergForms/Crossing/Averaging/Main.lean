import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.ZeroBundle

noncomputable section
namespace SteinbergForms.Crossing.Spread
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Matrix Descent Cyc MeasureTheory

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor Fn] [Complete Fn] [IsRich Fn]
  {𝔰 : Scope C E} {𝓜₀ : Model 𝔰} [𝓜₀.S.Smooth] {e : 𝔾c → ℝ} {B : Basis 𝓜₀ e} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E' : Lin} [Tensor E'] [Complete E']
  {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜 : 𝓕.Framed}
  (W : Spread B 𝓜) {N : ℕ} {S : Set Site} {size : ℝ} {U : Subgroup (inert 𝔰)} {lift : U → Φ} {y : Cyc (FieldUltrapower B.𝒰 B.K) 𝓜₀.v.toGround} {t : ℕ → E'.Sub Unit}

variable [IsRich E']

theorem exists_conjugate (closed : IsClosed (U : Set (inert 𝔰))) (still : Still B U) (lifts : ∀ x, W.Lifts (lift x) (ofInert x)) (b : W.Bundle y size t S)
    (x : ℕ → U) : ∃ z, W.Bundle z (Cyc.size 𝔾c Unit size) (fun i => 𝓕.base (lift (x i)) (t i)) S ∧ z.cell = y.cell ∧ (∀ ξ, value B z ξ = value B y ξ) ∧
      Tendsto (fun i => dist (𝓕.act (lift (x i)) (W.fn y (t i))) (W.fn z (𝓕.base (lift (x i)) (t i)))) B.𝒰 (𝓝 0) := by
  obtain ⟨z, m, lim : Tendsto (fun i => (x i).1) B.𝒰 _⟩ := closed.isCompact.ultrafilter_le_nhds' (B.𝒰.map fun i => (x i).1) (Ultrafilter.mem_map.2 (univ_mem' fun i => (x i).2))
  replace lim := ((show Continuous (ofInert (𝔰 := 𝔰)) from .subtype_mk (by fun_prop) _).tendsto z).comp lim
  obtain ⟨σ, ext, c⟩ := b.sym (fun i => lifts (x i)) lim rfl (by rw [scaling_inert, Scaling.one_app]; exact b.whole.fits.small)
  have k (X : 𝔰.Far.Sub Unit) := tendsto_iff_dist_tendsto_zero.1 (((𝔰.act.continuous X).tendsto _).comp lim)
  rw [show grown size (ofInert z) = Cyc.size 𝔾c Unit size by rw [grown, scaling_inert]; simp] at c
  refine ⟨_, c, by rw [sym_cell, scaling_inert, Scaling.one_app],
    fun ξ => (value_sym ((still z m _ ext y _ b.whole).trans (vecMul_one _).symm) ξ).trans (by rw [scaling_inert]; simp [DimGroup.vol]),
    squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (add_zero (0 : ℝ) ▸ (k y.frame.space).add (k (y.frame.K 𝓜₀.v.pt y.cell)))⟩
  simp only [(lifts _).fn y (.id _)]
  simp only [fn, sym_frame, sym_cell, ← 𝓜₀.act_K _ (𝓜₀.v.subset y.mem), ← (𝓜₀.sym _).map_space y.mem, 𝓜₀.sym_emb _ (𝓜₀.v.const_space y.mem)]
  grw [dist_sup_sup, dist_inf_inf]; simp

variable {W} in
theorem Lifts.exists_conjugates {φ s} (l : W.Lifts φ s) (lifts : ∀ x, W.Lifts (lift x) (ofInert x))
    (fst : s.1.1.1 = 1) (count : S.Countable) {v} (on : W.Bundle y v t S) {z : (ℕ → U) → _} (b : ∀ x, W.Bundle (z x) size (fun i => 𝓕.base (lift (x i)) (t i)) S)
    (small : ∀ x, ((𝔰.functions.scaling s).app (z x).cell).supp ⊆ 𝓜₀.S.nhd)
    (near : ∀ x : ℕ → U, Tendsto (fun i => dist (𝓕.act (lift (x i)) (W.fn y (t i))) (W.fn (z x) (𝓕.base (lift (x i)) (t i)))) B.𝒰 (𝓝 0)) :
    ∃ Y, Conjugates 𝓜 B.𝒰 (Cyc.size 𝔾c Unit (grown size s)) S (fun i x => 𝓕.act φ (𝓕.act (lift x) (W.fn y (t i)))) Y ∧
      (∀ x i, (Y x).fn i = 𝓕.act φ (W.fn (z x) (𝓕.base (lift (x i)) (t i)))) ∧ ∀ {T : Track 𝓜 n S} {d ξ}, W.Linear T (grown size s) d ξ →
      ∀ x, ∃ σ v, B.Extends s σ ∧ ((z x).sym (𝓜₀.sym s) σ).IsBundle B.base v ∧ ∫ g, e g * T.number d (Y x) g = value B ((z x).sym (𝓜₀.sym s) σ) ξ := by
  choose σ ext b using fun x => (b x).sym (fun _ => l) tendsto_const_nhds fst (small x)
  have eq (x i) := (W.fn_terms (b x) i).trans (l.fn ..).symm
  have lies (x) := (b x).lies
  refine ⟨_, ⟨count, fun i x => SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ ((On S).sup ((On S).inf (SitedFieldEmbedding.on _ (On.mono y.frame.on_space on.sites)) (SitedFieldEmbedding.on _ (on.on i)))
    (SitedFieldEmbedding.on _ (On.mono (y.frame.on_K ..) on.sites)))), lies, fun x => by simpa only [eq, Emb.dist_eq] using near x, (𝓕.scaling φ).aut.surjective.forall.2 fun g δ p => ?_⟩,
    eq, fun k x => ⟨_, _, ext x, (b x).whole, k _ _ _⟩⟩
  refine (𝓕.scaling φ).aut.toHomeomorph.map_nhds_eq g ▸ eventually_map.2 ?_
  filter_upwards [((𝓕.translate.continuous (W.ext.emb (y.frame.K 𝓜₀.v.pt y.cell))).tendsto g).eventually_mem (Metric.closedBall_mem_nhds _ p)] with u m i x
  have k (g X) : 𝓕.translate g (𝓕.act (lift x) X) = 𝓕.act (lift x) (𝓕.translate g (X : Fn.Sub Unit)) := by
    rw [𝓕.act_translate, W.ext.scaling_eq, (lifts x).1, scaling_inert]; rfl
  obtain ⟨X, -, c : 𝔰.functions.const X = _⟩ := 𝓜₀.const_eq.le (𝓜₀.v.const_space y.mem)
  change dist (𝓕.translate ((𝓕.scaling φ).aut u) _) _ ≤ δ
  simp only [← 𝓕.act_translate, k, Emb.dist_eq]
  simp only [Spread.fn, Hom.map_sup, Hom.map_inf, ← c, W.ext.emb_const, 𝓕.translate_const]
  exact (dist_sup_sup ..).trans (by simpa using m)

variable [𝓜.S.Smooth] {ρ : levelPairs C N →* Matrix (Fin B.r) (Fin B.r) ℝ}

theorem proportional (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g) (rep : B.Represents (toSym 𝔰 N) ρ) (closed : IsClosed (U : Set (inert 𝔰))) (still : Still B U)
    (lifts : ∀ x, W.Lifts (lift x) (ofInert x)) (keeps : ∀ u g, e ((𝔰.functions.scaling (toSym 𝔰 N u)).aut g) = e g) (count : S.Countable) (b : W.Bundle y size t S)
    (small : ∀ u, ((𝔰.functions.scaling (toSym 𝔰 N u)).app y.cell).supp ⊆ 𝓜₀.S.nhd)
    {T : Bool → Track 𝓜 n S} {u : Bool → levelPairs C N} {φ : Bool → Φ} {d : Bool → Width} {ξ : Bool → (Fin B.r → ℝ) × ℝ} {v : Bool → ℝ} {c : ℝ} {𝒱 : Ultrafilter ℕ}
    (l : ∀ k, W.Lifts (φ k) (toSym 𝔰 N (u k))) (eq : v = fun k => grown (Cyc.size 𝔾c Unit size) (toSym 𝔰 N (u k)))
    (wide : ∀ k, (T k).Wide (Cyc.size 𝔾c Unit (v k)) (d k)) (linear : ∀ k, W.Linear (T k) (v k) (d k) (ξ k))
    (same : ∀ z t, W.Bundle z (Cyc.size 𝔾c Unit size) t S → z.cell = y.cell →
      ∀ g, letI f (k) (j : ℕ × ℕ) := (T k).far (Cyc.size 𝔾c Unit (v k)) (d k) j.2 (𝓕.act (φ k) (𝓕.translate g (W.fn z (t j.1))))
      Tendsto (fun j => f true j - c * f false j) (Filter.curry B.𝒰 (𝒱 : Filter ℕ)) (𝓝 0))
    (mix : ∀ s : Finset (Fn.Sub Unit), (∀ A ∈ s, On S A) → ∀ ε > 0, ∃ (α : Type) (_ : Fintype α) (r : α → ℝ) (x : α → U), (0 ≤ r ∧ ∑ k, r k = 1) ∧
      ∀ k, ∀ A ∈ s, (T k).Mixes r (fun j => 𝓕.act (φ k) (𝓕.act (lift (x j)) A)) ε) :
    letI f (k) := value B y ((𝔾c.vol (𝔰.functions.scaling (toSym 𝔰 N (u k))).scale)⁻¹ • ρ (u k) *ᵥ (ξ k).1, (ξ k).2); f true = c * f false := by
  classical
  have := Unbounded.of_le_atTop B.le_atTop
  choose z bz cell cz near using W.exists_conjugate closed still lifts b
  choose Y conj fn val using fun k => (l k).exists_conjugates lifts rfl count b bz (fun x => cell x ▸ small _) near
  subst eq
  replace val (k x) := val k (linear k) x
  choose σ _ ext bundle val using val
  replace val (k x) := ((val k x).trans (value_sym (coords_sym symm rep rfl (bz x).whole (ext k x) (bundle k x) (keeps _)) _)).trans (cz ..)
  have aut (g) : (𝔰.functions.scaling (toSym 𝔰 N ((u false)⁻¹ * u true))).aut ((𝓕.scaling (φ false)).aut g) = (𝓕.scaling (φ true)).aut g := by
    rw [W.ext.scaling_eq, W.ext.scaling_eq, (l _).1, (l _).1, ← 𝔰.functions.aut_mul, ← map_mul, mul_inv_cancel_left]
  refine (wide true).proportional (𝒱 := 𝒱) (conj true) (wide false) (conj false) B.le_atTop int (val true) (val false) _ (keeps ((u false)⁻¹ * u true))
    (fun x => (𝓕.scaling (φ false)).aut.surjective.forall.2 fun g => ?_) fun s i ε p => ?_
  · simpa only [aut, fn, 𝓕.act_translate] using same _ _ (bz x) (cell x) g
  obtain ⟨α, _, r, x, one, k⟩ := mix (s.image fun g => 𝓕.translate ((𝓕.scaling (φ false)).aut.symm g) (W.fn y (t i))) (Finset.forall_mem_image.2 fun _ _ =>
    SitedFieldEmbedding.on _ (by simpa using (conj true).on i 1)) ε p
  refine ⟨α, _, r, x, one, (𝓕.scaling (φ false)).aut.surjective.forall.2 fun g m => ?_⟩
  have fix (x g) : (𝓕.scaling (lift x)).aut g = g := by rw [W.ext.scaling_eq, (lifts x).1, scaling_inert]; rfl
  replace k (j) := k j _ (Finset.mem_image_of_mem _ m)
  simp only [𝓕.act_translate, fix, ContinuousMulEquiv.symm_apply_apply] at k
  exact aut g ▸ ⟨k true, k false⟩

omit [IsRich Fn] [IsRich E'] [𝓜.S.Smooth] in
theorem eq_smul_of_value (basis : ∀ a, ∃ t, W.Bundle (B.y a) size t S) {ξ ξ' c}
    (h : ∀ a y t, W.Bundle y size t S → y.cell = (B.y a).cell → value B y ξ = c * value B y ξ') : ξ.1 = c • ξ'.1 := by
  ext a
  obtain ⟨t, b⟩ := basis a
  have x := h a _ _ b rfl
  have z := h a { B.y a with rel := ⊤ } (fun _ => ⊤) ⟨b.whole.zero, by simpa using! b.part.zero, by simp, b.sites, fun _ => (On S).top⟩ rfl
  have e : coords B (B.y a) = Pi.single a 1 := funext fun k => congr($(mul_nonsing_inv B.matrix B.det_ne.isUnit) a k).trans one_eq_pi_single
  simp only [value, coords_zero b.whole, e, single_dotProduct, zero_dotProduct] at x z
  exact mul_left_cancel₀ (B.y a).frame.unit_pos.ne' (by rw [Pi.smul_apply, smul_eq_mul]; linarith)

end SteinbergForms.Crossing.Spread
