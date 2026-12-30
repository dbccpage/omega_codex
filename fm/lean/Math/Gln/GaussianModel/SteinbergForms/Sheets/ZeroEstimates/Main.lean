import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.HarnackHolomorphic
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.ThickSets
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.Expressions
import Gln.GaussianModel.Foundations.Galois.SplittingField

noncomputable section
namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Sheets.Zeros
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {𝒦 : Ultrafilter ℕ} {P P' : Power K 𝒦}
  {α β ι κ : Type} [Fintype α] [Fintype β] [Finite ι] [Finite κ] {θ ρ ε s : ℝ} {k : ℕ}

theorem mem_half {z : Cl} : z ∈ discOf Zeros.half k ↔ ‖z - 1‖ ^ (2 * ℓ ^ k) ≤ (ℓ : ℝ)⁻¹ := by rw [pow_mul']; exact le_half (by positivity)

theorem Fibre.eventually_half (F : Fibre P) : ∀ᶠ k in 𝒦, ∀ i (u : ℚ_[ℓ]), ‖u‖ = 1 → level k (u • F.pt i) ∈ discOf Zeros.half k :=
  P.free ((eventually_level_mem pos_half).mono fun _ h i _ e => (h _).2 ((norm_unit_smul e _).trans_le ((le_half (norm_nonneg _)).2 (F.small i))))

theorem Fibre.everywhere (F : Fibre P) {T : ℕ → ℝ → Cl → ℝ} (h : ∀ Θ, ∀ᶠ k in 𝒦, HarnackProperty (4⁻¹ / ℓ ^ k) (discOf Zeros.half k) Θ (T k))
    (b : ∀ Θ > 0, ∀ s > ρ, ∀ᶠ i in uiter 𝒦 P.inner, T i.1 Θ (level i.1 (F.pt i)) ≤ s) (p : 0 < θ) (l : ρ < s) :
    ∀ᶠ k in 𝒦, ∀ z ∈ discOf Zeros.half k, T k θ z ≤ s := by
  obtain ⟨r, l, m⟩ := exists_between l
  obtain ⟨⟨ε, pε, lε, le⟩, d, pd, sp⟩ := And.intro (exists_slack m) F.spread
  obtain ⟨E, H, lE⟩ := ((exists_thick_spread pd).and (eventually_ge_atTop 4⁻¹)).exists
  filter_upwards [P.free H, h (128 * θ * E / ε ^ 2), eventually_uiter.1 (b (128 * θ * E / ε ^ 2) (by positivity) r l), F.eventually_half] with k H h b m z o
  exact (h p pε lε (by gcongr) (le_of_eq (by field_simp; ring)) (H (P.inner k) (fun j => F.pt (k, j)) _ (fun _ => sp k _)
    (b.mono fun j b => ⟨by simpa using m _ 1 norm_one, b⟩)) z o).trans le

variable [AdicField σ K]

theorem perm_mem_holo (g : Equiv.Perm Site) {a} (h : a ∈ holo K k) : g • a ∈ holo K k := by
  refine Subring.closure_le (t := (holo K k).comap ((MulSemiringAction.toRingHom _ (Bop K) g).compLeft Cl)).2 ?_ h
  rintro _ (⟨c, l, rfl⟩ | ⟨α, _, R, m, s, rfl⟩)
  · exact const_mem_holo (c := g • c) (by simpa)
  · simpa [RingHom.compLeft, Function.comp_def] using s.mem_holo (K := K) (R.move g)

def Form.move (g : Equiv.Perm Site) (a : Form K) : Form K := fun k => ⟨_, perm_mem_holo g (a k).2⟩

variable (K 𝒦) in
abbrev values (F : Σ P : Power K 𝒦, Fibre P) : Form K →+* Bop F.1.V.K := F.2.value

namespace Fibre
variable (F : Fibre P) (F' : Fibre P') (A : Matrix α β (Form K))

theorem norm_value_le (a) : ‖F.value a‖ ≤ 1 := norm_limOp_le ..

theorem value_move (g a) : F.value (Form.move g a) = g • F.value a :=
  Bop.ext ((to_limOp ..).unique ((to_limOp _ (F.sample a)).perm g) (.of_forall fun _ => rfl))

theorem tendsto_len (p : 0 < θ) : Tendsto (fun i => matLen (A.map fun a => (a i.1).1 (level i.1 (F.pt i))) θ / θ) (uiter 𝒦 P.inner)
    (𝓝 (matLen (A.map F.value) θ / θ)) := tendsto_matLen_limOp P.V (A.map F.sample) p

omit F in
theorem harnackProperty_forms (k Θ) : HarnackProperty (4⁻¹ / ℓ ^ k) (discOf Zeros.half k) Θ fun θ z => matLen (A.map fun a => (a k).1 z) θ / θ := harnackProperty_holo (A.map (· k)) Θ

theorem rank_le_iff : rk (toMap (A.map F.value)).range ≤ ρ ↔
    ∀ θ > 0, ∀ s > ρ, ∀ᶠ k in 𝒦, ∀ z ∈ discOf Zeros.half k, matLen (A.map fun a => (a k).1 z) θ / θ ≤ s := by
  refine ⟨fun h θ p s => F.everywhere (fun _ => .of_forall (harnackProperty_forms A · _)) (fun Θ q s l => (F.tendsto_len A q).eventually_le_const
    ((matLen_div_le (fun _ _ => F.norm_value_le _) q).trans_lt (h.trans_lt l))) p, fun h => le_of_tendsto (tendsto_matLen _)
    ((eventually_gt_atTop 0).mono fun θ p => le_of_forall_gt_imp_ge_of_dense fun s l => le_of_tendsto (F.tendsto_len A p) (eventually_uiter.2 ?_))⟩
  filter_upwards [h θ p s l, F.eventually_half] with k h m using .of_forall fun j => h _ (by simpa using m _ 1 norm_one)

theorem rank_eq : rk (toMap (A.map F.value)).range = rk (toMap (A.map F'.value)).range := eq_of_forall_ge_iff fun _ => by rw [rank_le_iff, rank_le_iff]

theorem le_rank (p : 0 < θ) (h : ∀ᶠ k in 𝒦, ∃ z : Cl, ‖z - 1‖ ^ (2 * ℓ ^ k) ≤ (ℓ : ℝ)⁻¹ ∧ ρ * θ ≤ matLen (A.map fun a => (a k).1 z) θ) :
    ρ ≤ rk (toMap (A.map F.value)).range := le_of_forall_gt_imp_ge_of_dense fun s l =>
  let ⟨_, ⟨z, m, a⟩, b⟩ := (h.and ((F.rank_le_iff A).1 le_rfl θ p s l)).exists
  ((le_div_iff₀ p).2 a).trans (b z (mem_half.2 m))

theorem rank_le {c : ℝ} (p : 0 < c) (h : ∃ᶠ j : ℕ in atTop, ∀ᶠ k in 𝒦, ∀ᶠ θ : ℝ in atTop, ∀ ζ z : Cl, IsPrimitiveRoot ζ (ℓ ^ (k - j)) →
    ‖z - ζ‖ ≤ (ℓ : ℝ) ^ (-(θ / (c * ℓ ^ j))) → matLen (A.map fun a => (a k).1 z) θ ≤ ρ * θ) : rk (toMap (A.map F.value)).range ≤ ρ := by
  refine (F.rank_le_iff A).2 fun θ q s l => ?_
  obtain ⟨ε, pε, lε, le⟩ := exists_slack l
  obtain ⟨J, a, b⟩ := exists_graphs 0 (δ := 4⁻¹) (by simp) p q pε lε pos_half h
  filter_upwards [J.eventually_all.2 a, P.free b] with k a b z m
  obtain ⟨Θ, a, b, q⟩ := ((J.eventually_all.2 a).and (b.and (eventually_gt_atTop 0))).exists
  exact (b _ ρ (harnackProperty_forms A k Θ) (fun j m _ _ _ r z _ d => (div_le_iff₀ q).2 (a j m _ z r d)) z m).trans le

theorem exists_const_matrix (X : K.Sub α) : ∃ A : Matrix α α (Form K), ∀ (P : Power K 𝒦) (F : Fibre P), (toMap (A.map F.value)).ker = P.diag X := by
  obtain ⟨e, m, f, a⟩ := exists_proj_act (ball 0) X
  obtain ⟨M, h, n⟩ := exists_toMap (f := 1 - e) ((act_sub_le ..).trans (by simp [a]))
  obtain rfl : (toMap M).ker = X := by ext x; simpa [h, sub_eq_zero] using ⟨fun h => h ▸ m x, fun h => (f x h).symm⟩
  let A : Matrix α α (Form K) := .of fun u v => .const _ (n u v)
  refine ⟨A, fun P F => ?_⟩
  obtain ⟨_, e : P.diag (toMap M).graph = (toMap (A.map F.value)).graph⟩ := lim_toMap P.V (A.map F.sample)
  rw [ker_eq_comap, ker_eq_comap, ← e]; simp only [Hom.map_comap]

theorem isExpr_diag (X : K.Sub ι) : IsExpr (values K 𝒦) fun F => F.1.diag X :=
  have := Fintype.ofFinite ι
  let ⟨A, h⟩ := exists_const_matrix (𝒦 := 𝒦) X; (IsMatrix.ker ⟨A, fun _ => rfl⟩).congr fun F => h _ F.2

theorem _root_.SteinbergForms.Sheets.IsExpr.rk_eq {E : ∀ F : Σ P : Power K 𝒦, Fibre P, F.1.V.K.Sub ι} (h : IsExpr (values K 𝒦) E) (F F') : rk (E F) = rk (E F') := by
  obtain ⟨_, _, _, _, _, _, A, B, e⟩ := h.exists_test (1 : Mat ι ι)
  simpa using (e F).1.trans (congr($(F.2.rank_eq F'.2 A) - $(F.2.rank_eq F'.2 B)).trans (e F').1.symm)

theorem _root_.SteinbergForms.Sheets.IsExpr.perm {E : ∀ F : Σ P : Power K 𝒦, Fibre P, F.1.V.K.Sub ι} (g) :
    IsExpr (values K 𝒦) E → IsExpr (values K 𝒦) fun F => perm g (E F)
  | ⟨α, β, a, b, f, p, ⟨A, h⟩, e⟩ => ⟨α, β, a, b, fun F => (GaussianFoundations.perm g).onMap (f F), p,
    ⟨A.map (.move g), fun F => by simp only [← h, perm_toMap, Matrix.map_map, Function.comp_def, values, value_move]⟩, by simp [e]⟩

theorem exists_transport : ∃ τ, F.IsTransport F' τ := by
  let m : Matching P.V.K P'.V.K := by
    refine ⟨fun X Y => ∃ E, IsExpr (values K 𝒦) E ∧ E ⟨P, F⟩ = X ∧ E ⟨P', F'⟩ = Y, ⟨_, .top, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ _ _ _ _ _ ⟨E, h, rfl, rfl⟩ ⟨E', k, rfl, rfl⟩; exact ⟨_, h.inf k, rfl, rfl⟩
    · rintro _ _ _ _ f _ _ ⟨E, h, rfl, rfl⟩; exact ⟨_, h.map f, rfl, rfl⟩
    · rintro _ _ _ _ f _ _ ⟨E, h, rfl, rfl⟩; exact ⟨_, h.comap f, rfl, rfl⟩
    · rintro _ _ _ _ ⟨E, h, rfl, rfl⟩; exact h.rk_eq ⟨P', F'⟩ ⟨P, F⟩
  obtain ⟨N, τ, e⟩ := exists_partialFieldEmbedding m (by rintro _ _ g _ _ ⟨E, h, rfl, rfl⟩; exact ⟨_, h.perm g, rfl, rfl⟩)
  have d {ι : Type} [Finite ι] (X : K.Sub ι) := e ⟨_, isExpr_diag X, rfl, rfl⟩
  have v (a) := e ⟨_, .graph a, rfl, rfl⟩
  exact ⟨τ.restrict (sup_le (by intro ι _ X h; obtain ⟨X, rfl⟩ : ∃ Y, P.diag Y = X := (by simpa using h); exact (d X).1)
    (iSup_le fun a => SubField.single_le.2 (v a).1)), fun X => (d X).2, fun a => (v a).2⟩

variable {F F'} in
theorem IsTransport.expr {τ} (t : F.IsTransport F' τ) {E : ∀ F : Σ P : Power K 𝒦, Fibre P, F.1.V.K.Sub ι} (h : IsExpr (values K 𝒦) E) :
    F.field (E ⟨P, F⟩) ∧ τ (E ⟨P, F⟩) = E ⟨P', F'⟩ :=
  h.apply (i := ⟨P, F⟩) (k := ⟨P', F'⟩) τ fun a => ⟨SubField.sup_right (SubField.mem_iSup a (SubField.single_self _)), t.value a⟩

theorem exists_expr {X : P.V.K.Sub ι} (x : F.field X) (p : 0 < ε) : ∃ E, IsExpr (values K 𝒦) E ∧ dist X (E ⟨P, F⟩) < ε ∧
    ∀ {P' : Power K 𝒦} {F' : Fibre P'} {τ}, F.IsTransport F' τ → dist (τ X) (E ⟨P', F'⟩) < ε := by
  let C : Class P.V.K := ⟨fun X => ∃ E, IsExpr (values K 𝒦) E ∧ E ⟨P, F⟩ = X, ⟨_, .top, rfl⟩,
    by rintro _ _ _ _ ⟨E, h, rfl⟩ ⟨E', k, rfl⟩; exact ⟨_, h.inf k, rfl⟩, by rintro _ _ _ _ f _ ⟨E, h, rfl⟩; exact ⟨_, h.map f, rfl⟩,
    by rintro _ _ _ _ f _ ⟨E, h, rfl⟩; exact ⟨_, h.comap f, rfl⟩⟩
  have l : F.field ≤ .ofClass C (by rintro _ _ g _ ⟨E, h, rfl⟩; exact ⟨_, h.perm g, rfl⟩) :=
    sup_le (by intro ι _ X h; obtain ⟨X, rfl⟩ : ∃ Y, P.diag Y = X := (by simpa using h); exact subset_closure ⟨_, isExpr_diag X, rfl⟩)
      (iSup_le fun a => SubField.single_le.2 (subset_closure ⟨_, .graph a, rfl⟩))
  obtain ⟨_, ⟨E, h, rfl⟩, d⟩ := Metric.mem_closure_iff.1 (l x) ε p
  exact ⟨E, h, d, fun t => by simpa [← (t.expr h).2, x, (t.expr h).1]⟩

theorem exists_order_test {X : P.V.K.Sub ι} (x : F.field X) (f : Mat ι κ) (p : 0 < ε) : ∃ C > 0, ∀ᶠ M in atTop, ∀ (P' : Power K 𝒦) (G : Fibre P'),
    G.OnCircle M → ∃ (u : ℚ_[ℓ]) (F' : Fibre P'), ‖u‖ = 1 ∧ F'.pt = u • G.pt ∧ ∀ τ, F.IsTransport F' τ → rk (X.map f) ≤ test (C * M) f (τ X) + ε := by
  obtain ⟨E, h, d, d'⟩ := F.exists_expr x (ε := ε / 4) (by positivity)
  obtain ⟨_, _, _, _, _, _, A, B, e⟩ := h.exists_test f
  obtain ⟨ξ, pξ, lξ, le⟩ := exists_slack (sub_lt_sub_left (show ε / 4 < ε / 2 by linarith) (rk (toMap (A.map F.value)).range))
  obtain ⟨θ, deep, q⟩ := (((tendsto_matLen (A.map F.value)).eventually_const_lt (sub_lt_self _ (show 0 < ε / 4 by positivity))).and (eventually_gt_atTop 0)).exists
  have one := Bop.one_lt
  refine ⟨768 * θ * ℓ / ξ ^ 2, by positivity, (eventually_ge_atTop 1).mono fun M pM P' G c => ?_⟩
  set Θ := 768 * θ * ℓ / ξ ^ 2 * M with hΘ
  have pΘ : 0 < Θ := by positivity
  by_contra! H
  have bound (u : ℚ_[ℓ]) (n : ‖u‖ = 1) : ∀ᶠ i in uiter 𝒦 P'.inner,
      matLen (A.map fun a => (a i.1).1 (level i.1 (u • G.pt i))) Θ / Θ ≤ rk (toMap (A.map F.value)).range - ε / 2 := by
    let F' : Fibre P' := ⟨u • G.pt, by simpa [norm_unit_smul n] using G.small, G.spread.imp fun r => .imp_right fun h k x => (h k (u⁻¹ • x)).mono fun j h => by
      rwa [← norm_unit_smul n, smul_sub, smul_inv_smul₀ (norm_pos_iff.1 (by simp [n]))] at h⟩
    obtain ⟨τ, t, l⟩ := H u F' n rfl
    refine (F'.tendsto_len A pΘ).eventually_le_const ?_
    have a := (e ⟨P', F'⟩).2 F'.norm_value_le Θ pΘ
    have b := (e ⟨P, F⟩).1
    have c := (abs_le.1 ((abs_test_sub_le f (τ X) (E ⟨P', F'⟩) pΘ).trans (distMod_le_dist _ _ pΘ))).1
    have o := (abs_le.1 ((abs_rk_sub_le ..).trans (dist_map_le f X (E ⟨P, F⟩)))).2
    dsimp only [values] at a b c o
    linarith [F.rank_eq F' B, d' t]
  obtain ⟨U, n, T⟩ := thick_circles pM
  refine deep.not_ge (le_of_tendsto (F.tendsto_len A q) (eventually_uiter.2 ?_))
  filter_upwards [P.free T, F.eventually_half, G.eventually_half, U.eventually_all.2 fun u m => eventually_uiter.1 (bound u (n u m))] with k T a b bound
  exact .of_forall fun j => (harnackProperty_forms A k Θ q pξ lξ (by gcongr; nlinarith) (le_of_eq (by rw [hΘ]; field_simp; ring))
    (T (P'.inner k) (fun j => G.pt (k, j)) _ (fun _ => c.near _) (c.spread k) fun u m => (bound u m).mono fun j l => ⟨b _ u (n u m), l⟩) _
    (by simpa using a _ 1 norm_one)).trans le

theorem exists_order {X Y : P.V.K.Sub ι} (x : F.field X) (y : F.field Y) (p : 0 < ε) : ∃ C > 0, ∀ᶠ M in atTop, ∀ (P' : Power K 𝒦) (G : Fibre P'),
    G.OnCircle M → ∃ (u : ℚ_[ℓ]) (F' : Fibre P'), ‖u‖ = 1 ∧ F'.pt = u • G.pt ∧
      ∀ τ, F.IsTransport F' τ → exc X Y ≤ excMod (C * M) (τ X) (τ Y) + ε := by
  obtain ⟨C, q, h⟩ := F.exists_order_test (F.field.prod x y) (.fst + .snd) p
  refine ⟨C, q, (h.and (eventually_gt_atTop 0)).mono fun M ⟨h, o⟩ P' G c => (h P' G c).imp fun u => .imp fun F' ⟨a, b, h⟩ => ⟨a, b, fun τ t => ?_⟩⟩
  have := h τ t
  rw [← Lin.Sub.sup_eq_map, τ.map_prod x y] at this
  rw [excMod_eq_test _ _, exc, τ.rk_eq y]; linarith

end Fibre
end SteinbergForms.Sheets
