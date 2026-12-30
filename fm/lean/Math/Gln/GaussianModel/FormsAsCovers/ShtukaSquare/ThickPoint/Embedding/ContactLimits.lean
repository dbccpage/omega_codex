import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.Minimax

noncomputable section

namespace FormsAsCovers.Blur.Thick.Embed
open Grand GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology 𝔸
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim
open Maass (ulim HasLim udiag)
open FormsAsCovers.Blur.Contact (red value Exact IsProj)
open scoped BigOperators

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι I E : Type} [Finite ι] [VField E] {β : Set (Diagonal.Label n)}

local notation "𝕊" => Sht (matrices L) n
local notation "𝔽" => Op (Sht (matrices L) n)

theorem tendsto_mean (μ : Law L n) {f} : Bdd f → Tendsto (fun s : (k : ℕ) × (Fin (k + 1) → Touch L n) => 𝔼 i, f (s.2 i)) μ.𝒰 (𝓝 (μ.mean f)) := by
  rintro ⟨c, h⟩
  have mem (s : (k : ℕ) × (Fin (k + 1) → Touch L n)) : 𝔼 i, f (s.2 i) ∈ Set.Icc (-c) c :=
    ⟨Finset.le_expect Finset.univ_nonempty fun _ _ => neg_le_of_abs_le (h _), Finset.expect_le Finset.univ_nonempty fun _ _ => le_of_abs_le (h _)⟩
  obtain ⟨x, -, l⟩ := isCompact_Icc.ultrafilter_le_nhds' (μ.𝒰.map fun s : (k : ℕ) × (Fin (k + 1) → Touch L n) => 𝔼 i, f (s.2 i)) (s := .Icc (-c) c) (Ultrafilter.mem_map.2 (univ_mem' mem))
  exact tendsto_nhds_limUnder ⟨x, l⟩

theorem isMean (μ : Law L n) : IsMean μ.mean where
  const c := tendsto_nhds_unique (tendsto_mean μ (.const c)) (by simp)
  add a b := tendsto_nhds_unique (tendsto_mean μ (a.add b)) (by simpa only [Finset.expect_add_distrib] using (tendsto_mean μ a).add (tendsto_mean μ b))
  mul c _ a := tendsto_nhds_unique (tendsto_mean μ (a.mul c)) (by simpa only [Finset.mul_expect] using (tendsto_mean μ a).const_mul c)
  mono a b l := le_of_tendsto_of_tendsto' (tendsto_mean μ a) (tendsto_mean μ b) fun _ => Finset.expect_le_expect fun _ _ => l _

theorem exists_within {μ : Law L n} (h : μ.Within β) {f c} (b : Bdd f) (l : μ.mean f < c) : ∃ z : Touch L n, z.label ∈ β ∧ f z < c := by
  obtain ⟨s, m, l⟩ := (Eventually.and h ((tendsto_mean μ b).eventually_lt_const l)).exists
  obtain ⟨i, -, l⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty l
  exact ⟨_, m i, l⟩

theorem exact_y (z : Touch L n) : Exact z.y := by
  convert z.isContact.left.comp (Sht.act _ z.label.1⁻¹); exact SitedFieldEmbedding.ext fun _ _ _ => by simp

def values {k : Lin} [Tensor k] [Complete k] [Products k] (y : SitedFieldEmbedding k (lin E)) : Op k →ₒ E := (ofOp E).comp (OpHom.ofFEmb y)

theorem values_apply (y : SitedFieldEmbedding 𝕊 (lin E)) (a) : values y a = value y a := rfl

theorem isProj_value {y : SitedFieldEmbedding 𝕊 (lin E)} (h : Exact y) {e : 𝔽} (i : e * e = e) : IsProj (y e.range) (.of fun _ _ => value y e) := by
  have mem (x) : x ∈ y e.range ↔ ∃ a, value y e * a = x () := by
    rw [← range_ofFEmb, show OpHom.ofFEmb y e = toOp E (value y e) from Op.graph_inj.1 (by rw [Contact.graph_value, graph_ofFEmb])]; exact Op.mem_range
  refine ⟨by simpa using h.v_nonneg e, fun x => (mem _).2 ⟨x (), by simp [Matrix.mulVec, dotProduct]⟩, fun {x} m => funext fun _ => ?_⟩
  obtain ⟨a, k⟩ := (mem _).1 m
  simp [Matrix.mulVec, dotProduct, ← k, ← mul_assoc, ← map_mul, i]

theorem exists_product (C A : Lin.Sub 𝕊 Unit) : ∃ a c : 𝔽, ‖OpHom.ofFEmb (Dense.SquareField.fst L n) a * OpHom.ofFEmb (Dense.SquareField.snd L n) c‖ = exc (Dense.SquareField.snd L n C) (Dense.SquareField.fst L n A) ∧
    ∀ (z : Touch L n) (θ : Far.Pos), exc (red θ (z.x C)) (red θ (z.y A)) = 1 - lenTo θ (value z.y a * value z.x c) / θ := by
  obtain ⟨c, i, rfl, -⟩ := Op.exists_proj (exists_isCompl C).choose_spec
  obtain ⟨a, j, rfl, -⟩ := Op.exists_proj (exists_isCompl A).choose_spec
  refine ⟨1 - a, c, ?_, fun z θ => ?_⟩
  · rw [← Volume.exc_range_ker_eq_norm_mul, range_ofFEmb, show (OpHom.ofFEmb (Dense.SquareField.fst L n) (1 - a)).ker = Dense.SquareField.fst L n (1 - a).ker by simp only [Op.ker, graph_ofFEmb]; simp]
    congr 2; ext x
    simp only [Op.mem_ker, Op.mem_range]
    exact ⟨fun h => ⟨x (), (sub_eq_zero.1 h).symm⟩, fun ⟨v, e⟩ => e ▸ sub_eq_zero.2 congr($j v).symm⟩
  · rw [(isProj_value z.isContact.right i).excess_reduction_eq_card_sub (isProj_value (exact_y z) j)]
    have (a : Matrix Unit Unit z.E) : Mx.lenTo θ a = lenTo θ (a () ()) := by
      rw [show a = .diagonal fun _ => a () () from rfl]; simp
    simp [this, Matrix.mul_apply, sub_mul]

theorem isShare (A : Lin.Sub 𝕊 Unit) : IsShare fun θ (z : Touch L n) C => exc (red ⟨θ + 1, θ.cast_add_one_pos⟩ (z.x C)) (red _ (z.y A)) where
  mem _ _ _ := excess_mem_Icc ..
  mono _ _ _ _ l := Contact.excess_reduction_mono _ _ (by simpa)
  lip _ z C D := (excess_triangle₄ _ (red _ (z.x D)) _).trans (by rw [z.isContact.right _, add_comm])
  sub θ z C D := by
    generalize (⟨θ + 1, θ.cast_add_one_pos⟩ : Far.Pos) = θ
    have sup : red θ (z.x C) ⊔ red θ (z.x D) = red θ (z.x (C ⊔ D)) := eq_of_le_of_rk_le (sup_le ((red θ).mono (by simp)) ((red θ).mono (by simp))) <| by
      have := z.isContact.right θ C D
      simp only [exc, Spec.rk_eq] at this ⊢; linarith [z.x.rk_eq D, z.x.rk_eq (C ⊔ D)]
    refine le_trans (add_le_add (excess_mono₃ sup.ge le_rfl) (excess_mono₃ (le_inf ?_ ?_) le_rfl)) (Super.excess_submodular₃ ..) <;> exact (red θ).mono (by simp)

omit [NeZero n] in
theorem isClosed_special : IsClosed {h : Diagonal.Label n | h.1 ∈ FormsAsCovers.Blur.True.special n} := by
  have c : Continuous fun h : Diagonal.Label n => ((resEquiv n).symm ⟨h.1, h.2.1⟩).1.det :=
    (Units.continuous_val.comp ((resEquiv n).symm.continuous.comp (continuous_subtype_val.subtype_mk _))).matrix_det
  convert isClosed_eq c (continuous_const (y := 1)) using 3 with h
  refine ⟨fun ⟨g, d, e⟩ => ?_, fun d => ⟨_, Units.ext d, restrictScalarsGL_symm ..⟩⟩
  rw [show (⟨h.1, h.2.1⟩ : linearGL n) = resEquiv n g from Subtype.ext (e.symm.trans (val_resEquiv ..).symm), (resEquiv n).symm_apply_apply]; exact congrArg Units.val d

theorem exists_limit (c : IsCompact β) (U : Ultrafilter I) (z : I → Touch L n) (m : ∀ i, (z i).label ∈ β) : ∃ w : Touch L n, w.label ∈ β ∧
    (∀ θ (C A : Lin.Sub 𝕊 Unit), Tendsto (fun i => exc (red θ ((z i).x C)) (red θ ((z i).y A))) U (𝓝 (exc (red θ (w.x C)) (red θ (w.y A))))) ∧
    ∀ (ι : Type) [Fintype ι] (a b : ι → 𝔽), LawTo U (fun i => ∑ j, value (z i).y (a j) * value (z i).x (b j)) (∑ j, value w.y (a j) * value w.x (b j)) := by
  obtain ⟨l, ml, (t : Tendsto (z · |>.label) U _)⟩ := c.ultrafilter_le_nhds' (U.map (z · |>.label)) (Filter.mem_map.2 (univ_mem' m))
  obtain ⟨F, _, Λ, -⟩ := exists_lim U (z · |>.E)
  have has (j : ∀ i, SitedFieldEmbedding 𝕊 (lin (z i).E)) {ι : Type} [Finite ι] (X : Lin.Sub 𝕊 ι) : HasLim fun i => j i X :=
    let ⟨_, c, o⟩ := Site.exists_large (eventually_on X); .of_on c fun i => (j i).on o
  have lim {j : ∀ i, SitedFieldEmbedding 𝕊 (lin (z i).E)} (h : ∀ i, Exact (j i)) : ∃ J : SitedFieldEmbedding 𝕊 (lin F), Exact J ∧ (∀ {ι : Type} [Finite ι] (X : Lin.Sub 𝕊 ι), J X = limPoint Λ (ulim U (j · X))) ∧
      ∀ a, Tight U (fun i => value (j i) a) ∧ value J a = Λ fun i => value (j i) a := by
    obtain ⟨J, exact, e⟩ := Contact.exists_exact_lim Λ h
    refine ⟨J.comp (udiag U _), exact.comp _, fun X => e fun _ => X, fun a => ?_⟩
    have t : Tight U fun i => value (j i) a := .of_v (s := 0) (fun i => (h i).v_nonneg a) <|
      let ⟨T, _, c, k⟩ := Nominal.lies a; ⟨T, Set.subset_univ _, c, fun g f => funext fun i => (map_smul (values (j i)) g a).symm.trans (congrArg _ (k g f))⟩
    refine ⟨t, (toOp F).injective (Op.graph_inj.1 ((Contact.graph_value ..).trans (.trans ?_ (limPoint_graph Λ t))))⟩
    simp only [Contact.graph_value]; exact e fun _ => a.graph
  obtain ⟨y, -, ey, vy⟩ := lim fun i => exact_y (z i)
  obtain ⟨x, right, ex, vx⟩ := lim fun i => (z i).isContact.right
  obtain ⟨y', left, ey', -⟩ := lim fun i => (z i).isContact.left
  have eq : y' = y.comp (Sht.act _ l.1) := SitedFieldEmbedding.ext fun _ _ X => (ey' X).trans <| .trans (congrArg _ <| (@Maass.ultralimit_eq_iff _ _ _ _ _ _ _ _ (has _ X) (has _ _)).2 <| by
    simpa using tendsto_iff_dist_tendsto_zero.1 ((((Sht.continuous_act X).comp (continuous_subtype_val.subtype_mk fun h : Diagonal.Label n => h.2.1)).tendsto l).comp t)) (ey _).symm
  have same {ι : Type} [Finite ι] {X : Lin.Sub 𝕊 ι} (h : ∀ i, (z i).y.comp (Sht.act _ (z i).label.1) X = (z i).x X) : y' X = x X := by simp only [ey', ex, h]
  refine ⟨⟨F, y, x, l, isClosed_special.mem_of_tendsto t (.of_forall fun i => (z i).special), fun _ _ X m => by simp only [ey, ex, (z _).same m], eq ▸ ?_⟩, ml, fun θ C A => ?_, fun ι _ a b => ?_⟩
  · refine ⟨left, right, fun C => same fun i => (z i).isContact.const C, fun k => same fun i => (z i).isContact.leg₁ k, fun k => same fun i => (z i).isContact.leg₂ k, fun θ _ _ X => ?_⟩
    rw [ey', ex]; exact le_of_tendsto' (Contact.tendsto_dist_red ..) fun i => (z i).isContact.dist_le θ X
  · simp only [ey, ex]; exact Contact.tendsto_excess_reduction₂ ..
  · have t (j) := (vy (a j)).1.mul (vx (b j)).1
    simp only [(vy _).2, (vx _).2, ← Λ.map_mul (vy _).1 (vx _).1, ← Λ.map_sum fun j _ => t j]
    exact Λ.lawTo (.sum fun j _ => t j)

end FormsAsCovers.Blur.Thick.Embed
