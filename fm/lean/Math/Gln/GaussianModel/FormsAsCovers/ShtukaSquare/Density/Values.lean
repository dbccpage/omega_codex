import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Mautner
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Refinement
import Gln.GaussianModel.AllRanks.ShtukaField.FarValues

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Blur.Dense
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix Far
open scoped NumberField
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)
open RamanujanBound.Cusp (GA global)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} {ι : Type} [Finite ι] {ε : ℝ}

theorem exists_apart_eq {k : Lin} [Sited k] {B Λ : Type} (e e' : Formula k B Λ ι) : ∃ c, ∀ {Ω : Lin} [Sited Ω] (j : SitedFieldEmbedding k Ω) (T),
    e.apart e' j T = c + (e.domain.value j T + e.kernel.value j T) + (e'.domain.value j T + e'.kernel.value j T) - 2 * (e.inf e').domain.value j T := by
  refine ⟨rk (e.rel.comap .inr) + rk (e'.rel.comap .inr) - 2 * rk ((e.inf e').rel.comap .inr), fun j T => ?_⟩
  have mem {α : Type} [Finite α] (R : k.Sub (α ⊕ ι)) (x) : x ∈ R.comap .inl ↔ R.Rel x 0 := by simp [Lin.Sub.Rel]
  have : (e.inf e').rel.comap .inl = (e.rel.comap .inl).prod (e'.rel.comap .inl) := by
    ext x; rw [mem, Lin.Sub.mem_prod, mem, mem]; simp [Pi.zero_def]
  have ker : (e.inf e').kernel.value j T = (e.kernel.sum e'.kernel).value j T := congrArg (fun C => solCount _ (j C) _) this
  simp only [Formula.apart, Formula.rank]; rw [ker, RankTest.value_sum]; ring

theorem exists_vecMul_eq {F : Type} [Field F] {k : ℕ} {b : Fin k → F} (z : b ≠ 0) (a : Fin k) : ∃ γ : GL (Fin k) F, b ᵥ* γ.1 = Pi.single a 1 := by
  obtain ⟨j, z⟩ := Function.ne_iff.1 z
  let γ : GL (Fin k) F := .mkOfDetNeZero (((1 : Matrix (Fin k) (Fin k) F).updateRow j b).submatrix (Equiv.swap a j) id) <| by
    rw [det_permute, ← cramer_transpose_apply, transpose_one, cramer_one]
    exact mul_ne_zero ((Units.isUnit _).map (Int.castRingHom F)).ne_zero z
  have : Pi.single a 1 ᵥ* γ.1 = b := by ext; simp [γ]
  exact ⟨γ⁻¹, by rw [← this, vecMul_vecMul, γ.mul_inv, vecMul_one]⟩

variable [HasField n]

theorem directions_value_lt (t : RankTest L Pos (Cond n)) {x : FarPoint n} (m : x.α ∈ linearAt x.g) (p : 0 < ε) :
    ∀ᶠ α in directions x.g, t.value (.id L) (FarPoint.model W ⟨x.g, α⟩) < t.value (.id L) (x.model W) + ε := by
  refine LineOpen.eventually (fun α a β => ?_) m (lt_add_of_pos_right _ p)
  generalize t.value (.id L) (x.model W) + ε = r at a ⊢
  generalize x.g = g at a ⊢
  have e (c : Qbar) : FarPoint.site ⟨g, α + c • β⟩ = fun v => FarPoint.site ⟨g, α⟩ v + c * FarPoint.site ⟨g, β⟩ v := by
    ext; simp [FarPoint.site, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  filter_upwards [Pencil.eventually_countAt_lt (fun s => (levels W).frame (t.kind (t.frame s) * density g))
    (fun s => have p := mul_pos (t.kind (t.frame s)).2 (density_pos g); ((levels W).scale_width p).symm ▸ p) t.frame t.coeff
    (fun s => (t.label s).2 / t.kind (t.frame s)) (fun s => vectors g (t.label s).1) (fun _ => FarPoint.site ⟨g, α⟩) (fun _ => FarPoint.site ⟨g, β⟩)
    (fun s v => (t.label s).1 (address g v) / (t.kind (t.frame s) * density g)) (sub_pos.2 a)] with c h
  have := h 0
  unfold RankTest.value Layout.kernels FarPoint.model FarPoint.frame at this ⊢
  simp only [Pencil.countAt, zero_mul, add_zero, SitedFieldEmbedding.id_apply, add_sub_cancel] at this
  simpa only [e, SitedFieldEmbedding.id_apply] using this

def irregularity (e : FarFormula L n ι) (T : FarModel L n) : ℝ :=
  e.domain.value (constants L).incl T + e.kernel.value (constants L).incl T - (genericCount W e.domain + genericCount W e.kernel)

theorem directions_gap_le (e : FarFormula L n ι) {x : FarPoint n} (m : x.α ∈ linearAt x.g) (Z) (p : 0 < ε) : ∀ᶠ α in directions x.g,
    e.gap (constants L).incl (x.model W) Z - irregularity W e (x.model W) ≤
      e.gap (constants L).incl (FarPoint.model W ⟨x.g, α⟩) Z - irregularity W e (FarPoint.model W ⟨x.g, α⟩) + 2 * ε := by
  let c : Formula L Pos (Cond n) ι := .const Z
  obtain ⟨_, h⟩ := exists_apart_eq c (e.push (constants L).incl)
  filter_upwards [directions_value_lt W (c.inf (e.push (constants L).incl)).domain m p] with α l
  have k : c.kernels (x.model W) = c.kernels (FarPoint.model W ⟨x.g, α⟩) := funext fun s => s.elim
  have a : c.domain.value (.id L) (x.model W) = c.domain.value (.id L) (FarPoint.model W ⟨x.g, α⟩) := congrArg (solCount _ _) k
  have b : c.kernel.value (.id L) (x.model W) = c.kernel.value (.id L) (FarPoint.model W ⟨x.g, α⟩) := congrArg (solCount _ _) k
  have d (T) : (e.push (constants L).incl).domain.value (.id L) T + (e.push (constants L).incl).kernel.value (.id L) T =
    e.domain.value (constants L).incl T + e.kernel.value (constants L).incl T := rfl
  rw [e.gap_eq_apart, e.gap_eq_apart, h, h, d, d, irregularity, irregularity]; linarith

theorem Finer.dist_le (𝓕 : Finer n) (e : FarFormula L n ι) (p : 0 < ε) : ∃ S ∈ recedingFilter n, ∀ g ∈ S, ∀ g' ∈ S, g ∈ linearGL n → g' ∈ linearGL n → ∀ X Z Z',
    dist Z Z' ≤ e.gap (constants L).incl ((𝓕.pt g).model W) Z + e.gap (constants L).incl ((𝓕.pt g').model W) Z' + irregularity W e ((𝓕.pt g).model W) +
      irregularity W e ((𝓕.pt g').model W) + 2 * Sht.gap X e + dist (Sht.act W g⁻¹ X) (Sht.act W g'⁻¹ X) + 2 * ε := by
  obtain ⟨S, s, h⟩ := 𝓕.genericCount_le W (e.inf e).domain p
  refine ⟨S, s, fun g m g' m' lin lin' X Z Z' => ?_⟩
  have model (g h) : ((𝓕.pt h).model W).act g⁻¹ = (𝓕.pt (g * h)).model W := by rw [FarPoint.model_act, inv_inv]
  replace h := h (Sum.elim (fun _ => g) fun _ => g') (Sum.forall.2 ⟨fun _ => m, fun _ => m'⟩) ((e.act g⁻¹).inf (e.act g'⁻¹)).domain fun h =>
    congrArg (solCount (e.inf e).frame _) <| funext fun
      | .inl s => congrFun₂ (model g h) (e.kind (e.frame s)) (e.label s)
      | .inr s => congrFun₂ (model g' h) (e.kind (e.frame s)) (e.label s)
  obtain ⟨c, eq⟩ := exists_apart_eq (e.act g⁻¹) (e.act g'⁻¹)
  obtain ⟨x⟩ : Nonempty (GenericPoint W n) := inferInstance
  have move {Ω : Lin} [Sited Ω] (j : SitedFieldEmbedding _ Ω) (T g) : (e.act g).domain.value j T + (e.act g).kernel.value j T =
    e.domain.value j (FarModel.act g T) + e.kernel.value j (FarModel.act g T) := rfl
  have a := eq (constants L).incl ((𝓕.pt 1).model W)
  have b := eq x.const x.model
  rw [move, move, model, model, mul_one, mul_one] at a
  rw [move, move, x.isGeneric.act (inv_mem lin), x.isGeneric.act (inv_mem lin), x.isGeneric.act (inv_mem lin'), x.isGeneric.act (inv_mem lin'), x.isGeneric] at b
  have hi := (e.act g⁻¹).apart_le_gap (e.act g'⁻¹) x.const x.model (x.emb (Sht.act W g⁻¹ X))
  grw [(e.act g'⁻¹).gap_le_dist _ _ _ (x.emb (Sht.act W g'⁻¹ X))] at hi
  rw [IsGeneric.gap_emb, IsGeneric.gap_emb, Sht.gap_act _ (inv_mem lin), Sht.gap_act _ (inv_mem lin'), x.emb.isometry.dist_eq] at hi
  have lo := (e.act g⁻¹).gap_le_apart (e.act g'⁻¹) (constants L).incl ((𝓕.pt 1).model W) Z
  rw [e.gap_act, e.gap_act, model, model, mul_one, mul_one] at lo
  unfold irregularity; unfold FarPoint.count at h
  linarith [e.dist_le_gap (constants L).incl ((𝓕.pt g').model W) Z Z']

theorem Finer.exists_model (𝓕 : Finer n) {g δ A} {α : Fin n → 𝓞 (Fld n)} (e : g * ratGL δ = resGL n A) (m : intDir α ∈ linearAt g) (z : intDir α ≠ 0) :
    ∃ γ, (𝓕.pt (resGL n (A * global γ))).model W = FarPoint.model W ⟨g, intDir α⟩ := by
  have cast (β : Fin n → Fld n) (M : Matrix (Fin n) (Fin n) ℚ) : (embeddingInAlgebraicClosure₂ n <| β ·) ᵥ* M.map (↑) = fun j => embeddingInAlgebraicClosure₂ n ((β ᵥ* M.map (↑)) j) := by ext; simp [vecMul, dotProduct]
  replace m := (isStable_mul_rat.1 (e ▸ isStable_of_mem (restrictScalarsGL_mem n A))).vecMul_mem m δ
  replace z : intDir α ᵥ* δ.1.map (↑) ≠ 0 := fun h => z <| by
    simpa [← map_cast_mul] using congrArg (· ᵥ* δ⁻¹.1.map (↑)) h
  rw [← FarPoint.model_mul_rat W ⟨g, _⟩ δ]; dsimp only
  rw [e, linearAt_of_mem (restrictScalarsGL_mem n A), mem_linearAt_one] at m
  rw [e]; unfold intDir at m z ⊢; rw [cast] at m z ⊢
  generalize (fun i => (α i : Fld n)) ᵥ* δ.1.map (↑) = β at m z
  obtain ⟨b, rfl⟩ : IsLinDir n β := ⟨headDir n β, funext fun i => (embeddingInAlgebraicClosure₂ n).injective ((map_linDir n (Algebra.ofId _ Qbar) _ i).trans (congrFun m.eq i))⟩
  obtain ⟨γ, h⟩ := exists_vecMul_eq (b := b) (by rintro rfl; exact z (by ext; simp)) 𝓕.a
  refine ⟨γ, ?_⟩
  rw [← FarPoint.model_mul_rat W ⟨resGL n A, _⟩ (restrictScalarsRat₂ n γ), map_mul, restrictScalarsGL_global]; dsimp only
  suffices linDir n b ᵥ* (restrictScalarsRat₂ n γ).1.map (↑) = linDir n (b ᵥ* γ.1) by rw [cast, this, h]
  have sum (x) (b : Fin (frank n) → Fld n) : ∑ i, restrictionCoordinates n x i * linDir n b i = b ⬝ᵥ x := by simpa [Rat.smul_def, dotProduct, mul_comm] using sum_linDir n x b
  ext j
  obtain ⟨x, s⟩ := (restrictionCoordinates n).surjective (Pi.single j 1)
  have := sum_mulVec_mul (restrictScalarsRat₂ n γ).1 (restrictionCoordinates n x) (linDir n b)
  rw [show (restrictScalarsRat₂ n γ).1 *ᵥ restrictionCoordinates n x = restrictionCoordinates n (γ.1 *ᵥ x) from resMatQ_restrictionCoordinates .., sum, dotProduct_mulVec, ← sum, s] at this
  simpa [Pi.single_apply, apply_ite Rat.cast] using this.symm

variable [Arith L] [NeZero n] {X : (Sht (matrices L) n).Sub ι} {Y : FarPoint n → L.Sub ι}

theorem dist_values_le (fix : legFunctions _ n X) (v : Sht.HasValues X Y) (p : 0 < ε) : ∃ S ∈ generic (matrices L) n, ∀ x ∈ S, ∀ x' ∈ S, ∀ {δ δ' A A'},
    x.g * ratGL δ = resGL n A → x'.g * ratGL δ' = resGL n A' → dist (Y x) (Y x') ≤ dist ((adelic _ n).σ A⁻¹ X) ((adelic _ n).σ A'⁻¹ X) + ε := by
  have η : 0 < ε / 40 := by positivity
  obtain ⟨𝓕⟩ : Nonempty (Finer n) := inferInstance
  obtain ⟨e, near⟩ := Sht.exists_gap_lt X η
  obtain ⟨S, s, h⟩ := 𝓕.dist_le (matrices L) e η
  let Good (x : FarPoint n) := x.α ∈ linearAt x.g ∧ (∀ γ, x.g * ratGL γ ∈ S) ∧ e.gap (constants L).incl (x.model (matrices L)) (Y x) < ε / 40 ∧
    |irregularity (matrices L) e (x.model (matrices L))| < ε / 40
  have good : ∀ᶠ x in generic (matrices L) n, Good x := by
    filter_upwards [eventually_isLinear _, (tendsto_lattice _).eventually (Eventually.recedingFilter_rat s), (v.tendsto e).eventually_lt_const near,
      Metric.tendsto_nhds.1 ((tendsto_count (matrices L) e.domain).add (tendsto_count _ e.kernel)) _ η] with x a b c d using ⟨a.2, b, c, d⟩
  have pair {g g' α α' δ δ' A A'} (a : Good ⟨g, intDir α⟩ ∧ intDir α ≠ 0) (b : Good ⟨g', intDir α'⟩ ∧ intDir α' ≠ 0) (r : g * ratGL δ = resGL n A) (r' : g' * ratGL δ' = resGL n A') :
      dist (Y ⟨g, intDir α⟩) (Y ⟨g', intDir α'⟩) ≤ dist ((adelic _ n).σ A⁻¹ X) ((adelic _ n).σ A'⁻¹ X) + ε / 5 := by
    obtain ⟨γ, m⟩ := 𝓕.exists_model (matrices L) r a.1.1 a.2
    obtain ⟨γ', m'⟩ := 𝓕.exists_model (matrices L) r' b.1.1 b.2
    have same (A γ) : Sht.act _ (resGL n (A * global γ))⁻¹ X = (adelic _ n).σ A⁻¹ X := by
      rw [← map_inv, ← adelic_apply, _root_.mul_inv_rev, Action.mul, ← map_inv]
      exact (Action.field_iff _).1 ((adelic _ n).field_act (continuous_adelic X) fix _) _
    have := h (resGL n (A * global γ)) (by rw [map_mul, restrictScalarsGL_global, ← r, mul_assoc, ← map_mul]; exact a.1.2.1 _)
      (resGL n (A' * global γ')) (by rw [map_mul, restrictScalarsGL_global, ← r', mul_assoc, ← map_mul]; exact b.1.2.1 _) (restrictScalarsGL_mem ..) (restrictScalarsGL_mem ..) X (Y ⟨g, intDir α⟩) (Y ⟨g', intDir α'⟩)
    rw [m, m', same, same] at this
    linarith [a.1.2.2.1, b.1.2.2.1, lt_of_abs_lt a.1.2.2.2, lt_of_abs_lt b.1.2.2.2]
  have link {x : FarPoint n} {δ A} (a : Good x ∧ ∀ᶠ α in directions x.g, Good ⟨x.g, α⟩) (r : x.g * ratGL δ = resGL n A) :
      ∃ α, (Good ⟨x.g, intDir α⟩ ∧ intDir α ≠ 0) ∧ dist (Y x) (Y ⟨x.g, intDir α⟩) ≤ 2 * ε / 5 := by
    have most := a.2.and ((directions_site_ne x.g (t := 1) one_ne_zero).mono (q := (· ≠ 0)) (by rintro _ h rfl; simp [FarPoint.site] at h))
    obtain ⟨α, b⟩ := exists_int most
    obtain ⟨β, c, l⟩ := exists_int (most.and (directions_gap_le (matrices L) e a.1.1 (Y ⟨x.g, intDir α⟩) η))
    have := pair b c r r
    rw [dist_self] at this
    exact ⟨α, b, by linarith [e.dist_le_gap (constants L).incl (x.model (matrices L)) (Y x) (Y ⟨x.g, intDir α⟩), a.1.2.2.1, c.1.2.2.1, lt_of_abs_lt a.1.2.2.2,
      neg_lt_of_abs_lt c.1.2.2.2, e.gap_le_dist (constants L).incl (FarPoint.model (matrices L) ⟨x.g, intDir β⟩) (Y ⟨x.g, intDir α⟩) (Y ⟨x.g, intDir β⟩)]⟩
  refine ⟨_, good.and ((tendsto_fieldLattice _).eventually (eventually_most _ good)), fun x a x' b δ δ' A A' r r' => ?_⟩
  obtain ⟨α, a, l⟩ := link a r
  obtain ⟨α', b, l'⟩ := link b r'
  linarith [pair a b r r', dist_triangle4_right (Y x) (Y x') (Y ⟨x.g, intDir α⟩) (Y ⟨x'.g, intDir α'⟩)]

end FormsAsCovers.Blur.Dense
