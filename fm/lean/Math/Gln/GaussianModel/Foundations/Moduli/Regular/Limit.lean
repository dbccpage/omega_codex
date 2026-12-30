import Gln.GaussianModel.Foundations.Moduli.Regular.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Ultraproducts

noncomputable section
namespace GaussianFoundations.Moduli.SmoothCurve
open Lin.Sub Filter Topology Galois Set Rules MeasureTheory GaussianFoundations.Flow
open Nullstellensatz (SitedUltraproduct)

variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω']
  {c : SmoothCurve L} {x : c.Valued Ω} {x' : c.Valued Ω'} {ι : Type} [Finite ι] {X Y : L.Sub ι} {ℓ ℓ' : ℝ} {φ ψ : line → ℝ}

theorem keeps_iff {k : ℕ} {C : L.Sub (Fin k × ι)} (h : c.C C) :
    c.Keeps x C ↔ ∀ φ, IsProfile φ → exc (x C) (x ((c.K k φ).left ι)) = exc C ((c.K k φ).left ι) := by
  simp only [Keeps, excess_eq_rank_sub_rank_inf₂, x.rk_const h, x.map_left (c.alg_K _ _), sub_right_inj]

theorem isRegular_iff : c.IsRegular x ↔ ∀ ⦃ι : Type⦄ [Finite ι] ⦃k : ℕ⦄ ⦃C : L.Sub (Fin k × ι)⦄, c.Transverse C →
    ∀ φ, IsProfile φ → exc (x C) (x ((c.K k φ).left ι)) = exc C ((c.K k φ).left ι) := forall₅_congr fun _ _ _ _ t => keeps_iff t.1

namespace SameType

theorem symm (h : c.SameType x x') : c.SameType x' x := fun _ _ _ _ a b => (h a b).symm

theorem trans {Ω'' : Lin} [Tensor Ω''] {x'' : c.Valued Ω''} (h : c.SameType x x') (h' : c.SameType x' x'') : c.SameType x x'' :=
  fun _ _ _ _ a b => (h a b).trans (h' a b)

theorem dist_eq (h : c.SameType x x') (a : c.Alg X) (b : c.Alg Y) : dist (x X) (x Y) = dist (x' X) (x' Y) := by
  rw [dist_eq_excess_add_excess, dist_eq_excess_add_excess, h a b, h b a]

theorem isRegular (h : c.SameType x x') (r : c.IsRegular x') : c.IsRegular x :=
  isRegular_iff.2 fun _ _ _ _ t φ p => (h (c.alg_of_const t.1) (Class.left _ (c.alg_K _ _))).trans (isRegular_iff.1 r t φ p)

theorem periods (h : c.SameType x x') : c.periods x = c.periods x' :=
  Subgroup.ext fun u => forall₄_congr fun _ _ _ a => by rw [← dist_eq_zero, h.dist_eq (c.alg_tr u a) a, dist_eq_zero]

theorem free (h : c.SameType x x') (f : c.Free ℓ x') : c.Free ℓ x := by rwa [Free, h.periods]

theorem shift (h : c.SameType x x') (ξ) : c.SameType (c.shift ξ x) (c.shift ξ x') := fun _ _ _ _ a b => h (c.alg_tr _ a) (c.alg_tr _ b)

end SameType

variable (c) in
theorem sameType_extend (j : SitedFieldEmbedding Ω Ω') (x : c.Valued Ω) : c.SameType (c.extend j x) x := fun _ _ _ _ _ _ => j.excess_hom_eq ..

variable (c) in
theorem sameType_embed (σ : PartialFieldEmb c.field Ω) : c.SameType (c.embed σ) c.self := fun _ _ _ _ => σ.exc_apply_apply

variable (c) in
theorem isRegular_place (v) : c.IsRegular (c.place v) := fun _ _ _ _ t => t.2 v

variable (c) in
theorem isRegular_self : c.IsRegular c.self := fun _ _ _ _ _ _ _ => rfl

variable (c) in
theorem isRegular_embed (σ : PartialFieldEmb c.field Ω) : c.IsRegular (c.embed σ) := (c.sameType_embed σ).isRegular c.isRegular_self

theorem IsRegular.extend (r : c.IsRegular x) (j : SitedFieldEmbedding Ω Ω') : c.IsRegular (c.extend j x) := (c.sameType_extend j x).isRegular r

theorem IsRegular.shift (r : c.IsRegular x) (ξ) : c.IsRegular (c.shift ξ x) := isRegular_iff.2 fun ι _ k C t φ p => by
  rw [← (c.flow ξ).exc_apply_apply (c.alg_of_const t.1) (Class.left _ (c.alg_K _ _)), shift_apply, shift_apply, c.tr_const t.1,
    PHom.map_left _ (c.alg_K _ _), ← c.K_shift p]
  exact isRegular_iff.1 r t _ (p.shift _)

@[simp] theorem periods_shift (ξ) : c.periods (c.shift ξ x) = c.periods x := Subgroup.ext fun u =>
  ⟨fun h _ _ B a => by simpa [mul_assoc, ← line.real_comm] using h _ (c.alg_tr (line.real ξ)⁻¹ a),
    fun h _ _ B a => by simpa [line.real_comm] using h _ (c.alg_tr (line.real ξ) a)⟩

theorem Free.shift (f : c.Free ℓ x) (ξ) : c.Free ℓ (c.shift ξ x) := by rwa [Free, periods_shift]
theorem Free.extend (f : c.Free ℓ x) (j : SitedFieldEmbedding Ω Ω') : c.Free ℓ (c.extend j x) := (c.sameType_extend j x).free f
theorem Free.mono (f : c.Free ℓ x) (l : ℓ' ≤ ℓ) : c.Free ℓ' x := fun ξ m => f ξ ⟨m.1, m.2.trans l⟩

variable (c) in
theorem free_self (ℓ) : c.Free ℓ c.self := fun ξ m h =>
  m.1.ne' (by simpa using congrArg line.pos (c.injective (a₁ := line.real ξ) (a₂ := 1) (by simpa using h _ (c.alg_code 1))))

variable (c) in
theorem free_embed (σ : PartialFieldEmb c.field Ω) (ℓ) : c.Free ℓ (c.embed σ) := (c.sameType_embed σ).free (c.free_self ℓ)

theorem Free.eq_of_mem (f : c.Free ℓ x) {s t : line} (l : |line.pos t - line.pos s| ≤ ℓ) (m : s⁻¹ * t ∈ c.periods x) : s = t := by
  have k {s t : line} (l : line.pos t - line.pos s ≤ ℓ) (m : s⁻¹ * t ∈ c.periods x) : line.pos t ≤ line.pos s :=
    not_lt.1 fun h => f (line.pos (s⁻¹ * t)) (by constructor <;> simp only [pos_mul, pos_inv] <;> linarith) m
  rw [abs_sub_le_iff] at l
  exact line.ext ((k l.2 (by simpa using inv_mem m)).antisymm (k l.1 m))

theorem Free.apart (f : c.Free ℓ x) (p : IsProfile φ) (q : IsProfile ψ) (h : ∀ s t, φ s ≠ 0 → ψ t ≠ 0 → |line.pos t - line.pos s| ≤ ℓ) (s t) :
    ψ s < φ s → φ t < ψ t → s⁻¹ * t ∉ c.periods x := fun a b m =>
  b.not_gt (f.eq_of_mem (h s t ((q.1 s).trans_lt a).ne' ((p.1 t).trans_lt b).ne') m ▸ a)

theorem map_sup_iff (x : c.Valued Ω) (a : c.Alg X) (b : c.Alg Y) : x (X ⊔ Y) = x X ⊔ x Y ↔ x (X ⊓ Y) = x X ⊓ x Y := by
  have h := rk_sup_add_inf X Y
  rw [← x.rk_eq a, ← x.rk_eq b, ← rk_sup_add_inf (x X), ← x.rk_eq (Class.sup _ a b), ← x.rk_eq (Class.inf _ a b)] at h
  exact ⟨fun e => eq_of_le_of_rk_le (x.inf_le a b) (by rw [e] at h; linarith),
    fun e => (eq_of_le_of_rk_le (x.sup_le a b) (by rw [e] at h; linarith)).symm⟩

theorem IsRegular.map_K_inf [Regularity c] (r : c.IsRegular x) (p : IsProfile φ) (q : IsProfile ψ)
    (h : ∀ s t, ψ s < φ s → φ t < ψ t → s⁻¹ * t ∉ c.periods x) {k : ℕ} (l : mass (φ ⊔ ψ) ≤ k) :
    x (c.K k (φ ⊓ ψ)) = x (c.K k φ) ⊔ x (c.K k ψ) := by
  rw [← (map_sup_iff x (c.alg_K _ _) (c.alg_K _ _)).2 (c.K_sup p q k ▸ r.map_K_sup p q h k)]
  refine congrArg (x ·) (eq_of_le_of_rk_le (sup_le (c.K_anti (p.inf q) p inf_le_left k) (c.K_anti (p.inf q) q inf_le_right k)) ?_).symm
  have e {α} (a : IsProfile α) (b : α ≤ φ ⊔ ψ) : rk (c.K k α) = k - mass α :=
    (c.rk_K a k).trans (max_eq_left (sub_nonneg.2 ((mass_mono a (p.sup q) b).trans l)))
  have := rk_sup_add_inf (c.K k φ) (c.K k ψ)
  rw [← c.K_sup p q] at this
  linarith [e p le_sup_left, e q le_sup_right, e (p.sup q) le_rfl, e (p.inf q) inf_le_sup, mass_sup_add_inf p q]

theorem IsRegular.map_K_sup_leg [Regularity c] (r : c.IsRegular x) {F} (l : c.IsLeg F) (p : IsProfile φ) (q : IsProfile ψ)
    (h : ∀ s t, ψ s < φ s → φ t < ψ t → s⁻¹ * t ∉ c.periods x) : x (F.K (φ ⊔ ψ)) = x (F.K φ) ⊓ x (F.K ψ) := by
  obtain ⟨f, g, e⟩ := l
  have k α : x (F.K α) = perm g (pack (x f.Φ) (x (c.K f.k α))) := by
    rw [e.K, x.map_perm g (f.factor.alg_K α), ← x.map_pack f.const f.packing (c.alg_K _ _) (f.indep (f.off (c.on_K _ _)))]; rfl
  rw [k, k, k, r.map_K_sup p q h, (x.isPacking f.const f.packing).packs.pack_inf, Hom.map_inf]

theorem IsRegular.map_K_inf_leg [Regularity c] (r : c.IsRegular x) {F} (l : c.IsLeg F) (p : IsProfile φ) (q : IsProfile ψ)
    (h : ∀ s t, ψ s < φ s → φ t < ψ t → s⁻¹ * t ∉ c.periods x) (m : mass (φ ⊔ ψ) ≤ F.width) : x (F.K (φ ⊓ ψ)) = x (F.K φ) ⊔ x (F.K ψ) :=
  F.K_inf p q m ▸ (map_sup_iff x (F.alg_K _) (F.alg_K _)).2 (F.K_sup p q ▸ r.map_K_sup_leg l p q h)

section
variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] (c) (Λ : SitedUltraproduct 𝒰 K Ω) [Λ.Termwise] (x : ∀ i, c.Valued (K i))

theorem supported_values (a : c.Alg X) : Families.supported K fun i => x i X := (exists_on X).imp fun _ h => ⟨h.1, fun i => (x i).on a h.2⟩

def limit : c.Valued Ω where
  toFun X := Λ.lim fun i => x i X
  le _ _ _ := c.alg_of_const
  rk_eq a := tendsto_nhds_unique (Λ.tendsto_rk (c.supported_values x a)) (by simp [PPoint.rk_eq _ a])
  le_comap a b l := (Λ.lim_mono (c.supported_values x a) ((Families.supported K).comap (c.supported_values x b))
    (.of_forall fun i => (x i).le_comap a b l)).trans (Λ.lim_comap _ (c.supported_values x b)).le
  map_perm g _ a := by simpa only [PPoint.map_perm _ g a] using Λ.lim_perm g (c.supported_values x a)
  map_map f _ a := by simpa only [PPoint.map_map _ f a] using Λ.lim_map f (c.supported_values x (c.alg_of_const a))

theorem limit_apply (X : L.Sub ι) : c.limit Λ x X = Λ.lim fun i => x i X := rfl
theorem shift_limit (ξ) : c.shift ξ (c.limit Λ x) = c.limit Λ fun i => c.shift ξ (x i) := rfl

theorem tendsto_excess_limit (a : c.Alg X) (b : c.Alg Y) : Tendsto (fun i => exc (x i X) (x i Y)) 𝒰 (𝓝 (exc (c.limit Λ x X) (c.limit Λ x Y))) :=
  Λ.tendsto_excess₂ (c.supported_values x a) (c.supported_values x b)

def TendsToGeneric (l : Filter I) (x : ∀ i, c.Valued (K i)) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄, c.Alg X → c.Alg Y → Tendsto (fun i => exc (x i X) (x i Y)) l (𝓝 (exc X Y))

variable {x}

theorem isRegular_limit (r : ∀ᶠ i in 𝒰, c.IsRegular (x i)) : c.IsRegular (c.limit Λ x) := isRegular_iff.2 fun _ _ _ _ t φ p =>
  tendsto_nhds_unique_of_eventuallyEq (c.tendsto_excess_limit Λ x (c.alg_of_const t.1) (Class.left _ (c.alg_K _ _))) tendsto_const_nhds
    (r.mono fun _ r => isRegular_iff.1 r t φ p)

variable {c}

theorem TendsToGeneric.sameType (h : c.TendsToGeneric 𝒰 x) : c.SameType (c.limit Λ x) c.self :=
  fun _ _ _ _ a b => tendsto_nhds_unique (c.tendsto_excess_limit Λ x a b) (h a b)

theorem SameType.map_inf {x : c.Valued Ω} (h : c.SameType x c.self) (a : c.Alg X) (b : c.Alg Y) : x (X ⊓ Y) = x X ⊓ x Y :=
  eq_of_le_of_rk_le (x.inf_le a b) (le_of_eq (by simpa [excess_eq_rank_sub_rank_inf₂, x.rk_eq a, x.rk_eq (Class.inf _ a b)] using h a b))

def SameType.emb {x : c.Valued Ω} (h : c.SameType x c.self) : PartialFieldEmb c.field Ω where
  toFun X := x X
  map_inf := h.map_inf
  map_map f X (a : c.Alg X) := (eq_of_le_of_rk_le (x.map_le f a) (by
    have e := x.rk_eq (X := X ⊓ ker f) (by in_class)
    rw [h.map_inf a (by in_class), x.map_comap f (Class.bot _), x.map_bot] at e
    linarith [rk_exact f X, rk_exact f (x X), x.rk_eq a, x.rk_eq (Class.map _ (f := f) a)])).symm
  map_comap f X (a : c.Alg X) := eq_of_le_of_rk_le (x.comap_le f a) (by
    have e := h (X := Lin.Sub.map f ⊤) (by in_class) a
    rw [x.map_map f (Class.top _), x.map_top] at e
    rw [x.rk_eq (Class.comap _ a), rk_comap, rk_comap, e]; rfl)
  rk_eq := x.rk_eq
  map_perm := x.map_perm

@[simp] theorem SameType.emb_apply {x : c.Valued Ω} (h : c.SameType x c.self) : h.emb X = x X := rfl
@[simp] theorem SameType.embed_emb {x : c.Valued Ω} (h : c.SameType x c.self) : c.embed h.emb = x := rfl

end

variable (c)

structure Test : Type where
  n : ℕ
  (X Y : L.Sub (Fin n))
  ε : ℝ
  left : c.Alg X
  right : c.Alg Y
  pos : 0 < ε

def Passes (x : c.Valued Ω) (t : c.Test) : Prop := exc t.X t.Y - t.ε ≤ exc (x t.X) (x t.Y)

theorem exists_test (a : c.Alg X) (b : c.Alg Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : c.Test, ∀ {Ω : Lin} [Tensor Ω] {x : c.Valued Ω}, c.Passes x t → exc X Y - ε ≤ exc (x X) (x Y) :=
  ⟨⟨_, X.reindex (Finite.equivFin ι), Y.reindex (Finite.equivFin ι), ε, Class.reindex _ a, Class.reindex _ b, hε⟩,
    fun h => by simpa [Passes, PPoint.map_reindex _ _ a, PPoint.map_reindex _ _ b] using h⟩

theorem tendsToGeneric_of_passes {I : Type} {l : Filter I} {K : I → Lin} [∀ i, Tensor (K i)] {x : ∀ i, c.Valued (K i)}
    (h : ∀ t, ∀ᶠ i in l, c.Passes (x i) t) : c.TendsToGeneric l x := fun _ _ X Y a b => by
  refine tendsto_order.2 ⟨fun r l => ?_, fun r l => .of_forall fun i => ((x i).exc_point_le₂ a b).trans_lt l⟩
  obtain ⟨t, k⟩ := c.exists_test a b (half_pos (sub_pos.2 l))
  exact (h t).mono fun i h => by linarith [k h]

variable [Regularity c] (c' : SmoothCurve L') [Regularity c']

theorem exists_volume_not_passes_le (s : Finset c.Test) : ∃ M : ℝ, 0 ≤ M ∧ ∀ {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} {ℓ}, c.Free ℓ x →
    volume {ξ ∈ Icc 0 ℓ | ¬∀ t ∈ s, c.Passes (c.shift ξ x) t} ≤ .ofReal M := by
  choose M h using fun t : c.Test => c.exists_bound_on_jumps t.left t.right t.pos
  refine ⟨∑ t ∈ s, |M t|, by positivity, fun f => ?_⟩
  rw [ENNReal.ofReal_sum_of_nonneg (by simp)]
  refine le_trans (measure_mono fun ξ m => ?_) ((measure_biUnion_finset_le s _).trans
    (Finset.sum_le_sum fun t _ => (h t f).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))))
  obtain ⟨t, i, n⟩ := not_forall₂.1 m.2
  exact mem_biUnion i ⟨m.1, not_le.1 n⟩

theorem exists_common_shift (s : Finset c.Test) (s' : Finset c'.Test) : ∃ ℓ > 0, ∀ {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {x : c.Valued Ω}
    {x' : c'.Valued Ω'}, c.Free ℓ x → c'.Free ℓ x' → ∃ ξ ∈ Icc 0 ℓ, (∀ t ∈ s, c.Passes (c.shift ξ x) t) ∧ ∀ t ∈ s', c'.Passes (c'.shift ξ x') t := by
  obtain ⟨M, p, h⟩ := c.exists_volume_not_passes_le s; obtain ⟨M', p', h'⟩ := c'.exists_volume_not_passes_le s'
  refine ⟨M + M' + 1, by positivity, fun f f' => by_contra fun n => ?_⟩
  have : volume (Icc 0 (M + M' + 1)) ≤ _ := le_trans (measure_mono fun ξ m => ?_) ((measure_union_le ..).trans (add_le_add (h f) (h' f')))
  · rw [← ENNReal.ofReal_add p p', Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this; linarith
  · exact (not_and_or.1 fun k => n ⟨ξ, m, k⟩).imp (⟨m, ·⟩) (⟨m, ·⟩)

theorem exists_generic_shifts : ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (ℓ : I → ℝ),
    ∀ {K K' : I → Lin} [∀ i, Tensor (K i)] [∀ i, Tensor (K' i)] {x : ∀ i, c.Valued (K i)} {x' : ∀ i, c'.Valued (K' i)},
      (∀ i, c.Free (ℓ i) (x i)) → (∀ i, c'.Free (ℓ i) (x' i)) →
        ∃ ξ : I → ℝ, (c.TendsToGeneric 𝒰 fun i => c.shift (ξ i) (x i)) ∧ c'.TendsToGeneric 𝒰 fun i => c'.shift (ξ i) (x' i) := by
  classical
  choose ℓ _ h using fun i : Finset c.Test × Finset c'.Test × ℕ => c.exists_common_shift c' i.1 i.2.1
  have e (i : Finset c.Test × Finset c'.Test × ℕ) : ∀ᶠ j in (Ultrafilter.of atTop).toFilter, i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop i)
  refine ⟨_, .of atTop, ⟨(·.2.2), tendsto_atTop.2 fun n => (e (∅, ∅, n)).mono fun _ l => l.2.2⟩, ℓ, fun f f' => ?_⟩
  choose ξ _ a b using fun i => h i (f i) (f' i)
  exact ⟨ξ, c.tendsToGeneric_of_passes fun t => (e ({t}, ∅, 0)).mono fun i l => a i t (l.1 (by simp)),
    c'.tendsToGeneric_of_passes fun t => (e (∅, {t}, 0)).mono fun i l => b i t (l.2.1 (by simp))⟩

end GaussianFoundations.Moduli.SmoothCurve
