import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.DiagonalRows

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {R Λ V Ω : Type} [Sections R] [Ring Λ] [AddCommGroup V] [Module Λ V] {k : ℕ} {G : Gauge Λ} {a t : ℚ}

section

variable (M : Presentation R Λ k)

theorem entrywise_mul (c c' : consts R) (ξ : Ω → M.W) : entrywise Ω M c (entrywise Ω M c' ξ) = entrywise Ω M (c * c') ξ := by rw [map_mul]; rfl

theorem map_entrywise (c c' : consts R) (A : Submodule Λ (Ω → M.W)) : (A.map (entrywise Ω M c')).map (entrywise Ω M c) = A.map (entrywise Ω M (c * c')) := by
  rw [map_mul]; exact (Submodule.map_comp ..).symm

theorem map_lin (U : Submodule Λ (Fin k → M.W)) (q : Ω → Fin k → consts R) (c) :
    (U.map (.pi fun ω => lin M.const (q ω))).map (entrywise Ω M c) = U.map (.pi fun ω => lin M.const (c * q ω ·)) :=
  (Submodule.map_comp ..).symm.trans (congrArg (Submodule.map · U) (LinearMap.ext fun w => funext fun ω => lin_left M.const c (q ω) w))

theorem lin_unit {U} (shut : Layer.IsConstantStable M.const U) (q : Ω → Fin k → consts R) {u : (consts R)ˣ} (l : Lies unshared u.1.1) :
    U.map (.pi fun ω => lin M.const (q ω · * u)) = U.map (.pi fun ω => lin M.const (q ω)) := by
  apply le_antisymm <;> rintro _ ⟨w, m, rfl⟩
  · exact ⟨_, shut l w m, funext fun ω => (lin_right ..).symm⟩
  · exact ⟨_, shut (lies_inv l) w m, funext fun ω => (lin_right ..).symm.trans (by simp)⟩

theorem lin_scalar [NeZero k] (A : Submodule Λ M.W) (c) :
    (Submodule.pi univ fun _ : Fin k => A).map (.pi fun _ => lin M.const fun _ => c) = (Submodule.pi univ fun _ => A).map (entrywise Unit M c) := by
  apply le_antisymm <;> rintro _ ⟨w, m, rfl⟩
  · exact ⟨fun _ => ∑ i, w i, fun _ _ => sum_mem fun i _ => m i trivial, funext fun _ => (map_sum (M.const c) ..).trans (lin_apply ..).symm⟩
  refine ⟨fun i => if i = 0 then w () else 0, fun i _ => by dsimp only; split_ifs; exacts [m () trivial, zero_mem A], funext fun _ => (lin_apply ..).trans ?_⟩
  rw [← map_sum, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; rfl

theorem span_scalar [NeZero k] (π : Rep R) (s : R) : Row.span ⟨none, a, fun _ _ => s⟩ M π t = (⊤ : Submodule Λ _).map (entrywise Unit M (π (t - a) t (od s))) := by
  simpa only [Submodule.pi_top] using! lin_scalar M ⊤ (π (t - a) t (od s))

abbrev givenRows : Set (Row R k Unit) := range fun r => ⟨some r, M.deg r, fun _ => M.q r⟩

abbrev inside (a : ℚ) (θ : R) (π : Rep R) : SubquotientModule₂ ℚ R Λ := ⟨Unit → M.W, fun b c s => entrywise Unit M (π (b + a) (c + a) (ev s)),
  fun t => (⊤ : Submodule Λ _).map (entrywise Unit M (π t (t + a) (od θ))), fun t => spans M π (givenRows M) (t + a)⟩

theorem image_mdl_eq_inside [NeZero k] (a θ π) : (Formal.image M a θ).presentationModule M π = inside M a θ π := by
  change SubquotientModule₂.mk (Unit → M.W) (fun b c s => entrywise Unit M (π (b - -a) (c - -a) (ev s))) (fun t => spans M π {⟨none, a, fun _ _ => θ⟩} (t - -a))
    (fun t => spans M π (givenRows M) (t - -a)) = _
  simp only [spans, iSup_singleton, span_scalar, sub_neg_eq_add, add_sub_cancel_right]

theorem rest_image [NeZero k] (θ A π) : (Formal.image M a θ).rest M G A π t =
    G ((inside M a θ π).top t) ((inside M a θ π).bot t ⊔ (Submodule.pi univ fun _ => A).map (entrywise Unit M (π t (t + a) (od θ)))) := by
  change Formal.rest ⟨-a, {⟨none, a, fun _ _ => θ⟩}, givenRows M⟩ M G A π t = _
  simp only [Formal.rest, iSup_singleton, span_scalar, lin_scalar, sub_neg_eq_add, add_sub_cancel_right]

theorem fits_image {θ w} (pos : 0 ≤ a) (mem : θ ∈ (sections R).sec a) (deg : ∀ r, 0 ≤ M.deg r) (low : 0 ≤ w) : (Formal.image M a θ).Fits (sections R) w :=
  Formal.fits_iff.2 ⟨rows_singleton.2 ⟨pos, fun _ _ => mem⟩, ⟨finite_range _, forall_mem_range.2 fun r => ⟨deg r, fun _ => M.mem r⟩⟩, by rintro _ rfl; simpa [Formal.image]⟩

end

variable {K : Type} [OpField K] {d : ℕ} {X : Polarised K Unit d}

theorem gauge_consts (κ : consts X.Lim →+* Module.End Λ V) {A B : Submodule Λ V} (a : ∀ c, ∀ ξ ∈ A, κ c ξ ∈ A) (b : ∀ c, ∀ ξ ∈ B, κ c ξ ∈ B) (fin : G A B ≠ ∞) (c) :
    G (A.map (κ c)) B = .ofReal ‖c.1‖ * G A B := by
  obtain ⟨c, rfl⟩ := (value X).symm.surjective c
  exact (gauge_corner (κ.comp (value X).symm.toRingHom) (fun _ => a _) (fun _ => b _) fin c).trans
    (congrArg (ENNReal.ofReal · * G A B) (Diagonal.norm_ringHom ((consts X.Lim).subtype.comp (value X).symm.toRingHom) c).symm)

variable [NeZero d] {M : Presentation X.Lim Λ k} (μ : ScaledLengthModel X) {A C C₀ : Set (Row X.Lim k Ω)}

theorem ScaledLengthModel.commute {a b s} (m : s ∈ μ.𝓡.sec (b - a)) (c) : Commute (moveConsts even (moveConsts even c)) (μ.π a b (od s)) :=
  have ⟨_, _, lies⟩ := μ.is.lies
  Subtype.ext <| Apart.comm <| (QuaternionForms.lies_move even (Grand.Variety.lies_ev c.1)).apart (lies (μ.full.move odd m) (Grand.Variety.lies_range_odd_oddEmbedding s)) <|
    disjoint_left.2 (by rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩; simp)

theorem ScaledLengthModel.stable {a b s} (mem : ∀ x ∈ A, x.In μ.𝓡) (m : s ∈ μ.𝓡.sec (b - a)) : spans M μ.π A a ≤ (spans M μ.π A b).comap (entrywise Ω M (μ.π a b (ev s))) :=
  iSup₂_le fun x i => Submodule.map_le_iff_le_comap.2 fun w j => le_spans i ⟨_, isShut_const_elim M _ (Layer.model_ev (a := a - x.deg) (b := b - x.deg) (s := s) μ.is μ.full (by simpa)) w j,
    funext fun ω => (Layer.lin_comm μ.is μ.full (mem x i ω) m w).symm⟩

theorem Formal.over {P : Formal X.Lim k} (mem : ∀ x ∈ P.gen ∪ P.rel, x.In μ.𝓡) : (P.presentationModule M μ.π).Over μ.𝓡 := by
  have stable {A} (sub : A ⊆ P.gen ∪ P.rel) : (P.presentationModule M μ.π).Stable μ.𝓡 fun t => spans M μ.π A (t - P.e) := fun a b s m =>
    μ.stable (M := M) (a := a - P.e) (b := b - P.e) (s := s) (fun x i => mem x (sub i)) (by simpa)
  exact ⟨(μ.is.isRep.comp (Graded.maps_hom (𝓢 := μ.𝓡) (p := (· - P.e)) ev fun m => μ.full.move even (by simpa))).map (entrywise P.Ω M),
    stable subset_union_left, stable subset_union_right⟩

set_option maxHeartbeats 800000

variable (X) in
def largeModelsFilter (τ : ℚ) : Filter (ScaledLengthModel X) := (sections X.Lim).large.comap ScaledLengthModel.𝓡 ⊓ 𝓟 {μ | τ ≤ μ.τ}

omit [NeZero d] in
theorem eventually_ring_of_large {τ} {p : _ → Prop} (h : ∀ᶠ 𝓡 in (sections X.Lim).large, p 𝓡) : ∀ᶠ μ in largeModelsFilter X τ, p μ.𝓡 := mem_inf_of_left (h.comap _)

omit [NeZero d] in
theorem eventually_le_tau (τ) : ∀ᶠ μ in largeModelsFilter X τ, τ ≤ μ.τ := mem_inf_of_right (mem_principal_self _)

omit [NeZero d] in
theorem Rows.eventually_in_largeModelsFilter [Finite Ω] {τ} (h : Rows A) : ∀ᶠ μ in largeModelsFilter X τ, ∀ x ∈ A, x.In μ.𝓡 :=
  eventually_ring_of_large (h.1.eventually_all.2 fun x m => eventually_all.2 fun ω => eventually_all.2 fun i => Graded.eventually_mem ((h.2 x m).2 ω i))

omit [NeZero d] in
theorem eventually_scaledLengthModels (τ) {p : _ → Prop} (h : ∀ᶠ μ in largeModelsFilter X τ, p μ) : ∀ᶠ μ in scaledLengthModels X, p μ := h.filter_mono (le_inf inf_le_left (le_principal_iff.2 (scaledLengthModels_top τ)))

theorem exists_of_eventually_largeModelsFilter {p : ScaledLengthModel X → Prop} {ν : ℝ} {τ τ' : ℚ} (h : ∀ᶠ μ in largeModelsFilter X τ', p μ) (le : τ' ≤ τ) (pos : 0 < ν) (pτ : 0 ≤ τ) (small : ν * τ ^ d < 1) : ∃ μ, p μ ∧ μ.ν = ν ∧ μ.τ = τ := by
  obtain ⟨F, sub, count, h⟩ := Graded.eventually_large.1 (eventually_comap.1 (eventually_inf_principal.1 h))
  obtain ⟨π, is⟩ := exists_model (X := X) pos pτ small sub count
  exact ⟨⟨is, fun _ => const_mem_generatedRing⟩, h _ subset_generatedRing _ rfl le, rfl, rfl⟩

theorem thick_inside [NeZero k] {θ w τ} (p : (Formal.image M a θ).Fits (sections _) w) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) :
    ∀ᶠ μ in largeModelsFilter X τ, θ ∈ μ.𝓡.sec a ∧ (∀ x ∈ givenRows M, x.In μ.𝓡) ∧ ∃ m, ((inside M a θ μ.π).mod (inside M a θ μ.π).top ⊥).Thick μ.𝓡 G X.geometry.toSpace {0} m ∧
      (inside M a θ μ.π).Thick μ.𝓡 G X.geometry.toSpace {0} m := (rows_union.2 ⟨p.gen, p.rel⟩).eventually_in_largeModelsFilter.mono fun μ mem => by
  have o := Formal.over (M := M) μ mem
  have m : θ ∈ μ.𝓡.sec a := mem _ (.inl rfl) () 0
  rw [image_mdl_eq_inside] at o
  have free := (μ.is.thick_free (G := G) (entrywise Unit M) (ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (gauge_ne_top fin _ _))).ge).even μ.is.le
    fun _ _ => μ.full.move even
  have thick := SubquotientModule₂.Covers.thick (N' := (inside M a θ μ.π).mod (inside M a θ μ.π).top ⊥) free ⟨fun t => entrywise Unit M (μ.π t (t + a) (od θ)),
    ⟨free.1, o.mod o.top SubquotientModule₂.stable_bot, fun {_ ξ} _ => Submodule.mem_sup_left ⟨ξ, trivial, rfl⟩, fun _ e => (congrArg _ e).trans (map_zero _), fun {b c s ξ} i _ => sub_eq_zero.2 <| by
      have x (t) : od θ ∈ μ.𝓡.sec (t + a - t) := μ.full.move odd (by simpa)
      have y : ev s ∈ μ.𝓡.sec (c - b) := μ.full.move even i
      dsimp only [id]; rw [entrywise_mul, entrywise_mul, ← μ.is.isRep.mul (x _) y, ← μ.is.isRep.mul (by simpa) (x _), (Grand.Variety.commute_evenEmbedding_oddEmbedding ..).eq]⟩,
    fun _ => G.eq_zero le_sup_left⟩
  exact ⟨m, fun x i => mem x (.inr i), _, thick, o, fun Ω _ _ _ t h => (G.anti_right (sup_le_sup_left (Submodule.pi_mono fun _ _ => bot_le) _)).trans (thick.le t h)⟩

theorem thick_of_const [Fintype Ω] {m : ℝ≥0} (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (const : ∀ x ∈ A ∪ C₀, x.deg = 0 ∧ ∀ ω i, x.q ω i ∈ consts X.Lim) (sub : C₀ ⊆ C)
    (mem : ∀ x ∈ A ∪ C, x.In μ.𝓡) (pos : 0 < t) (top : t ≤ μ.τ) (l : G (spans M μ.π A t) (spans M μ.π C₀ t) ≤ .ofReal (X.tower.v * t ^ d) * m) :
    ((Formal.mk 0 A C).presentationModule M μ.π).Thick μ.𝓡 G X.geometry.toSpace {0} m := by
  obtain ⟨f, e⟩ := Subtype.val_injective (p := (· ∈ consts X.Lim)).hasLeftInverse
  replace e (c : consts X.Lim) : f c = c := e c
  let U (A : Set (Row X.Lim k Ω)) := spans M (fun _ _ s => moveConsts even (f s)) A 0
  let φ := (entrywise Ω M).comp (moveConsts (Layer.lift even))
  have rep := μ.is.isRep
  have comm {x} (i : x ∈ A ∪ C₀) (ω j) (c) : Commute (moveConsts (Layer.lift even) c) (moveConsts even (f (od (x.q ω j)))) := by
    rw [show f (od (x.q ω j)) = _ from e (moveConsts odd ⟨_, (const x i).2 ω j⟩)]
    refine Subtype.ext <| Apart.comm <| (QuaternionForms.lies_move _ (Nominal.lies c.1)).apart (QuaternionForms.lies_move even (Grand.Variety.lies_range_odd_oddEmbedding _)) <| disjoint_left.2 ?_
    rintro _ ⟨u, -, rfl⟩; obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := TestsBoundedBy.even_or_odd u <;> simp
  have stable {B} (sub : B ⊆ A ∪ C₀) (c) : U B ≤ (U B).comap (φ c) := iSup₂_le fun x i => Submodule.map_le_iff_le_comap.2 fun w j =>
    le_spans i ⟨_, isShut_const_elim M _ (c := moveConsts (Layer.lift even) c) ((QuaternionForms.lies_move _ (Nominal.lies c.1)).mono <| by
      rintro _ ⟨u, -, rfl⟩; obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := TestsBoundedBy.even_or_odd u <;> simp [unshared]) w j, funext fun ω => (lin_right ..).symm.trans <|
        .trans (by simp only [(comm (sub i) ω _ c).eq]) (lin_left M.const (moveConsts (Layer.lift even) c) (fun j => moveConsts even (f (od (x.q ω j)))) w).symm⟩
  have act {a b s} (m : s ∈ μ.𝓡.sec (b - a)) : φ (μ.π a b s) = entrywise Ω M (μ.π a b (ev s)) := congrArg (entrywise Ω M) (Layer.model_move μ.is μ.full even m).symm
  have one (t) : φ (μ.π t t 1) = entrywise Ω M (μ.π t t 1) := by rw [act (μ.𝓡.one_mem' t), map_one]
  have eq {B} (sub : B ⊆ A ∪ C₀) (t) : (U B).map (φ (μ.π t t 1)) = spans M μ.π B t := by
    simp only [U, spans, Submodule.map_iSup]
    refine biSup_congr fun x i => (map_lin M _ _ (moveConsts (Layer.lift even) (μ.π t t 1))).trans ?_
    rw [Row.span, (const x (sub i)).1, sub_zero t]; congr 2; ext1 ω; congr 1; ext1 j
    have c := (moveConsts odd ⟨_, (const x (sub i)).2 ω j⟩).2
    rw [(comm (sub i) ..).eq, ← Layer.model_move μ.is μ.full even (μ.𝓡.one_mem' t), map_one, e ⟨od (x.q ω j), c⟩]
    exact Subtype.ext (μ.is.const c (μ.full _ c) t).symm
  let N : SubquotientModule₂ ℚ X.Lim Λ := ⟨Ω → M.W, fun _ _ s => φ (f s), fun _ => U A, fun _ => U C₀⟩
  have o : N.Over ⟨fun _ => (consts X.Lim).toAddSubgroup, (consts _).one_mem, (consts _).mul_mem⟩ :=
    ⟨⟨fun x y => by simp only [N, e ⟨_, x⟩, e ⟨_, y⟩, ← map_add]; exact congrArg φ (e (⟨_, x⟩ + ⟨_, y⟩)),
      fun x y => by simp only [N, e ⟨_, x⟩, e ⟨_, y⟩, ← map_mul]; exact congrArg φ (e (⟨_, x⟩ * ⟨_, y⟩))⟩,
      fun _ _ _ _ => stable subset_union_left _, fun _ _ _ _ => stable subset_union_right _⟩
  have pv := X.tower.v_pos
  have thick := μ.is.thick_row (G := G) (m := m) o (fun _ => id) (T := 0) (Ψ := fun a b s => (μ.π a b s).1) (fun _ _ _ _ => rfl) <| by
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 (le_trans ?_ l)
    rw [← eq subset_union_left, ← eq subset_union_right]
    refine le_trans ?_ (G.anti_right (Submodule.map_le_iff_le_comap.2 (stable subset_union_right _)))
    rw [gauge_consts φ (stable subset_union_left) (stable subset_union_right) (gauge_ne_top fin _ _), μ.is.rank top, max_eq_left (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (congrArg _ (by field_simp)).le (G.mono_left o.part_le)
  refine SubquotientModule₂.Covers.thick thick ⟨fun t => φ (μ.π (t - 0) (t - 0) 1), ⟨thick.1, Formal.over μ mem, fun i => Submodule.mem_sup_left ((eq subset_union_left _).le ⟨_, i, rfl⟩),
    fun _ i => spans_mono sub ((eq subset_union_right _).le ⟨_, i, rfl⟩), fun {a b s ξ} m _ => ?_⟩, fun t => G.eq_zero (le_sup_of_le_left (eq subset_union_left _).ge)⟩
  have m' : ev s ∈ _ := μ.full.move even m
  change φ _ (φ _ ξ) - entrywise Ω M _ (φ _ ξ) ∈ _
  simp only [sub_zero, e, one, act m, entrywise_mul, rep.one_mul m', rep.mul_one m', sub_self, zero_mem]

end FormsAsCovers.Summit.Robustness
