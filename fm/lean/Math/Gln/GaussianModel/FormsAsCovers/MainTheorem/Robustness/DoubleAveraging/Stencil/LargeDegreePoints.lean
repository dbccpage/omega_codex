import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.Ratios
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.FrameChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.ScalarsToMatrices

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second.Stencils

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od late norm_hom)
open scoped ENNReal NNReal
open Grand.Variety (emb Consts Serves comb ideal excess tens)
open QuaternionForms (Rk)
open Submodule (span subset_span span_le)
open UltraPower (diag)

set_option maxHeartbeats 800000

theorem exists_patch {α : Type} (e f : α ↪ Site) (j : Site ↪ Site) (room : ∀ a s, f a ≠ j s) : ∃ J : Site ↪ Site, e.trans J = f := by
  have cases (s) : (∃ a, e a = s ∧ Function.extend e f j s = f a) ∨ Function.extend e f j s = j s :=
    (em (∃ a, e a = s)).imp (.imp fun a h => ⟨h, h ▸ e.injective.extend_apply ..⟩) (Function.extend_apply' _ _ _)
  refine ⟨⟨Function.extend e f j, fun s t h => ?_⟩, Function.Embedding.ext fun _ => e.injective.extend_apply ..⟩
  obtain ⟨a, rfl, x⟩ | x := cases s <;> obtain ⟨b, rfl, y⟩ | y := cases t <;> rw [x, y] at h
  exacts [congrArg e (f.injective h), (room _ _ h).elim, (room _ _ h.symm).elim, j.injective h]

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {δ ε : ℝ} {a t w : ℚ}

local notation "𝕂" => UltraPower K late

theorem excess_le_of_diag {F : Type} [OpField F] [Consts K F] {A : Set F} (fin : A.Finite) {y : UltraPower F late} {Λ r : ℝ} (pΛ : 0 < Λ) (pr : 0 ≤ r)
    (h : Rk (span 𝕂ᵐᵒᵖ (diag late '' A)) (ideal 𝕂 y) ≤ .ofReal (Λ * r)) : excess K Λ A ∅ ≤ r + ‖y‖ := by
  obtain ⟨y, rfl⟩ := UltraPower.mk_surjective late y
  refine le_of_forall_pos_le_add fun ε pε => ?_
  have pη : 0 < ε / 3 := by positivity
  have := Diagonal.Layers.eventually_close (F := K) (U := late) (fin.image fun a (_ : ℕ) => a) (B := fun i => ideal K (y i)) (r := Λ * (r + ε / 3)) pη <| by
    rw [image_image]
    refine ((Rk.anti_right ?_).trans h).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith))
    rintro _ ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := UltraPower.mk_surjective late z
    exact subset_span ⟨y * z, fun i _ => dvd_mul_right (y i) (z i), map_mul ..⟩
  obtain ⟨i, ⟨-, z, small, near⟩, lt⟩ := (this.and ((UltraPower.tendsto_rank late y).eventually_lt_const (lt_add_of_pos_right _ pη))).exists
  obtain ⟨x, a, b, l⟩ := Grand.Variety.exists_ideal_sup K (y i) z
  rw [image_image, image_id', Submodule.span_eq] at near
  exact (Grand.Variety.excess_le (y := x) (by positivity) ((Rk.anti_right ((sup_le a b).trans le_sup_right)).trans near)).trans (by linarith)

variable (X) in
def onSelf (J : Site ↪ Site) : consts X.Lim →+* Module.End 𝕂ᵐᵒᵖ 𝕂 := (Module.toModuleEnd 𝕂ᵐᵒᵖ (S := 𝕂) 𝕂).comp ((value X).toRingHom.comp (moveConsts J))

omit [NeZero d] in
theorem norm_value (J c) : ‖value X (moveConsts J c)‖ = ‖c.1‖ :=
  ((emb 𝕂 X.Lim).rank_map _).symm.trans ((congrArg (‖·.1‖) ((value X).symm_apply_apply _)).trans (norm_hom (moveHom J) c.1))

omit [NeZero d] in
theorem rank_onSelf (J c) : Rk (Submodule.map (onSelf X J c) ⊤) ⊥ = .ofReal ‖c.1‖ := by
  rw [show Submodule.map (onSelf X J c) ⊤ = QuaternionForms.img (value X (moveConsts J c)) from Submodule.ext fun _ => by simp [QuaternionForms.mem_img, onSelf, eq_comm, Dvd.dvd]]
  simpa using congrArg ENNReal.ofReal (norm_value J c)

theorem model_norm (μ : ScaledLengthModel X) {s} (m : s ∈ μ.𝓡.sec (t - a)) (la : a ≤ t) (lt : t ≤ μ.τ) : ‖s‖ * bulk μ a ≤ ‖(μ.π a t s).1‖ := by
  have one : Rk (⊤ : Submodule 𝕂ᵐᵒᵖ 𝕂) ⊥ = 1 := by simp
  have := model_onto (G := Rk) (U := ⊤) (B := ⊥) μ (onSelf X even) (by simp) (by simp) (by simp) lt m
  rw [sup_bot_eq, one, mul_one] at this
  replace this := (Rk.triangle _ _ ⊥).trans (add_le_add_left this _)
  have p := sub_nonneg.2 ((mul_le_of_le_one_left (bulk_nonneg μ a) (rank_le_one s)).trans (bulk_mono μ la))
  rw [rank_onSelf, rank_onSelf, ← ENNReal.ofReal_add p (norm_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity), μ.is.rank lt, ← bulk] at this
  linarith

theorem exists_huge {p : ScaledLengthModel X → Prop} (h : ∀ᶠ μ in scaledLengthModels X, p μ) (D : ℚ) : ∃ μ, p μ ∧ 2⁻¹ ^ (d + 1) ≤ bulk μ (μ.τ - D) := by
  obtain ⟨⟨Z, τ₀⟩, ⟨m, -⟩, h⟩ := (((sections X.Lim).large.basis_sets.comap _).inf (atTop_basis.comap _)).eventually_iff.1 h
  obtain ⟨τ, pos, top, long⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop τ₀).and (eventually_ge_atTop (2 * D)))).exists
  obtain ⟨μ, m, e, rfl⟩ := exists_of_eventually_largeModelsFilter (ν := 2⁻¹ / τ ^ d) (eventually_ring_of_large (X := X) (τ := τ) m) le_rfl (by positivity) pos.le (by rw [div_mul_cancel₀ _ (by positivity)]; norm_num)
  refine ⟨μ, h ⟨m, top⟩, le_trans (le_of_eq ?_) (bulk_mono μ (a := μ.τ * 2⁻¹) (by linarith))⟩
  rw [bulk, e, max_eq_left (by positivity)]; push_cast; rw [mul_pow, pow_succ]; field_simp

theorem exists_point {ι : Type} [Fintype ι] {D} {V : ι → X.Lim} (pD : 0 ≤ D) (nice : ∀ i, IsNice D (V i)) (pδ : 0 < δ) (pε : 0 < ε) (y x) : ∃ E : ι → 𝕂,
    (∀ i, Decided even ((value X).symm (E i)) ε) ∧ (‖comb 𝕂 V x‖ - δ) * 2⁻¹ ^ (d + 1) ≤ ‖comb 𝕂 E x‖ ∧
      Rk ((ideal 𝕂 y).comap (comb 𝕂 V)) (comb 𝕂 E).ker ≤ .ofReal (δ + (‖y‖ + δ)) := by
  classical
  obtain ⟨T, pT, σ, -, unit, Q, good, near⟩ := isLoose_known.fracs nice pδ pε
  obtain ⟨μ, all, large⟩ := exists_huge (eventually_all.2 fun i => (scaledLengthModels_mem (good i).1).and (good i).2) (D + T)
  have m (i) := (all i).1 (sub_sub_cancel μ.τ _)
  obtain ⟨_, le, ⟨S, rfl⟩, few⟩ := Rk.exists_fg_near (X := (ideal 𝕂 y).comap (comb 𝕂 V)) (Y := ⊥) (by simp) (ε := .ofReal δ) (by simpa)
  obtain ⟨j, odds, fresh, -⟩ := Slow.exists_fresh fun (x : ↥(insert x S)) i => ((value X).symm (x.1 i)).1
  obtain ⟨J, back⟩ := exists_patch ((Function.Embedding.subtype (· ∉ range j)).trans (even.trans even)) (.subtype _) j fun a s e => a.2 ⟨s, e.symm⟩
  replace back (s) (m : s ∉ range j) : J (even (even s)) = s := DFunLike.congr_fun back ⟨s, m⟩
  let z (x : ι → 𝕂) := ∑ i, Q i * moveConsts even ((value X).symm (x i))
  let E i := value X (moveConsts J (μ.π (μ.τ - (D + T)) μ.τ (Q i)))
  have key (x') (k : x' ∈ insert x S) : comb 𝕂 E x' = value X (moveConsts J (μ.π (μ.τ - (D + T)) μ.τ (z x'))) := by
    simp only [z, (model_sum μ m _).2, map_sum, map_mul, moveC_moveC]
    refine Finset.sum_congr rfl fun i _ => congrArg (E i * ·) ((value X).symm_apply_eq.1 (Subtype.ext (QuaternionForms.move_eq_self _ ((fresh.apply ⟨x', k⟩).apply i) ?_).symm))
    exact back
  replace near : Faint δ fun x => od σ * ev (comb 𝕂 V x) - z x := (near.comb fun x i => ev ((value X).symm ((x : ι → 𝕂) i)).1).mono le_rfl fun x => dvd_of_eq <| by
    simp only [sub_mul, Finset.sum_sub_distrib, (Grand.Variety.commute_evenEmbedding_oddEmbedding _ σ).eq, mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum]; rfl
  refine ⟨E, fun i => ?_, ?_, ?_⟩
  · rw [RingEquiv.symm_apply_apply]
    exact ((all i).2 _ _ (sub_sub_cancel ..)).move J (Function.Embedding.ext fun s => back _ fun ⟨t, e⟩ => by simpa [e] using odds t)
  · rw [key x (by simp)]
    refine le_trans (mul_le_mul ?_ large (by positivity) (norm_nonneg _)) ((model_norm μ (model_sum μ m _).1 (by linarith only [pD, pT]) le_rfl).trans
      (norm_value J _).ge)
    linarith only [near.norm_le x, norm_sub_norm_le (od σ * ev (comb 𝕂 V x)) (z x), rank_unit_mul (unit.map od) (ev (comb 𝕂 V x)), norm_hom ev (comb 𝕂 V x)]
  have faint : Faint (‖y‖ + δ) fun x : S => z x := have ⟨u, l, k⟩ := near
    (((Faint.map ev ⟨y, le_rfl, fun x : S => (le (subset_span x.2) : y ∣ comb 𝕂 V x)⟩).mul_left (od σ)).add ⟨u, l, fun x => (k x).neg_right⟩).mono le_rfl fun _ => by simp
  have := model_faint (G := Rk) (U := ⊤) (B := ⊥) μ (onSelf X J) (by simp) (by simp) (by simp) le_rfl (fun _ => (model_sum μ m _).1) faint
  rw [show Rk (⊤ : Submodule 𝕂ᵐᵒᵖ 𝕂) ⊥ = 1 by simp, mul_one] at this
  rw [sup_bot_eq] at few; rw [ENNReal.ofReal_add pδ.le (by positivity)]
  refine (Rk.triangle ..).trans (add_le_add few.le (le_trans ?_ (this.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) (bulk_le_one μ le_rfl))))))
  rw [← Rk.map_bot]
  exact Rk.mono_left ((Submodule.map_span_le ..).2 fun x k => Submodule.mem_iSup_of_mem ⟨x, k⟩ ⟨1, trivial, (mul_one _).trans (key x (Finset.mem_insert_of_mem k)).symm⟩)

theorem exists_numbers {v C e : ℝ} (pδ : 0 < δ) (pv : 0 < v) (pC : 0 < C) (pe : 0 < e) :
    ∃ θ > 0, θ < δ ∧ ∀ κ ≥ (1 : ℝ), ∃ n : ℕ, κ * C + κ * θ + n * (4 * θ) < n * e ∧ κ * θ + n * (4 * θ) ≤ κ * v * δ := by
  obtain ⟨m, pm, hm⟩ : ∃ m > 0, m * e = 2 * (C + 1) := ⟨2 * (C + 1) / e, by positivity, by field_simp⟩
  obtain ⟨θ, pθ, lt⟩ := exists_between (show 0 < min (min 1 (e / 8)) (min δ (δ * v / (4 * m + 5))) by positivity)
  rw [lt_min_iff, lt_min_iff, lt_min_iff, lt_div_iff₀ (c := 4 * m + 5) (by positivity)] at lt
  refine ⟨θ, pθ, lt.2.1, fun κ one => ?_⟩
  have pos : 0 < κ := by positivity
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, m * κ < n ∧ n ≤ m * κ + κ := ⟨⌊m * κ⌋₊ + 1, mod_cast Nat.lt_floor_add_one _, by push_cast; exact add_le_add (Nat.floor_le (by positivity)) one⟩
  exact ⟨n, by nlinarith only [mul_lt_mul_of_pos_right lo pe, mul_le_mul_of_nonneg_left lt.1.2.le n.cast_nonneg, lt.1.1, hm, pos],
    by nlinarith only [mul_lt_mul_of_pos_left lt.2.2 pos, hi, pθ]⟩

theorem rank_diag {F : Type} [OpField F] [Consts K F] (S T : Set F) {y z} (le : ideal K z ≤ ideal K y) :
    Rk (span 𝕂ᵐᵒᵖ (diag late '' S)) (span 𝕂ᵐᵒᵖ (diag late '' T) ⊔ ideal 𝕂 (diag late y)) ≤ Rk (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ T ⊔ ideal K z) := by
  have e (a : K) (x : F) : diag late (MulOpposite.op a • x) = MulOpposite.op (diag late a) • diag late x :=
    (map_mul (diag late) x _).trans (congrArg (diag late x * ·) (Grand.Variety.emb_mk fun _ => a).symm)
  have dvd (b : F) (k : y ∣ b) : diag late y ∣ diag late b := map_dvd _ k
  obtain ⟨f, eq⟩ : ∃ f : F →+ UltraPower F late, ⇑f = diag late := ⟨(diag late).toRingHom.toAddMonoidHom, rfl⟩
  obtain ⟨ψ, eq'⟩ : ∃ ψ : K →+* 𝕂, ⇑ψ = diag late := ⟨(diag late).toRingHom, rfl⟩
  rw [← eq] at e dvd ⊢; rw [← eq'] at e
  refine Grand.Variety.Rk_image_le ψ f e S fun _ h => ?_
  obtain ⟨a, m, b, k, rfl⟩ := Submodule.mem_sup.1 h
  rw [map_add]; exact Submodule.add_mem_sup (Grand.Variety.map_mem_span ψ f e m) (Grand.Variety.mem_ideal.2 (dvd b (le k)))

theorem exists_isKnot_with_good_entries {F α : Type} [OpField F] [Consts K F] [Serves K F] [Zero α] (φ : α → F) (zero : φ 0 = 0) (good : ℝ → K → Prop) (mono : Monotone good) {s y : F} {A B : Set α}
    (fA : A.Finite) (fB : B.Finite) {z c θ : ℝ} {n : ℕ} (pδ : 0 < δ) (pz : 0 ≤ z) (pc : 0 ≤ c) (pθ : 0 ≤ θ)
    (near : Rk (span Kᵐᵒᵖ ((s * ·) '' (φ '' A))) (span Kᵐᵒᵖ (φ '' B) ⊔ ideal K y) ≤ .ofReal z) (few : Rk (span Kᵐᵒᵖ (φ '' B)) (ideal K y) ≤ .ofReal c) (many : c + z + n * θ < n * ε)
    (rich : ∀ w, Rk (span Kᵐᵒᵖ (φ '' A)) (ideal K w) ≤ .ofReal (z + n * θ) → 1 - δ ≤ ‖w‖)
    (point : ∀ (ι : Type) [Fintype ι] (V : ι → F), (∀ i, ∃ a ∈ insert 0 A, ∃ b ∈ insert 0 B, s * φ a - φ b = V i) → ∀ η > 0, ∀ x, δ < ‖comb K V x‖ →
      ∃ E : _ → K, (∀ i, good η (E i)) ∧ ε ≤ ‖comb K E x‖ ∧ Rk ((ideal K y).comap (comb K V)) (comb K E).ker ≤ .ofReal θ) :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (a b : ι → α) (E : κ → ι → K), (∀ i, a i ∈ insert 0 A ∧ b i ∈ insert 0 B) ∧
      IsKnot (emb K F).toRingHom δ s (φ <| a ·) (φ <| b ·) E ∧ ∀ k i, good (δ / cost ι κ) (E k i) := by
  have := (fA.image φ).fintype; have := (fB.image φ).fintype
  have (i : φ '' A ⊕ φ '' B) : ∃ a b, (a ∈ insert 0 A ∧ b ∈ insert 0 B) ∧ φ a = Sum.elim Subtype.val (0 : φ '' B → F) i ∧ φ b = Sum.elim (0 : φ '' A → F) Subtype.val i := by
    obtain ⟨_, a, m, rfl⟩ | ⟨_, a, m, rfl⟩ := i
    exacts [⟨a, 0, by simp [m], rfl, zero⟩, ⟨0, a, by simp [m], zero, rfl⟩]
  choose a b mem ea eb using this
  have pos (ι κ) [Fintype ι] [Fintype κ] : (0 : ℝ) < cost ι κ := by unfold cost; positivity
  obtain ⟨P, card, all, knot⟩ := exists_knot _ pz pc pθ near few many rich
    (point _ _ (fun i => ⟨_, (mem i).1, _, (mem i).2, by rw [ea, eb]⟩) _ (div_pos pδ (pos (φ '' A ⊕ φ '' B) (Fin n))))
  exact ⟨_, P, inferInstance, inferInstance, a, b, (·.1), mem, by simpa only [ea, eb] using knot, fun k i =>
    mono (div_le_div_of_nonneg_left pδ.le (pos ..) (Nat.cast_le.2 (Nat.mul_le_mul_left _ (by simpa)))) _ (all k k.2 i)⟩

theorem exists_thick_knot {v C : ℝ} (pδ : 0 < δ) (pv : 0 < v) (pC : 0 < C) : ∃ θ > 0, ∀ (s : X.F) (A B : Set X.F) (κ : ℕ) (D w : ℚ), 0 < κ → 0 ≤ D + w → A.Finite → B.Finite →
    excess K κ (tens {s} A) (od '' B) < θ → Close K θ (κ * C) (od '' B) ∅ → 1 - δ / 2 ≤ excess K (κ * v) (od '' A) ∅ → IsNice D (ev (diag late s) : X.Lim) →
    (∀ a ∈ A, IsNice w (od (diag late a) : X.Lim)) → (∀ b ∈ B, IsNice (D + w) (od (diag late b) : X.Lim)) → ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (a b : ι → X.F) (E : κ → ι → _),
      (∀ i, a i ∈ insert 0 A ∧ b i ∈ insert 0 B) ∧ IsKnot (consts X.Lim).subtype δ (ev (diag late s)) (od <| diag late <| a ·) (od <| diag late <| b ·) E ∧
        ∀ k i, Decided even (E k i) (δ / cost ι κ) := by
  obtain ⟨θ, pθ, lt, numbers⟩ := exists_numbers (e := δ / 2 * 2⁻¹ ^ (d + 1)) (half_pos pδ) pv pC (by positivity)
  refine ⟨θ, pθ, fun s A B κ D w pκ pD fA fB near ⟨_, y₂, l₂, few⟩ rich ns nA nB => ?_⟩
  obtain ⟨n, many, cheap⟩ := numbers κ (Nat.one_le_cast.2 pκ)
  obtain ⟨y₁, r, pr, near, l₁⟩ := Grand.Variety.exists_of_excess_lt near
  obtain ⟨y, i₁, i₂, l⟩ := Grand.Variety.exists_ideal_sup K y₁ y₂
  replace near := (rank_diag _ _ i₁).trans near; replace few := (rank_diag _ _ i₂).trans few
  simp only [tens_single, image_image, map_mul, Grand.Variety.map_ev, Grand.Variety.map_oddEmbedding, image_empty, Submodule.span_empty, bot_sup_eq] at near few
  have nice {S : Set X.F} {D} (h : ∀ a ∈ S, IsNice D (od (diag late a) : X.Lim)) : ∀ a ∈ insert 0 S, IsNice D (od (diag late a) : X.Lim) :=
    forall_mem_insert.2 ⟨by simpa only [map_zero] using nice_zero, h⟩
  obtain ⟨ι, κ, _, _, a, b, E, mem, knot, good⟩ := exists_isKnot_with_good_entries («K» := 𝕂) (F := UltraPower X.F late) (fun a : X.F => od (diag late a)) (by simp only [map_zero])
    (fun η z => Decided even ((value X).symm z) η) (fun _ _ l _ => .mono l) (s := ev (diag late s)) fA fB pδ (by positivity) (by positivity) (by positivity)
    (by rw [image_image]; exact near.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith only [l₁, norm_nonneg y₁]) κ.cast_nonneg))) few many
    (fun z h => by
      linarith only [rich, excess_le_of_diag («K» := K) (y := z) (Λ := κ * v) (fA.image od) (by positivity) (half_pos pδ).le
        (by simpa only [image_image, Grand.Variety.map_oddEmbedding] using h.trans (ENNReal.ofReal_le_ofReal cheap))])
    fun ι _ V h η pη x big => by
      obtain ⟨E, good, lo, hi⟩ := exists_point (X := X) (V := V) pD (fun i => have ⟨a, m, b, k, e⟩ := h i; e ▸ (nice_add (nice_mul ns (nice nA a m)) (nice nB b k)).2) pθ pη (diag late y) x
      exact ⟨E, good, le_trans (mul_le_mul_of_nonneg_right (by linarith only [big, lt]) (by positivity)) lo,
        hi.trans (ENNReal.ofReal_le_ofReal (by rw [OpHom.rank_map]; linarith only [l, l₁, l₂, pr]))⟩
  exact ⟨ι, κ, _, _, a, b, _, mem, knot.map (.id _) (value X).symm.toRingHom fun _ => rfl, good⟩

theorem exists_decided (nice : ∀ D > 0, ∀ᶠ i in late, ∀ z ∈ X.tower.pad (fun _ => D) i, IsNice D (od (diag late z) : X.Lim)) {B : ℚ} (pB : 0 ≤ B) (pε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ ⦃D e : ℚ⦄ ⦃s : X.F⦄ ⦃q σ⦄, q ∈ (sections X.Lim).sec (D + e) → σ ∈ (sections X.Lim).sec e → IsUnit σ → IsNice D (ev (diag late s) : X.Lim) → D ∈ Icc 0 B → 0 ≤ e → (e : ℝ) ≤ η →
      ‖ev (diag late s) * od σ - q‖ ≤ η → ∀ᶠ μ in roomy X, μ.ν ≤ 1 → ∀ t ≤ B, t ≤ μ.τ →
        Decided ((even.trans even).trans even) (μ.π (t - (D + e)) t (moveHom (Layer.lift even) q)) ε := by
  obtain ⟨δ, pδ, rfl⟩ : ∃ δ > 0, 10 * δ = ε := ⟨ε / 10, by positivity, by ring⟩
  obtain ⟨w, w0, narrow⟩ : ∃ w > (0 : ℚ), ((w + w + w : ℚ) : ℝ) * d * B ^ (d - 1) ≤ δ := have := Rat.continuous_coe_real
    ((Continuous.tendsto (by fun_prop) _).eventually_le_const (by simpa)).exists_gt
  have pw : Pos fun _ : Unit => w := fun _ => w0
  have pv := X.tower.v_pos
  obtain ⟨θ, pθ, knot⟩ := exists_thick_knot (X := X) (C := X.tower.v * (B + w : ℝ) ^ d + 1) pδ (mul_pos pv (pw.monomial d)) (by positivity)
  obtain ⟨r, pr, thin⟩ := Metric.eventually_nhds_iff.1 (((show Continuous fun e : ℝ => X.tower.len (real fun _ => w) - X.tower.len (real (fun _ => w) - fun _ => e) by
    fun_prop).tendsto 0).eventually_le_const (u := θ / 6) (by simpa [← Pi.zero_def]))
  obtain ⟨η, pη, lt⟩ := exists_between (show 0 < min r (min δ (θ / 6)) by positivity)
  simp only [lt_min_iff] at lt
  refine ⟨η, pη, fun D e s q σ mq m u ns mD pe le near => ?_⟩
  have pD := add_pos_of_nonneg_of_pos mD.1 w0
  have pb : Pos ((fun _ : Unit => D) + fun _ => w) := fun _ => pD
  have quot : X.tower.IsQuot (real fun _ => D) (fun _ => e) (θ / 6) (ev (diag late s)) :=
    ⟨od σ, Image.move_mem odd m, q, (congrArg (q ∈ X.tower.𝒜 ·) (funext fun _ => Rat.cast_add D e)).mp mq, u.map od, near.trans lt.2.2.le⟩
  have exact {t} (p : Pos t) := (((X.tower.above_self.terms p).mono (N' := fun i => insert 0 (X.tower.pad t i)) fun _ => insert_subset (zero_mem _) subset_span).exact
    (fun _ => (X.tower.finite ..).insert 0) pw (p.add pw) pδ)
  obtain ⟨i, close, few, rich, nA, nB, ⟨σ₁, m₁, u₁, y₁, n₁, h₁⟩, σ₂, m₂, u₂, y₂, n₂, h₂⟩ := ((quot.eventually (t := fun _ => w) (by positivity)
    (thin (by rw [dist_zero_right, Real.norm_of_nonneg (mod_cast pe)]; exact le.trans_lt lt.1))).and <|
    (stable_close (isStable_odd_image (X.tower.stable pb) (X.tower.finite _)) (mul_pos pv (pb.monomial d)).le (lt_min pθ one_pos)).and <|
    (stable_lower (isStable_odd_image (X.tower.stable pw) (X.tower.finite _)) (mul_pos pv (pw.monomial d)) le_rfl (sub_lt_self 1 (half_pos pδ))).and <|
    (nice w w0).and <| (nice _ pD).and <| (exact pw).and (exact pb)).exists
  obtain ⟨ι, κ, _, _, a, b, E, mem, knot, letters⟩ := knot s _ _ _ D w (X.tower.κ_pos i) pD.le (X.tower.finite ..) (X.tower.finite ..) (close.trans_lt (by linarith only [pθ]))
    (few.weaken (min_le_left ..) (by
      have : (0 : ℝ) < D + w := mod_cast pD
      simp only [monomial, Finset.univ_unique, Finset.prod_singleton, Pi.add_apply]; push_cast; gcongr
      exacts [mD.2, min_le_right ..])) rich ns nA nB
  choose A mA dA using fun i => h₁ _ (mem i).1
  choose A' mA' dA' using fun i => h₂ _ (mem i).2
  rw [← norm_hom (moveHom (Layer.lift even)), map_sub, map_mul, lift_ev, moveHom_lift_oddEmbedding] at near
  refine (knot.eventually (P := ⊤) (P' := ⊤) (by positivity) letters m (Image.move_mem _ mq) (near.trans lt.2.1.le) w0.le ⟨w0.le, σ₁, m₁, u₁, A, fun i => ⟨mA i, trivial⟩, y₁, n₁, dA⟩
    ⟨w0.le, σ₂, m₂, u₂, A', fun i => ⟨mA' i, trivial⟩, y₂, n₂, dA'⟩).mono fun μ h small t low top => (h _ t (sub_sub_cancel ..) (by linarith only [mD.1, pe, top]) top).mono ?_
  rw [mul_div_cancel₀ _ (by unfold cost; positivity)]
  nlinarith only [(bulk_sub_le μ (u := t - (D + e)) (w := w + w + w) (by positivity) pB (by linarith only [mD.1, pe, low])).trans ((mul_le_of_le_one_left (by positivity) small).trans narrow),
    bulk_le_one μ top, bulk_le_one μ (show t - (D + e) - (w + w + w) ≤ _ by linarith only [mD.1, pe, top, w0]), pδ]

end FormsAsCovers.Summit.Robustness.Second.Stencils
