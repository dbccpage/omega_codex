import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SectionLimits

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open Submodule (span subset_span span_le)
open scoped ENNReal

variable {K F σ ι ι' : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] [Fintype ι] [Fintype ι'] {d : ℕ} [NeZero d] (X : Tower K F late σ d) {t : σ → ℝ} {r : ℝ}

local notation "R" => UltraPower F late

theorem Close.excess_le {A B : Set F} {δ μ : ℝ} (h : Close K δ r A B) (p : 0 < μ) : excess K μ A B ≤ r / μ + δ :=
  let ⟨z, _, n, l⟩ := h; (Variety.excess_le (r := r / μ) (by positivity) (by rwa [mul_div_cancel₀ _ p.ne'])).trans (add_le_add le_rfl n)

omit [NeZero d] in
theorem len_pos (p : Pos t) : 0 < X.len t := X.len_of_pos p ▸ mul_pos X.v_pos (Finset.prod_pos fun j _ => pow_pos (p j) d)

theorem le_Rk_image {s : ι → ℕ → F} {t : ι → σ → ℝ} {v c : ℝ} (p : 0 < v)
    (h : ∀ ε > 0, ∀ᶠ n in late, ∀ᶠ i in late, c - ε ≤ excess K (X.κ i * v) (X.row (s · n) (fun j => approx (t j) n) i) ∅) :
    .ofReal (c * v) ≤ Rk (X.image (fun j => .mk late (s j)) t) ⊥ := by
  refine ENNReal.ofReal_le_of_le_toReal (le_of_forall_pos_le_add fun ε q => ?_)
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt q (2 * v + 1)
  have := (X.Rk_le_iff (s := s) (s' := Empty.elim) (t := t) (t' := 0) ENNReal.toReal_nonneg).1
    ((Rk.anti_right bot_le).trans (ENNReal.ofReal_toReal (Rk_ne_top (X.fg_image ..) _)).ge) δ pδ
  obtain ⟨n, x, y⟩ := (this.and (h δ pδ)).exists
  obtain ⟨i, x, y⟩ := (x.and y).exists
  have pκ : (0 : ℝ) < X.κ i := Nat.cast_pos.2 (X.κ_pos i)
  rw [Tower.row.eq_1 (ι := Empty), iUnion_of_empty] at x
  have := y.trans (Close.excess_le x (mul_pos pκ p))
  rw [mul_div_mul_left _ _ pκ.ne', ← sub_le_iff_le_add, le_div_iff₀ p] at this
  linarith

section
variable [Serves K F]

theorem le_Rk_im (s : R) (p : Pos t) : .ofReal (‖s‖ * X.len t) ≤ Rk (X.im s t) ⊥ := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  have z := len_pos X p
  have lim := ((UltraPower.tendsto_rank late s).comp tendsto_fst_pairFilter).mul (X.stable_real t _ z)
  rw [div_self z.ne', min_self, mul_one] at lim
  rw [← X.image_unit]
  refine le_Rk_image X z fun ε q => (eventually_pair_iff_eventually_eventually.1 (lim.eventually_const_le (sub_lt_self _ q))).mono fun n h => h.mono fun i l => l.trans ?_
  have := excess_image_oddEmbedding (K := K) (Λ := X.κ i * X.len t) (X.finite (approx t n) i) finite_empty
  rw [image_empty] at this
  simpa only [Tower.row, iUnion_const, this, comp_apply] using le_excess_single (X.finite ..) (mul_pos (Nat.cast_pos.2 (X.κ_pos i)) z) (s n)

theorem exists_narrow {g : ι → R} {D : ι → σ → ℝ} {x : R} (p : Pos t) (pr : 0 ≤ r) (l : Rk (X.im x t) (X.image g D) ≤ .ofReal (r * X.len t)) :
    ∃ τ, (τ ∈ X.𝒜 t ∧ X.IsSample τ) ∧ 1 - r ≤ ‖τ‖ ∧ ∃ c : ι → R, (∀ j, c j ∈ X.𝒜 (D j) ∧ X.IsSample (c j)) ∧ x * τ = ∑ j, g j * c j := by
  have sat : Saturated (X.image g D) := by simpa only [sup_bot_eq] using Saturated.sup_of_field Ambient.saturated_bot (X.fg_image g D)
  obtain ⟨Z, e⟩ := Saturated.fg_inf (sat.comap (X.act x)) (X.fg_Γ t)
  rw [Tower.im, Rk.map_left, ← Rk.self_inf, ← e] at l
  have this (ξ : Z) : ∃ η : ι → X.AmbientFunctions, (∀ j, η j ∈ X.Γ (D j)) ∧ ∑ j, g j • η j = x • ξ.1 := by
    obtain ⟨μ, e⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) (fun j => X.im (g j) (D j)) (x • ξ.1)).1
      (by simp only [Finset.mem_univ, iSup_true]; exact (e.le (subset_span ξ.2)).2)
    choose η m k using fun j => (μ j).2
    exact ⟨η, m, e ▸ Finset.sum_congr rfl fun j _ => k j⟩
  choose η m k using this
  obtain ⟨b, sample, m, e, rank⟩ := X.exists_samples (β := Unit) (D := (Option.elim · t D)) (g := fun _ => (Option.elim · (-x) g)) (p := (Option.elim · 1 0)) (r := 1 - r)
    (ξ := fun ξ : Z => (Option.elim · ξ.1 (η ξ))) (fun ξ => Option.forall.2 ⟨(e.le (subset_span ξ.2)).1, m ξ⟩) (by simp [Fintype.sum_option, k]) fun w inside ε q => by
      replace l := (Rk.anti_right (span_le.2 fun ξ m => show ξ ∈ X.inside w by simpa [Fintype.sum_option] using inside ⟨ξ, m⟩)).trans l
      have z := len_pos X p
      have s := X.stable_real t
      generalize X.len t = v at z s l
      filter_upwards [Ambient.eventually_cut_le (r := v * (r + ε / 2)) (fun _ => (X.finite ..).image _) s.dimLe z
        (l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith))), stable_lower s z le_rfl (sub_lt_self 1 (half_pos q))] with i a b
      set c := lmul K (cut K F (X.κ i.2))
      have e Λ T : excess K Λ (c '' (ideal K (w i)).comap c) T ≤ ‖w i‖ := excess_le_norm (image_subset_iff.2 fun _ m => Submodule.mem_sup_right m)
      grw [excess_le_cut (X.κ_pos i.2) ((X.finite ..).image _) (by simp), excess_triangle _ (c '' (ideal K (w i)).comap c), e] at b
      rw [mul_comm _ v, mul_assoc, mul_le_mul_iff_right₀ z, mul_comm v] at a
      linarith
  exact ⟨b none, ⟨m none, sample _⟩, by simpa [Fintype.sum_option] using rank, (b ·), fun j => ⟨m j, sample _⟩,
    by simpa [Fintype.sum_option, neg_add_eq_zero] using e⟩

end

def latest : Ultrafilter (ℕ × ℕ × ℕ) := late.bind fun N => iteratedPairUltrafilter.map (N, ·)

theorem eventually_latest {p : ℕ × ℕ × ℕ → Prop} : (∀ᶠ q in latest, p q) ↔ ∀ᶠ N in late, ∀ᶠ q in iteratedPairUltrafilter, p (N, q) := .rfl
theorem tendsto_latest : Tendsto (·.2.1) (latest : Filter (ℕ × ℕ × ℕ)) late := fun _ m => eventually_latest.2 (.of_forall fun _ => tendsto_fst_pairFilter m)
instance : GaussianFoundations.Unbounded (latest : Filter (ℕ × ℕ × ℕ)) := .of_tendsto tendsto_latest

instance {κ} : Module R (Ambient K F latest κ) := .compHom _ ((UltraPower.reindex (F := F) _ tendsto_latest).toRingHom.comp ev)
instance {κ} : SMulCommClass R (UltraPower K latest)ᵐᵒᵖ (Ambient K F latest κ) := ⟨fun s => smul_comm (UltraPower.reindex _ tendsto_latest (ev s))⟩

variable (u : ℕ → ℕ)

abbrev Far : Type := Ambient K F latest fun q => X.κ q.2.2 * u q.1

def far (s : ℕ → ℕ → F) (t : ℕ → σ → ℝ) : Submodule (UltraPower K latest)ᵐᵒᵖ (Far X u) := Ambient.of K _ _ fun q => tens {s q.1 q.2.1} (X.pad (approx (t q.1) q.2.1) q.2.2)

omit [NeZero d] in
theorem map_of {κ} (s : ℕ × ℕ × ℕ → F) (A) :
    (Ambient.of K latest κ A).map (DistribSMul.toLinearMap _ _ (UltraPower.mk latest s)) = Ambient.of K latest κ fun q => (s q * ·) '' A q := by
  have e (s : F) (A : Set F) : span Kᵐᵒᵖ (ev '' ((s * ·) '' A)) = (span Kᵐᵒᵖ (ev '' A)).map (lmul K (ev s)) := by simp [Submodule.map_span, image_image]
  simp only [Ambient.of, e]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩; exact ⟨_, fun q => Submodule.mem_map_of_mem (m q), (Ambient.mk_smul s z).symm⟩
  · rintro _ ⟨w, m, rfl⟩; choose z m e using m; exact ⟨_, ⟨z, m, rfl⟩, (Ambient.mk_smul s z).trans (congrArg _ (funext e))⟩

omit [NeZero d] in
theorem map_far (f : ℕ → F) (s t) : (far X u s t).map (DistribSMul.toLinearMap _ _ (UltraPower.mk late f)) = far X u (f * s ·) t := by
  have : DistribSMul.toLinearMap (UltraPower K latest)ᵐᵒᵖ (Far X u) (UltraPower.mk late f) = DistribSMul.toLinearMap _ _ (UltraPower.mk latest fun q => ev (f q.2.1)) :=
    LinearMap.ext fun ξ => show UltraPower.reindex _ tendsto_latest (ev (UltraPower.mk late f)) • ξ = _ by rw [ev_mk, UltraPower.reindex_mk]; rfl
  rw [this, far, map_of]; simp only [far, tens_eq, image2_singleton_left, image_image, Pi.mul_apply, map_mul, mul_assoc]

variable {u} (pos : ∀ N, 0 < u N)
include pos

theorem Rk_far {s : ℕ → ℕ → F} {t} {v : ℝ} (unit : ∀ N, IsUnit (UltraPower.mk late (s N))) (len : ∀ N, X.len (t N) = u N * v) : Rk (far X u s t) ⊥ = .ofReal v := by
  have : IsUnit (UltraPower.mk latest fun q => ev (s q.1 q.2.1)) := isUnit_iff_rank.2 <| tendsto_nhds_unique (UltraPower.tendsto_rank ..) fun V m =>
    eventually_latest.2 <| .of_forall fun N => by
      simpa using tendsto_fst_pairFilter.eventually ((UltraPower.tendsto_rank late (s N)).eventually_mem (isUnit_iff_rank.1 (unit N) ▸ m))
  have e := Rk.map_eq (f := DistribSMul.toLinearMap (UltraPower K latest)ᵐᵒᵖ (Far X u) _) (this.smul_bijective (β := Far X u)).1
    (Ambient.of K _ _ fun q => od '' X.pad (approx (t q.1) q.2.1) q.2.2) ⊥
  rw [map_of, Submodule.map_bot, IsStable.Rk_of (U := latest) (κ := fun q => X.κ q.2.2 * u q.1)
    (A := fun q => od '' X.pad (approx (t q.1) q.2.1) q.2.2) (v := v) _ (fun _ => mul_pos (X.κ_pos _) (pos _))
    fun _ => (X.finite ..).image _] at e
  · simpa only [far, tens_eq, image2_singleton_left, image_image] using e
  refine fun Λ p V m => eventually_latest.2 <| .of_forall fun N => ?_
  have q : (0 : ℝ) < u N := Nat.cast_pos.2 (pos N)
  have := X.stable_real (t N) _ (mul_pos q p)
  rw [len, mul_div_mul_left _ _ q.ne'] at this
  exact (this.eventually_mem m).mono fun _ m => by simpa only [Nat.cast_mul, mul_assoc, mem_preimage] using m

theorem Rk_far_le {s : ι → ℕ → ℕ → F} {s' : ι' → ℕ → ℕ → F} {t : ι → ℕ → σ → ℝ} {t' : ι' → ℕ → σ → ℝ} (z : 0 ≤ r)
    (h : ∀ᶠ N in late, Rk (X.image (fun j => .mk late (s j N)) (t · N)) (X.image (fun j => .mk late (s' j N)) (t' · N)) ≤ .ofReal (r * u N)) :
    Rk (⨆ j, far X u (s j) (t j)) (⨆ j, far X u (s' j) (t' j)) ≤ .ofReal r := by
  classical
  have sup {ι : Type} [Fintype ι] (s : ι → _) (t : ι → _) : ⨆ j, far X u (s j) (t j) = Ambient.of K _ _ fun q => X.row (s · q.1 q.2.1) (fun j => approx (t j q.1) q.2.1) q.2.2 := by
    have this (S : Finset ι) : ⨆ j ∈ S, far X u (s j) (t j) = Ambient.of K _ _ fun q => ⋃ j ∈ S, tens {s j q.1 q.2.1} (X.pad (approx (t j q.1) q.2.1) q.2.2) := by
      induction S using Finset.induction with
      | empty => simp only [Finset.notMem_empty, iSup_false, iSup_bot, iUnion_false, iUnion_empty, Ambient.of_empty]
      | insert j t _ i => rw [Finset.iSup_insert, i]; simp only [far, Finset.set_biUnion_insert, Ambient.of, image_union, Submodule.span_union, Ambient.lim_sup]
    simpa only [Finset.mem_univ, iSup_true, iUnion_true, Tower.row] using this .univ
  rw [sup, sup]
  refine Ambient.Rk_of_le (.of_near z fun ε p => eventually_latest.2 (h.mono fun N l => eventually_pair_iff_eventually_eventually.2 (((X.Rk_le_iff (by positivity)).1 l ε p).mono fun n h =>
    h.mono fun i ⟨_, y, a, b⟩ => ⟨y, a, b.trans (ENNReal.ofReal_le_ofReal ?_)⟩)))
  push_cast; rw [mul_assoc]; gcongr; nlinarith [show (1 : ℝ) ≤ u N from Nat.one_le_cast.2 (pos N)]

end FormsAsCovers.Blur.Diagonal
