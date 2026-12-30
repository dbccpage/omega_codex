import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Uniqueness
import Gln.GaussianModel.AllRanks.Variety.SolvingEquations

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K F ι ι' σ : Type} [OpField K] [OpField F] [Consts K F] {a t : σ → ℝ} {r ε : ℝ} {d : ℕ} {s s' : UltraPower F late}

theorem exists_approx : ∃ f : ℝ →ₗ[ℚ] ℕ → ℚ, f 1 = 1 ∧ ∀ t, Tendsto (fun n => (f t n : ℝ)) atTop (𝓝 t) := by
  let S : Submodule ℚ ((ℕ → ℚ) × ℝ) := {
    carrier := {p | Tendsto (fun n => (p.1 n : ℝ)) atTop (𝓝 p.2)}
    zero_mem' := by simp
    add_mem' h k := by simpa using Tendsto.add h k
    smul_mem' c _ h := by simpa [Rat.smul_def] using Tendsto.const_mul (c : ℝ) h }
  obtain ⟨g, e⟩ := (LinearMap.snd ℚ _ _ ∘ₗ S.subtype).exists_rightInverse_of_surjective <| LinearMap.range_eq_top.2 fun t =>
    let ⟨u, _, _, h⟩ := Real.exists_seq_rat_strictMono_tendsto t; ⟨⟨(u, t), h⟩, rfl⟩
  have lim (t) : Tendsto (fun n => ((g t).1.1 n : ℝ)) atTop (𝓝 t) := (g t).2.mono_right (congrArg 𝓝 (LinearMap.congr_fun e t)).le
  obtain ⟨f, one⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  exact ⟨LinearMap.fst ℚ _ _ ∘ₗ S.subtype ∘ₗ g + f.smulRight (1 - (g 1).1.1), by simp [one], fun t => by
    simpa using (lim t).add (((lim 1).const_sub 1).const_mul (f t : ℝ))⟩

def real (t : σ → ℚ) (j : σ) : ℝ := t j
def approx (t : σ → ℝ) (n : ℕ) (j : σ) : ℚ := exists_approx.choose (t j) n
@[simp] theorem approx_add (a t : σ → ℝ) (n) : approx (a + t) n = approx a n + approx t n := by ext; simp [approx]
@[simp] theorem approx_smul (c : ℚ) (t : σ → ℝ) (n) : approx (c • t) n = c • approx t n := by ext; simp [approx]
@[simp] theorem approx_rat (q : σ → ℚ) (n) : approx (real q) n = q := by ext; rw [approx, real, ← Rat.smul_one_eq_cast, map_smul, exists_approx.choose_spec.1]; simp
theorem tendsto_approx (t : σ → ℝ) : Tendsto (fun n => real (approx t n)) late (𝓝 t) :=
  tendsto_pi_nhds.2 fun j => (exists_approx.choose_spec.2 (t j)).mono_left Nat.hyperfilter_le_atTop
variable [Fintype σ]
theorem approx_pos (p : Pos t) : ∀ᶠ n in late, Pos (approx t n) := eventually_all.2 fun j => (((tendsto_approx t).apply_nhds j).eventually_const_lt (p j)).mono fun _ => Rat.cast_pos.1
theorem approx_nonneg (p : 0 ≤ t) : ∀ᶠ n in late, 0 ≤ approx t n := eventually_all.2 fun j => (p j).eq_or_lt.elim (fun e => by simp [approx, ← e]) fun p =>
  (((tendsto_approx t).apply_nhds j).eventually_const_le p).mono fun _ => Rat.cast_nonneg.1
theorem isOpen_pos : IsOpen {t : σ → ℝ | Pos t} := isOpen_iff_eventually.2 fun t p => eventually_all.2 fun j => ((continuous_apply j).tendsto t).eventually_const_lt (p j)

theorem exists_below {P : (σ → ℝ) → Prop} (h : ∀ᶠ a in 𝓝 t, P a) : ∃ a, P (real a) ∧ Pos (t - real a) := by
  obtain ⟨δ, p, h⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := Ioi 0)
    ((Continuous.tendsto' (f := fun (δ : ℝ) j => t j - δ) (by fun_prop) 0 t (by simp)).eventually h.eventually_nhds))).exists
  exact (DenseRange.piMap fun _ : σ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds <|
    Eventually.and h ((isOpen_pos.preimage (continuous_sub_left t)).eventually_mem fun j => by simpa using p)

theorem mk_congr {s s' : ℕ → F} (h : ∀ᶠ n in late, s n = s' n) : UltraPower.mk late s = .mk late s' :=
  (UltraPower.mk_eq_mk _).2 (tendsto_nhds_of_eventually_eq (h.mono fun n e => by simp [e]))
theorem isScalar_mk {c : ℕ → F} (h : ∀ᶠ n in late, IsScalar (c n)) : IsScalar (UltraPower.mk late c) :=
  ⟨isUnit_iff_rank.2 (tendsto_nhds_unique (UltraPower.tendsto_rank late c) (tendsto_nhds_of_eventually_eq (h.mono fun _ h => isUnit_iff_rank.1 h.1))),
    fun g => (UltraPower.smul_mk ..).trans (mk_congr (h.mono fun _ h => h.2 g))⟩

namespace Tower
variable (X : Tower K F late σ d)
abbrev AmbientFunctions : Type := Ambient K F iteratedPairUltrafilter (X.κ ·.2)
def Γ (t : σ → ℝ) : Submodule (Values K)ᵐᵒᵖ X.AmbientFunctions := Ambient.of K _ _ fun q => od '' X.pad (approx t q.1) q.2
abbrev act (s : UltraPower F late) : X.AmbientFunctions →ₗ[(Values K)ᵐᵒᵖ] X.AmbientFunctions := DistribSMul.toLinearMap _ _ s
def im (s : UltraPower F late) (t : σ → ℝ) : Submodule (Values K)ᵐᵒᵖ X.AmbientFunctions := (X.Γ t).map (X.act s)
def image (s : ι → UltraPower F late) (t : ι → σ → ℝ) : Submodule (Values K)ᵐᵒᵖ X.AmbientFunctions := ⨆ j, X.im (s j) (t j)
def len (t : σ → ℝ) : ℝ := X.v * ∏ j, max (t j) 0 ^ d
def 𝒜 (a : σ → ℝ) : AddSubgroup (UltraPower F late) where
  carrier := {s | ∀ t, ∀ ξ ∈ X.Γ t, s • ξ ∈ X.Γ (a + t)}
  zero_mem' := by simp
  add_mem' {s t} h k D' ξ m := add_smul s t ξ ▸ add_mem (h D' ξ m) (k D' ξ m)
  neg_mem' := by simp

theorem mem_𝒜 : s ∈ X.𝒜 a ↔ ∀ t, X.im s t ≤ X.Γ (a + t) := forall_congr' fun t => (Submodule.map_le_iff_le_comap (f := X.act s) (p := X.Γ t) (q := X.Γ (a + t))).symm
theorem mul_mem (h : s ∈ X.𝒜 a) (k : s' ∈ X.𝒜 t) : s * s' ∈ X.𝒜 (a + t) := fun _ ξ m => by rw [mul_smul, add_assoc]; exact h _ _ (k _ ξ m)
theorem im_mul (s s' t) : X.im (s * s') t = (X.im s' t).map (X.act s) := by rw [im, im, ← Submodule.map_comp]; congr 1; exact LinearMap.ext (mul_smul s s')
@[simp] theorem im_one (t) : X.im 1 t = X.Γ t := by ext; simp [im]
@[simp] theorem image_unit (s t) : X.image (fun _ : Unit => s) (fun _ => t) = X.im s t := iSup_const
theorem len_nonneg (t) : 0 ≤ X.len t := mul_nonneg X.v_pos.le (by positivity)
@[fun_prop] theorem continuous_len : Continuous X.len := by unfold len; fun_prop
theorem saturated_Γ (t) : Saturated (X.Γ t) := Ambient.saturated_lim _
theorem Rk_map (u : IsUnit s) (Z) : Rk (Z.map (X.act s)) ⊥ = Rk Z (⊥ : Submodule (Values K)ᵐᵒᵖ X.AmbientFunctions) := by
  rw [Rk.map_bot, LinearMap.ker_eq_bot.2 fun _ _ => u.smul_left_cancel.1]

theorem mk_smul (s : ℕ → F) (z) : UltraPower.mk late s • (Ambient.mk K _ _ z : X.AmbientFunctions) = Ambient.mk K _ _ fun q => ev (ev (s q.1)) * z q :=
  show UltraPower.reindex _ tendsto_fst_pairFilter (ev (UltraPower.mk late s)) • (_ : X.AmbientFunctions) = _ by rw [ev_mk, UltraPower.reindex_mk, Ambient.mk_smul]

theorem im_mk (s : ℕ → F) (t) : X.im (.mk late s) t = Ambient.of K _ _ fun q => tens {s q.1} (X.pad (approx t q.1) q.2) := by
  have e (s : F) (A) : span Kᵐᵒᵖ (ev '' tens {s} A) = (span Kᵐᵒᵖ (ev '' (od '' A))).map (lmul K (ev (ev s))) := by simp [Submodule.map_span, tens_eq, image_image]
  simp only [im, Γ, Ambient.of, e]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩; exact ⟨_, fun q => Submodule.mem_map_of_mem (m q), (X.mk_smul s z).symm⟩
  · rintro _ ⟨w, m, rfl⟩; choose z m e using m; exact ⟨_, ⟨z, m, rfl⟩, (X.mk_smul s z).trans (congrArg _ (funext e))⟩

theorem mk_im_le {s : ℕ → F} {t'} (h : ∀ ε > 0, ∀ᶠ n in late, ∀ᶠ i in late, excess K (X.κ i) (tens {s n} (X.pad (approx t n) i)) (od '' X.pad (approx t' n) i) ≤ ε) :
    X.im (.mk late s) t ≤ X.Γ t' := (X.im_mk s t).trans_le (Ambient.of_le_of fun ε p => eventually_pair_iff_eventually_eventually.2 (h ε p))

theorem const_mem (c : UltraPower K late) : emb _ (UltraPower F late) c ∈ X.𝒜 0 := X.mem_𝒜.2 fun t => by
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
  rw [emb_mk, zero_add]
  refine X.mk_im_le fun ε p => .of_forall fun n => .of_forall fun i => (excess_eq_zero (tens_subset.2 ?_)).trans_le p.le
  rintro _ rfl s m
  rw [(commute_evenEmbedding_oddEmbedding ..).eq, ← map_ev]; exact Submodule.smul_mem _ (MulOpposite.op (ev (c n))) (subset_span ⟨s, m, rfl⟩)

variable [Fintype ι] [Fintype ι']
theorem image_mk (s : ι → ℕ → F) (t) : X.image (fun j => .mk late (s j)) t = Ambient.of K _ _ fun q => X.row (s · q.1) (fun j => approx (t j) q.1) q.2 := by
  classical
  have (S : Finset ι) : ⨆ j ∈ S, X.im (.mk late (s j)) (t j) = Ambient.of K _ _ fun q => ⋃ j ∈ S, tens {s j q.1} (X.pad (approx (t j) q.1) q.2) := by
    induction S using Finset.induction with
    | empty => simp only [Finset.notMem_empty, iSup_false, iSup_bot, iUnion_false, iUnion_empty, Ambient.of_empty]
    | insert j t _ i =>
      rw [Finset.iSup_insert, i, X.im_mk]
      simp only [Finset.set_biUnion_insert, Ambient.of, image_union, Submodule.span_union, Ambient.lim_sup]
  simpa only [Finset.mem_univ, iSup_true, iUnion_true, image, row] using this .univ

theorem len_of_pos (p : Pos t) : X.len t = X.v * ∏ j, t j ^ d := by simp only [len, max_eq_left (p _).le]
theorem len_real {t : σ → ℚ} (p : Pos t) : X.len (real t) = X.v * monomial d t := X.len_of_pos fun j => Rat.cast_pos.2 (p j)
variable [NeZero d]
theorem len_eq_zero (z : ¬Pos t) : X.len t = 0 :=
  let ⟨j, z⟩ := not_forall.1 z; mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [not_lt.1 z, NeZero.ne d]))
theorem stable_real (t : σ → ℝ) : IsStable K iteratedPairUltrafilter (X.κ ·.2) (fun q => od '' X.pad (approx t q.1) q.2) (X.len t) := by
  have s (t) : IsStable K late X.κ (X.pad t) (X.len (real t)) := by
    obtain z | z := em' (Pos t)
    · intro Λ _; simp [X.empty z, X.len_eq_zero (t := real t) fun p => z fun j => Rat.cast_pos.1 (p j), excess_eq_zero]
    · exact X.len_real z ▸ X.stable z
  refine isStable_odd_image (fun Λ p V m => eventually_pair_iff_eventually_eventually.2 ?_) fun _ => X.finite ..
  have c : Continuous fun t => min 1 (X.len t / Λ) := by fun_prop
  exact (((c.tendsto t).comp (tendsto_approx t)).eventually (eventually_mem_nhds_iff.2 m)).mono fun n m => s (approx t n) Λ p m

theorem Rk_Γ (t) : Rk (X.Γ t) ⊥ = .ofReal (X.len t) := (X.stable_real t).Rk_of (fun _ => X.κ_pos _) fun _ => (X.finite ..).image _
theorem fg_Γ (t) : (X.Γ t).FG := Ambient.fg_of (fun _ => (X.finite ..).image _) (X.stable_real t).dimLe
theorem fg_image (s : ι → _) (t) : (X.image s t).FG := Submodule.fg_iSup _ fun _ => (X.fg_Γ _).map _
theorem Γ_eq_bot (z : ¬Pos t) : X.Γ t = ⊥ := le_bot_iff.1 (Ambient.saturated_bot (by simp [Rk_Γ, X.len_eq_zero z]))

theorem exists_dimLe (s : ι → ℕ → F) (t : ι → σ → ℝ) : ∃ r, DimLe K iteratedPairUltrafilter (X.κ ·.2) (fun q => X.row (s · q.1) (fun j => approx (t j) q.1) q.2) (fun _ => ∅) r := by
  refine ⟨∑ j, (X.len (t j) + 1), fun Λ p ε e => (eventually_all.2 fun j => (X.stable_real (t j)).dimLe Λ p 1 one_pos).mono fun q l => le_add_of_le_of_nonneg ?_ e.le⟩
  dsimp only [row]; grw [excess_iUnion, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => le_trans (mul_le_mul_of_nonneg_left ?_ p.le) (l j)
  simpa [tens_eq, image_image] using excess_lmul (K := K) (ev (s j q.1)) (od '' X.pad (approx (t j) q.1) q.2) ∅

theorem Rk_le_iff {s : ι → ℕ → F} {s' : ι' → ℕ → F} {t t'} (z : 0 ≤ r) : Rk (X.image (fun j => .mk late (s j)) t) (X.image (fun j => .mk late (s' j)) t') ≤ .ofReal r ↔
    ∀ ε > 0, ∀ᶠ n in late, ∀ᶠ i in late, Close K ε (X.κ i * (r + ε)) (X.row (s · n) (fun j => approx (t j) n) i) (X.row (s' · n) (fun j => approx (t' j) n) i) := by
  rw [image_mk, image_mk]
  exact ⟨fun l ε p => eventually_pair_iff_eventually_eventually.1 <| ((Ambient.dimLe_of_Rk (fun _ => X.κ_pos _) (fun _ => finite_row ..) (fun _ => finite_row ..) (X.exists_dimLe s t).choose_spec z l).near p).mono
    fun q h => (⟨by positivity, h⟩ : Close K ε (X.κ q.2 * (r + ε)) _ _), fun h => Ambient.Rk_of_le (.of_near z fun ε p => eventually_pair_iff_eventually_eventually.2 ((h ε p).mono fun _ h => h.mono fun _ => And.right))⟩

theorem scalar_mem {c : ℕ → F} (h : ∀ᶠ n in late, c n ∈ X.scalars (approx a n)) : UltraPower.mk late c ∈ X.𝒜 a := X.mem_𝒜.2 fun t => by
  obtain z | z := em' (Pos t)
  · simp [im, X.Γ_eq_bot z]
  refine X.mk_im_le fun ε q => ?_
  filter_upwards [h, approx_pos z] with n h z
  refine (X.smul z h).mono fun i l => (excess_eq_zero (tens_subset.2 ?_)).trans_le q.le
  rintro _ rfl s m
  exact subset_span ⟨c n * s, by simpa using l ⟨s, m, rfl⟩, by rw [map_mul, (X.scalar h).odd_eq_self, (X.scalar h).ev_eq]⟩

theorem le_of_products {e : σ → ℚ} (p : Pos e) (l : Pos (t - real e)) {Z} (sat : Saturated Z) (h : ∀ θ ∈ X.𝒜 (t - real e), IsScalar θ →
    (∃ (a : σ → ℚ) (s : ℕ → F), ∃ c ∈ X.scalars (a - e), Pos (a - e) ∧ Pos (t - real a) ∧ (∀ᶠ n in late, s n ∈ X.scalars (approx (t - real a) n)) ∧ .mk late s * .mk late (fun _ => c) = θ) →
      X.im θ (real e) ≤ Z) : X.Γ t ≤ Z := by
  have fin : Rk (X.Γ t ⊓ Z) ⊥ ≠ ∞ := ne_top_of_le_ne_top (Rk_ne_top (X.fg_Γ t) ⊥) (Rk.mono_left inf_le_left)
  refine inf_eq_left.1 (((X.saturated_Γ t).inf sat).eq_of_le inf_le_left bot_le ?_ fin)
  rw [Rk_Γ, ENNReal.ofReal_le_iff_le_toReal fin]
  refine le_of_forall_gt_imp_ge_of_dense fun u lt => not_lt.1 fun big => ?_
  have u0 := ENNReal.toReal_nonneg.trans_lt lt
  obtain ⟨a, ⟨big, ea⟩, lt'⟩ := exists_below (((X.continuous_len.tendsto t).eventually_const_lt big).and ((isOpen_pos.preimage (continuous_sub_right (real e))).eventually_mem l))
  have a0 : Pos (a - e) := fun j => by simpa [real] using ea j
  obtain ⟨C, sub, f, lo⟩ := X.generate a0 p u0 (by rwa [← X.len_real (a0.add p), sub_add_cancel])
  have := f.fintype
  obtain ⟨θ, m⟩ := ((approx_pos lt').mono fun _ p => X.nonempty p).choice
  have s := isScalar_mk (m.mono fun _ => X.scalar)
  have le : Rk (X.image (fun c : C => .mk late fun _ => c.1) fun _ => real e) ⊥ ≤ .ofReal (Rk (X.Γ t ⊓ Z) ⊥).toReal := by
    rw [ENNReal.ofReal_toReal fin, ← X.Rk_map s.1, image, Submodule.map_iSup]
    refine Rk.mono_left (iSup_le fun c => ?_)
    have i : UltraPower.mk late θ * .mk late (fun _ => c.1) ∈ X.𝒜 (t - real e) := by
      convert X.mul_mem (X.scalar_mem m) (X.scalar_mem (c := fun _ => c.1) (a := real (a - e)) (.of_forall fun n => (approx_rat (a - e) n).symm ▸ sub c.2)) using 2
      ext; simp [real]
    rw [← im_mul]; exact le_inf (by simpa using X.mem_𝒜.1 i (real e)) (h _ i (s.mul (isScalar_mk (.of_forall fun _ => X.scalar (sub c.2)))) ⟨a, θ, c, sub c.2, a0, lt', m, rfl⟩)
  rw [image_mk] at le
  nth_rw 1 [← Ambient.of_empty] at le
  obtain ⟨w, w1, w2⟩ := exists_between lt
  obtain ⟨w', w3, w4⟩ := exists_between w2
  obtain ⟨q, up, low⟩ := ((Ambient.dimLe_of_Rk (fun _ => X.κ_pos _) (fun _ => finite_row ..) (by simp) (X.exists_dimLe (fun (c : C) _ => c.1) fun _ => real e).choose_spec
    ENNReal.toReal_nonneg le u u0 _ (sub_pos.2 w1)).and (tendsto_snd_pairFilter.eventually (lo _ ((div_lt_one u0).2 w4)))).exists
  rw [div_le_iff₀' u0, ← excess_image_oddEmbedding (f.mul (X.finite ..)) finite_empty, image_empty] at low
  rw [add_sub_cancel] at up
  refine w3.not_ge (low.trans (le_trans (mul_le_mul_of_nonneg_left (excess_mono le_rfl ?_ subset_rfl) u0.le) up))
  rintro _ ⟨_, ⟨c, i, s, j, rfl⟩, rfl⟩
  exact mem_iUnion.2 ⟨⟨c, i⟩, mem_tens.2 ⟨c, rfl, s, by simpa, by rw [map_mul, (X.scalar (sub i)).odd_eq_self, (X.scalar (sub i)).ev_eq]⟩⟩

theorem le_of_scalars {e : σ → ℚ} (p : Pos e) (l : Pos (t - real e)) {Z} (sat : Saturated Z) (h : ∀ θ ∈ X.𝒜 (t - real e), IsScalar θ → X.im θ (real e) ≤ Z) : X.Γ t ≤ Z :=
  X.le_of_products p l sat fun θ a b _ => h θ a b

theorem mem_of_rat (h : ∀ e, Pos e → X.im s (real e) ≤ X.Γ (a + real e)) : s ∈ X.𝒜 a := fun t => by
  obtain z | z := em' (Pos t)
  · simp [X.Γ_eq_bot z]
  obtain ⟨e, p, l⟩ := exists_below (isOpen_pos.eventually_mem z)
  replace p : Pos e := fun j => Rat.cast_pos.1 (p j)
  refine X.le_of_scalars p l ((X.saturated_Γ (a + t)).comap (X.act s)) fun θ m c => ?_
  rintro _ ⟨ξ, i, rfl⟩
  have := m _ _ (h e p ⟨ξ, i, rfl⟩)
  rw [show t - real e + (a + real e) = a + t by ring] at this
  simpa only [Submodule.mem_comap, DistribSMul.toLinearMap_apply, ← mul_smul, (c.commute s).eq] using this

end Tower
end FormsAsCovers.Blur.True
