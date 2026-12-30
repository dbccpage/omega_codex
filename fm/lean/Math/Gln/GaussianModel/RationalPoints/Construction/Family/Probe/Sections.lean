import Gln.GaussianModel.RationalPoints.Construction.Family.Probe.Dense
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Main

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology
variable {k : Type} [Field k] [Ground k] [Uncountable k] {X : Type} [Variety k X] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  {ι : Type} [Finite ι] {A B : X → L.Sub ι}

theorem IsFamily.exists_on (h : IsFamily A) : ∃ S : Set Site, S.Countable ∧ ∀ᶠ p in general X, On S (A p) := by
  choose κ _ N f _ d using fun i : ℕ => h _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨S, c, o⟩ := exists_on_family N
  exact ⟨S, c, (eventually_countable_forall.2 d).mono fun p d => (On.closed S).of_dist fun ε pos =>
    let ⟨i, l⟩ := exists_nat_one_div_lt pos; ⟨_, (On S).kmap (o i), (d i).trans_lt l⟩⟩

private theorem exists_const {f : X → ℝ} (g : ℕ → X → ℝ) (h : ∀ n, ∃ r, ∀ᶠ p in general X, g n p = r)
    (t : ∀ᶠ p in general X, Tendsto (g · p) atTop (𝓝 (f p))) : ∃ r, ∀ᶠ p in general X, f p = r := by
  choose r e using h
  exact ⟨limUnder atTop r, by filter_upwards [eventually_countable_forall.2 e, t] with p e t; simpa only [e] using t.limUnder_eq.symm⟩

private theorem h0_quot {A B : L.Sub ι} {Q : L.Sub Unit} {b : ℝ} (s : IsSubbundlePair A B) (q : Bdl Q) (i : Indep (A.prod B) Q)
    (e : ∀ t, h0 ⊥ Q t = rk Q * max (t - b) 0) (a : ℝ) :
    |h0 ⊥ (A ⊔ B ⊓ Q.pow ι) (a + b) - h0 ⊥ A (a + b) - rk Q * h0 A B a| ≤ h1 ⊥ A (a + b) := by
  have ⟨x, y, l⟩ := s
  have t : IsSubbundlePair A (A ⊔ B ⊓ Q.pow ι) := ⟨x, by in_class, le_sup_left⟩
  have u : IsSubbundlePair (A ⊓ Q.pow ι) (B ⊓ Q.pow ι) := ⟨by in_class, by in_class, by gcongr⟩
  have p := adds_pow_sub s q i
  have p' := adds_pow_quot s q i
  have v : h0 (A ⊓ Q.pow ι) (B ⊓ Q.pow ι) (a + b) = rk Q * h0 A B a := by
    simp [p.h0_eq, e, h0_eq_integral s, MeasureTheory.integral_const_mul, ← add_assoc]
  have a₁ := h0_le_of_inf u t le_sup_right (by order) (a + b)
  have a₂ := h1_le_of_sup u t inf_le_left (sup_comm ..) (a + b)
  have a₃ := h0_subadd (isSubbundlePair_bot x) t (a + b)
  have a₄ := h1_quot_le (isSubbundlePair_bot x) t (a + b)
  have r : rk (A ⊔ B ⊓ Q.pow ι) = rk A + (rk (B ⊓ Q.pow ι) - rk (A ⊓ Q.pow ι)) := by
    have := rk_sup_add_inf A (B ⊓ Q.pow ι); rw [← inf_assoc, inf_eq_left.2 l] at this; linarith
  have d := p.ht_eq
  have d' := p'.ht_eq
  have z (Y Y' : L.Sub ι) : h1 Y Y' (a + b) = h0 Y Y' (a + b) - (ht Y - ht Y' + (a + b) * (rk Y' - rk Y)) := by linarith [h0_sub_h1 Y Y' (a + b)]
  have n := h1_nonneg (isSubbundlePair_bot x) (a + b)
  simp only [z, r] at a₂ a₄ n ⊢
  simp [rk_bot] at d d'
  rw [abs_le]; constructor <;> linarith

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] [c.Spectral] [c.spectrum.Growth] {F : Axis c}

instance (V : Vars c) (D) : (V.ev D).KeepsScalars k := PHom.keepsScalars_of_fixed _ V.Rat (fun _ _ _ => Vars.moving_of_rational) fun _ => Vars.ev_rat
instance (V : Vars c) (y D) : (V.tr y D).KeepsScalars k := PHom.keepsScalars_of_fixed _ V.Rat (fun _ _ _ => Vars.moving_of_rational) fun _ => Vars.tr_rat

instance : c.diagonals.IsCountablyGenerated := by
  have key (s : ℝ → Set (Z → ℝ)) (m : Monotone s) : (⨅ δ > 0, 𝓟 (s δ)).IsCountablyGenerated := by
    convert isCountablyGenerated_seq fun n : ℕ => s (1 / (n + 1))
    exact le_antisymm (le_iInf fun _ => iInf₂_le _ Nat.one_div_pos_of_nat) <| le_iInf₂ fun _ p =>
      let ⟨n, l⟩ := exists_nat_one_div_lt p; iInf_le_of_le n (principal_mono.2 (m l.le))
  refine @Inf.isCountablyGenerated _ _ _ (key _ fun a b l α h => ?_) (key _ fun a b l α h => ⟨h.1, h.2.mono l l⟩)
  exact { h with
    thin := ⟨h.thin.1, fun z => (h.thin.2 z).trans l, fun n => (h.thin.3 n).trans l⟩
    E_le := h.E_le.trans (mul_le_mul_of_nonneg_right l h.thin.1.profile.mass_nonneg) }

private def onGrid (F : Axis c) (ℓ : ℕ) (α : Z → ℝ) (A : L.Sub ι) : L.Sub ι :=
  (Finset.range ⌈ℓ / mass α⌉₊).inf fun j => (F.K (Z.shift (Grid.offset Z j) α)).pow ι ⊔ c.tr (Grid.offset Z j) A

private theorem onGrid_near {A : L.Sub ι} (o : F.Off A) (b : Bdl A) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ᶠ α in c.diagonals, dist (F.Γ A) (onGrid F ℓ α A) ≤ 4 * ε := by
  have p := mul_pos F.width_pos pos
  have t : Tendsto (fun ℓ : ℕ => F.width + -(ℓ : ℝ)) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  filter_upwards [t.eventually ((tendsto_h0 (isSubbundlePair_top b)).eventually (ge_mem_nhds p))] with ℓ small
  obtain ⟨δ, hδ, v⟩ := Axis.values (ε := ε / (ℓ + 1)) o (by positivity)
  filter_upwards [Grid.rk_rat_le o (Class.top _) (isSubbundlePair_top b) (ℓ + 1) p, diagonals_le (c.square.eventually_diagonal hδ),
    diagonals_le (c.square.eventually_mass_le one_pos)] with α r (d : c.square.Diagonal δ α) (m : mass α ≤ 1)
  have z := d.mass_pos
  have n : ℓ ≤ ⌈ℓ / mass α⌉₊ * mass α := (div_le_iff₀ z).1 (Nat.le_ceil _)
  have n' : ⌈ℓ / mass α⌉₊ * mass α ≤ ℓ + 1 := by
    grw [(Nat.ceil_lt_add_one (by positivity : 0 ≤ ℓ / mass α)).le]; rw [add_mul, div_mul_cancel₀ _ z.ne']; linarith
  have r : F.width * rk (onGrid F ℓ α A) ≤ F.width * (rk (F.Γ A) + 2 * ε) := by
    have := r (.range ⌈ℓ / mass α⌉₊) ∅ (by simp) (by simpa) _ le_rfl
    simp [← F.rk_Γ o] at this
    unfold onGrid; linarith [h0_mono (isSubbundlePair_top b) (by linarith : F.width - ⌈ℓ / mass α⌉₊ * mass α ≤ F.width + -(ℓ : ℝ))]
  have e : exc (F.Γ A) (onGrid F ℓ α A) ≤ ε := by
    have one (u : Z) : exc (F.Γ A) ((F.K (Z.shift u α)).pow ι ⊔ c.tr u A) ≤ ε / (ℓ + 1) * mass α := by
      have := v 1 α d.thin
      rwa [c.tr_one, ← (c.tr u).exc_apply_apply (by in_class) (by in_class), c.tr_const (F.const_Γ A), (c.tr u).map_sup (by in_class) o.1,
        (c.tr u).map_pow (F.alg_K _), F.tr_K d.thin.1.profile] at this
    grw [onGrid, excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl, exc_finsetInf_le_sum₂, Finset.sum_le_sum fun _ _ => one _, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_left_comm, n', div_mul_cancel₀ _ (by positivity)]
  rw [dist_eq_two_mul_excess]; linarith [le_of_mul_le_mul_left r F.width_pos]

theorem IsFamily.Γ (h : IsFamily A) (o : ∀ᶠ p in general X, F.Off (A p)) (b : ∀ᶠ p in general X, Bdl (A p)) : IsFamily fun p => F.Γ (A p) := by
  obtain ⟨α, t⟩ := c.diagonals.exists_seq_tendsto
  have : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot :=
    (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))
  have (u : Z) : (c.tr u).KeepsScalars k := PHom.keepsScalars_of_fixed _ c.C.toClass (fun _ _ _ => c.alg_of_const) fun _ => c.tr_const
  refine .of_tendsto (l := atTop.curry atTop) (G := fun (i : ℕ × ℕ) p => onGrid F i.1 (α i.2) (A p)) (fun i => ?_) ?_
  · unfold onGrid
    induction ⌈i.1 / mass (α i.2)⌉₊ with
    | zero => exact .const ⊤
    | succ n ih =>
      simp only [Finset.range_add_one, Finset.inf_insert]
      exact ((IsFamily.const _).sup (h.pemb (o.mono fun _ => And.left) (c.tr _))).inf ih
  filter_upwards [o, b] with p o b
  refine Metric.tendsto_nhds.2 fun ε pos => eventually_curry_iff.2 ((onGrid_near (ε := ε / 5) o b (by positivity)).mono fun ℓ h => ?_)
  exact (t.eventually h).mono fun n l => by rw [dist_comm]; linarith

theorem IsFamily.exists_h0_bot (h : IsFamily A) (a : ∀ᶠ p in general X, c.Alg (A p)) (b : ∀ᶠ p in general X, Bdl (A p)) (w : ℝ) :
    ∃ r, ∀ᶠ p in general X, h0 ⊥ (A p) w = r := by
  obtain ⟨S, n, s⟩ := h.exists_on
  obtain ⟨F, l, d⟩ := Axis.exists_wide c n w
  have o : ∀ᶠ p in general X, F.Off (A p) := a.and (s.mono fun _ s => On.compl s d.symm)
  exact ⟨_, by filter_upwards [((h.Γ o b).inf (.const ((F.T w).pow ι))).rk_eq, o] with p e o; rw [← F.rk_Γ_T o l, e]⟩

theorem IsFamily.exists_ht (h : IsFamily A) (a : ∀ᶠ p in general X, c.Alg (A p)) (b : ∀ᶠ p in general X, Bdl (A p)) :
    ∃ r, ∀ᶠ p in general X, ht (A p) = r := by
  refine exists_const (fun n p => ht (A p) - h1 ⊥ (A p) n) (fun n => ?_) (b.mono fun p b => ?_)
  · obtain ⟨r, e⟩ := h.exists_h0_bot a b n
    refine ⟨n * generalFibreRank A - r, ?_⟩
    filter_upwards [e, h.rk_eq] with p e e'
    have := h0_sub_h1 ⊥ (A p) n
    simp [e, e', rk_bot] at this; linarith
  · simpa using ((tendsto_h1 (isSubbundlePair_bot b)).comp tendsto_natCast_atTop_atTop).const_sub (ht (A p))

theorem IsFamily.exists_h0 (h : IsFamily A) (h' : IsFamily B) (a : ∀ᶠ p in general X, c.Alg (A p)) (a' : ∀ᶠ p in general X, c.Alg (B p))
    (s : ∀ᶠ p in general X, IsSubbundlePair (A p) (B p)) : ∃ r, ∀ᶠ p in general X, h0 (A p) (B p) = r := by
  obtain ⟨S, n, o⟩ := ((h.comap .fst).inf (h'.comap .snd)).exists_on
  obtain ⟨F, two, d⟩ := Axis.exists_eq c n two_pos
  choose R r pr μ ν using fun n : ℕ => c.spectrum.exists_principal one_pos (n.cast_add_one_pos (α := ℝ))
  have half (n) : rk (F.K (R n)) = 1 / 2 := by have := F.rk_K (r n).profile; norm_num [two, μ] at this; linarith
  have slope (n : ℕ) (t) : h0 ⊥ (F.K (R n)) t = rk (F.K (R n)) * max (t - (n + 1)) 0 := by
    have := F.h0_principal (r n) (pr n) le_rfl t
    rw [F.T_width] at this; norm_num [two, μ, ν] at this; rw [half]; linarith
  have (w : ℚ) : ∃ r, ∀ᶠ p in general X, h0 (A p) (B p) w = r := by
    refine exists_const (fun n p => 2 * (h0 ⊥ (A p ⊔ B p ⊓ (F.K (R n)).pow ι) (w + (n + 1)) - h0 ⊥ (A p) (w + (n + 1)))) (fun n => ?_) ?_
    · obtain ⟨x, e⟩ := h.exists_h0_bot a (s.mono fun _ s => s.1) (w + (n + 1))
      obtain ⟨y, e'⟩ := (h.sup (h'.inf (.const ((F.K (R n)).pow ι)))).exists_h0_bot (c := c) (by filter_upwards [a, a'] with p _ _; in_class)
        (s.mono fun _ s => Bdl.sup s.1 (Bdl.inf s.2 (Bdl.pow (F.bundle_kernel (r n))))) (w + (n + 1))
      exact ⟨2 * (y - x), by filter_upwards [e, e'] with p e e'; rw [e, e']⟩
    filter_upwards [s, o] with p s o
    have t : Tendsto (fun n : ℕ => (w : ℝ) + (n + 1)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have t := ((tendsto_h1 (isSubbundlePair_bot s.1)).comp t).const_mul 2
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (mul_zero (2 : ℝ) ▸ t))
    have := h0_quot s (F.bundle_kernel (r n)) (On.indep_compl o (F.on_K d.subset_compl_left)) (slope n) w
    simp only [half, Real.dist_eq, abs_le, Function.comp] at this ⊢; constructor <;> linarith
  choose r e using this
  have e := s.and (eventually_countable_forall.2 e)
  obtain ⟨q, sq, eq⟩ := e.exists
  exact ⟨_, e.mono fun p ⟨sp, ep⟩ => Rat.denseRange_cast.equalizer (continuous_h0 sp) (continuous_h0 sq) (funext fun w => (ep w).trans (eq w).symm)⟩

end GaussianFoundations.Points.Construction
