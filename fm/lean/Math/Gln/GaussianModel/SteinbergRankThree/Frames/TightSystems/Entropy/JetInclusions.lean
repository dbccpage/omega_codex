import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Entropy.HullIntegralCost

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T : Frame Ω G P} {E E' α β ψ : Profile G} {N A B N' A' B' C Q : Ω.Sub Unit} {X Y Z X' Y' Z' : Sys Ω} {ε δ w σ τ : ℝ}
  {f : Ω.Map Unit Unit} {u : Label Ω ℝ} {g : ℝ → ℝ}

variable (v) in
def JetsInto (E : Profile G) (ε : ℝ) (X Y : Sys Ω) : Prop := ∀ ⦃X' Y'⦄, v.IsJetSys E X X' → v.IsJetSys E Y Y' → ∀ δ > ε, Into v.const δ X' Y'

namespace JetsInto

theorem mono (h : v.JetsInto E ε X Y) (l : ε ≤ δ) : v.JetsInto E δ X Y := fun _ _ x y η k => h x y η (l.trans_lt k)

variable (e : S.IsCell E)
include e

theorem refl (x : X.Over v.const v.field) : v.JetsInto E 0 X X := by
  rintro _ _ ⟨N, A, B, s, j, rfl⟩ ⟨N', A', B', rfl, j', rfl⟩ δ p
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 s
  have ⟨n, a, _⟩ := Sys.over_sys.1 (s ▸ x)
  have ⟨n', a', _⟩ := Sys.over_sys.1 x
  rw [← sys_perm g]
  exact IsJets.into (by simpa using j.perm e (v.field.inf (v.const_le n) a) g) e (v.field.inf (v.const_le n') a') j' n' inf_le_left p

theorem of_jets (x : X.Over v.const v.field) (y : Y.Over v.const v.field) (j : v.IsJetSys E X X') (k : v.IsJetSys E Y Y')
    (h : Into v.const ε X' Y') : v.JetsInto E ε X Y := fun _ _ j' k' δ l =>
  have p : 0 < (δ - ε) / 2 := by linarith
  (((refl e x j' j _ p).trans h).trans (refl e y k k' _ p)).mono (by linarith)

theorem trans (h : v.JetsInto E ε X Y) (h' : v.JetsInto E δ Y Z) (y : Y.Over v.const v.field) : v.JetsInto E (ε + δ) X Z := fun _ _ x z η l =>
  have ⟨B, b⟩ := v.exists_isJets e (v.field.inf (v.const_le y.1) y.2)
  have j : v.IsJetSys E Y _ := ⟨_, _, B, Y.sys_source, b, rfl⟩
  ((h x j ((η + ε - δ) / 2) (by linarith)).trans (h' j z ((η + δ - ε) / 2) (by linarith))).mono (by linarith)

theorem mul_const (x : X.Over v.const v.field) (q : v.const Q) (z : Q ≠ ⊥) :
    v.JetsInto E 0 X (X * sys Q ⊥) ∧ v.JetsInto E 0 (X * sys Q ⊥) X := by
  have y := x.mul (Sys.over_const q z)
  obtain ⟨N, A, C, R, c, r, oN, oA, o, rfl, h⟩ := exists_apart_const X q
  have ⟨n, a, _⟩ := Sys.over_sys.1 x
  have b := v.field.inf (v.const_le n) a
  obtain ⟨R₁, c₁, n₁, a₁⟩ := Sys.exists_sites N A
  obtain ⟨R₂, c₂, o₂, -⟩ := Sys.exists_sites C C
  obtain ⟨u, U, w, k, -, d, oU⟩ := IsEnergyMinimisingPair.exists_label v.rich (c₁.union c₂)
  have off : u.Off (N ⊓ A) := oU.off (by sites)
  have j : v.IsJetSys E (sys N A) _ := ⟨N, A, _, rfl, v.isJets_stack e b w k off, rfl⟩
  have b' := v.field.inf b (v.const_le c)
  have off' : u.Off (N ⊓ A ⊓ C) := oU.off (by sites)
  have eq : v.stack E u (N ⊓ A ⊓ C) = v.stack E u (N ⊓ A) ⊓ C := by
    rw [(v.hasIntegral_stack e b' off').eq_iff ((v.hasIntegral_stack e b off).inf (Label.hasIntegral_on oU (X := C) (by sites))), w,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ t
    simpa only [pow_unit] using v.shade_inf_pow e b c (by sites) t.2
  have j' : v.IsJetSys E (sys N A * sys Q ⊥) _ := ⟨_, _, _, h.symm, inf_right_comm N A C ▸ eq ▸ v.isJets_stack e b' w k off', rfl⟩
  have oB : On (R ∪ U) (v.stack E u (N ⊓ A)) := v.on_stack e b off (fun V => On.inr (oU V)) (by sites)
  generalize v.stack E u (N ⊓ A) = B at j j' oB
  have m : sys N B * sys C ⊥ = sys (N ⊓ C) B := by rw [sys_mul (On.inl oN) oB (by sites) (On _).bot, sup_bot_eq]
  have z' : C ≠ ⊥ := by rintro rfl; exact z (by simpa using r.symm)
  exact ⟨of_jets e x y j j' ((into_mul_const_left c z').1 (m ▸ into_congr (by order))),
    of_jets e y x j' j ((into_mul_const_right c z').1 (m ▸ into_congr (by order)))⟩

theorem of_dist (x : (sys N A).Over v.const v.field) (y : (sys N A').Over v.const v.field) (d : dist (N ⊓ A) (N ⊓ A') ≤ δ * exc N A) :
    v.JetsInto E (2 * δ) (sys N A) (sys N A') := by
  have ⟨n, a, _⟩ := Sys.over_sys.1 x
  have ⟨_, a', p⟩ := Sys.over_sys.1 y
  have b := v.field.inf (v.const_le n) a
  have b' := v.field.inf (v.const_le n) a'
  obtain ⟨R, c, o, o'⟩ := Sys.exists_sites (N ⊓ A) (N ⊓ A')
  obtain ⟨u, U, w, k, -, i, oU⟩ := IsEnergyMinimisingPair.exists_label v.rich c
  replace o := oU.off_of_disjoint i o
  replace o' := oU.off_of_disjoint i o'
  have j := v.isJets_stack e b w k o
  have j' := v.isJets_stack e b' w k o'
  refine of_jets e x y ⟨_, _, _, rfl, j, rfl⟩ ⟨_, _, _, rfl, j', rfl⟩ (into_of_dist v.rich ?_ ?_)
  · rwa [j'.excess_eq_of_const_of_le e b' n inf_le_left, Hulls.excess_inf_right_of_le₂ le_rfl]
  · rw [j.excess_eq_of_const_of_le e b n inf_le_left, Hulls.excess_inf_right_of_le₂ le_rfl, inf_of_le_right (j.le_const e b n inf_le_left),
      inf_of_le_right (j'.le_const e b' n inf_le_left)]
    exact (v.dist_stack_le e b b' w o o').trans d

theorem mul_of_dist (x : (sys N A).Over v.const v.field) (y : (sys N A').Over v.const v.field) (z : Z.Over v.const v.field)
    (d : dist (N ⊓ A) (N ⊓ A') ≤ δ * exc N A) : v.JetsInto E (2 * δ) (Z * sys N A) (Z * sys N A') := by
  obtain ⟨R, c, n, a⟩ := Sys.exists_sites N A
  obtain ⟨R', c', a'⟩ := exists_on A'
  obtain ⟨M, B, U, -, i, m, b, rfl⟩ := Z.exists_off (c.union c')
  replace m := On.mono m i.subset_compl_left
  replace b := On.mono b i.subset_compl_left
  have s := sys_mul (On.inl n) (On.inl a) m b
  have s' := sys_mul (On.inl n) (On.inr a') m b
  rw [mul_comm (sys M B), mul_comm (sys M B), s, s']
  refine of_dist e (s ▸ x.mul z) (s' ▸ y.mul z) ?_
  rw [dist_kernel_inf_sup (On.inl n) (On.inl a) (On.inr a') m b, excess_inf_sup_of_on_compl₂ (On.inl n) (On.inl a) m b, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right d (exc_nonneg ..)

theorem excess_image_stack_le (a : v.field A) (a' : v.field A') (c : v.const f.graph) (w : u.IsUniform) (o : u.Off A) (o' : u.Off A')
    (k : u.Off f.graph) : exc (f.image (v.stack E u A)) (v.stack E u A') ≤ exc (f.image A) A' :=
  have b : v.field (f.image A) := Class.HasMap.image (v.const_le c) a
  have i : u.Off (f.image A) := Class.HasMap.image k o
  (excess_mono₃ (((Label.hasIntegral_const k).relImage (v.hasIntegral_stack e a o)).le (v.hasIntegral_stack e b i) (v.image_shade_le e a c)) le_rfl).trans
    (v.excess_stack_le e b a' w i o')

theorem cost_of_normalisedTruncatedJetRank (x : X.Over v.const v.field) (y : Y.Over v.const v.field) (h : Into v.const ε X Y) (s0 : 0 ≤ σ) (st : σ ≤ τ) (t1 : τ ≤ 1)
    (i : IntervalIntegrable g volume σ τ) (gain : ∀ t ∈ Set.Ioo σ τ, v.normalisedTruncatedJetCostRank E t Y + ε ≤ v.normalisedTruncatedJetCostRank E t X + t * g t) :
    v.JetsInto E (2 * ε + v.normalisedTruncatedJetCostRank E σ Y + (1 - v.normalisedTruncatedJetCostRank E τ Y) + ∫ t in σ..τ, g t) X Y := by
  obtain ⟨Q, Q', N, A, N', A', f, q, q', z, z', s, s', c, l, r, d⟩ := h
  have x' := s ▸ x.mul (Sys.over_const q z)
  have y' := s' ▸ y.mul (Sys.over_const q' z')
  have ⟨n, a, p⟩ := Sys.over_sys.1 x'
  have ⟨n', a', _⟩ := Sys.over_sys.1 y'
  have b := v.field.inf (v.const_le n) a
  have b' := v.field.inf (v.const_le n') a'
  have cx (t) (m : t ∈ Set.Icc (0 : ℝ) 1) : v.truncatedJetRankCost E t N A = v.normalisedTruncatedJetCostRank E t X * exc N A := by
    rw [← normalisedTruncatedJetCostRank_mul_const e x q z m, ← s, normalisedTruncatedJetCostRank_sys e n a, div_mul_cancel₀ _ p.ne']
  have cy (t) (m : t ∈ Set.Icc (0 : ℝ) 1) : v.truncatedJetRankCost E t N' A' = v.normalisedTruncatedJetCostRank E t Y * exc N A := by
    rw [← normalisedTruncatedJetCostRank_mul_const e y q' z' m, ← s', normalisedTruncatedJetCostRank_sys e n' a', ← r, div_mul_cancel₀ _ p.ne']
  refine (trans e (trans e (s ▸ (mul_const e x q z).1) (δ := _) ?_ x') (s' ▸ (mul_const e y q' z').2) y').mono ((add_zero _).trans (zero_add _)).le
  obtain ⟨R, k, oN, o, o'⟩ : ∃ R : Set Site, R.Countable ∧ On R N ∧ On R (N ⊓ A) ∧ On R (N' ⊓ A') :=
    have ⟨_, k, o, o'⟩ := Sys.exists_sites (N ⊓ A) (N' ⊓ A')
    have ⟨_, k', oN⟩ := exists_on N
    ⟨_, k.union k', On.inr oN, On.inl o, On.inl o'⟩
  obtain ⟨R', k', off⟩ := exists_on f.graph
  obtain ⟨u, U, w, m, -, dj, oU⟩ := IsEnergyMinimisingPair.exists_label v.rich (k.union k')
  rw [Set.disjoint_union_left] at dj
  replace o := oU.off_of_disjoint dj.1 o
  replace o' := oU.off_of_disjoint dj.1 o'
  replace off := oU.off_of_disjoint dj.2 off
  have j := v.isJets_stack e b w m o
  have j' := v.isJets_stack e b' w m o'
  have rB := (j.excess_eq_of_const_of_le e b n inf_le_left).trans (Hulls.excess_inf_right_of_le₂ le_rfl _)
  have rB' := (j'.excess_eq_of_const_of_le e b' n' inf_le_left).trans (Hulls.excess_inf_right_of_le₂ le_rfl _)
  refine of_jets e x' y' ⟨_, _, _, rfl, j, rfl⟩ ⟨_, _, _, rfl, j', rfl⟩ (into_sys c l (by rw [rB, rB', r]) ?_)
  have near : exc (N ⊓ v.stack E u (N ⊓ A)) (f.preimage (v.stack E u (N' ⊓ A'))) ≤ ε * exc N A := by
    rw [inf_of_le_right (j.le_const e b n inf_le_left), ← Including.excess_image_eq_excess_preimage₄]
    refine (excess_image_stack_le e b b' c w o o' off).trans (le_trans ?_ ((excess_le_dist₂ ..).trans d))
    rw [Hulls.excess_inf_right_of_le₂ ((f.image_mono inf_le_left).trans l), Including.excess_image_eq_excess_preimage₄, Hulls.excess_inf_right_of_le₂ inf_le_left]
  have I := integrable_corank e b'
  have onto : ∫ t in σ..τ, (exc N' (v.shade E t (N' ⊓ A')) - g t * exc N A) ≤ exc N (f.preimage (v.stack E u (N' ⊓ A'))) := by
    rw [← Including.excess_image_eq_excess_preimage₄, (v.hasIntegral_stack e b' o').exc_right_eq_integral (Class.HasMap.image off (oU.off_of_disjoint dj.1 oN)), w.integral_eq]
    refine le_trans (intervalIntegral.integral_mono_on_of_le_Ioo st ((I ..).sub (i.mul_const _)) (I ..) fun t h => ?_)
      (intervalIntegral.integral_mono_interval s0 st t1 (.of_forall fun _ => exc_nonneg ..) (I ..))
    have lo := s0.trans_lt h.1
    have hi := h.2.trans_le t1
    have k := le_truncatedJetRankCost_add_dist e n a n' a' c ⟨lo.le, hi⟩
    rw [cx t ⟨lo.le, hi.le⟩, cy t ⟨lo.le, hi.le⟩] at k
    exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right (gain t h) p.le]) lo
  rw [intervalIntegral.integral_sub (I ..) (i.mul_const _), intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_interval_sub_left (I _ 0 τ) (I _ 0 σ), ← truncatedJetRankCost, ← truncatedJetRankCost, cy τ ⟨s0.trans st, t1⟩, cy σ ⟨s0, st.trans t1⟩] at onto
  rw [dist_comm, Including.dist_kernel, rB]
  linarith

theorem of_jetEnt (x : X.Over v.const v.field) (y : Y.Over v.const v.field) (h : Into v.const 0 X Y) (l : v.jetEnt E Y ≤ v.jetEnt E X + δ) :
    v.JetsInto E δ X Y := by
  refine (cost_of_normalisedTruncatedJetRank e x y h le_rfl zero_le_one le_rfl ((integrable_normalisedTruncatedJetCostRank e y).sub (integrable_normalisedTruncatedJetCostRank e x)) fun t ⟨p, _⟩ =>
    le_of_eq (by field_simp; ring)).mono ?_
  rw [intervalIntegral.integral_sub (integrable_normalisedTruncatedJetCostRank e y) (integrable_normalisedTruncatedJetCostRank e x), ← cost_jetEnt_eq_integral e x, ← cost_jetEnt_eq_integral e y, normalisedTruncatedJetCostRank_one e y]
  simp only [normalisedTruncatedJetCostRank, truncatedJetRankCost, intervalIntegral.integral_same, zero_div]
  linarith

theorem exists_exact (x : X.Over v.const v.field) (y : Y.Over v.const v.field) (z : Z.Over v.const v.field) (h : Into v.const ε X Y) (l : 2 * ε < δ) :
    ∃ W : Sys Ω, W.Over v.const v.field ∧ Into v.const 0 W Y ∧ v.JetsInto E (2 * δ) (Z * X) (Z * W) ∧ v.JetsInto E (2 * δ) (Z * W) (Z * X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨N', A', rfl⟩ := Y.exists_rep
  have ⟨n, a, p⟩ := Sys.over_sys.1 x
  have ⟨n', a', _⟩ := Sys.over_sys.1 y
  obtain ⟨R, c, oN, oA⟩ := Sys.exists_sites N A
  obtain ⟨R', c', oN', oA'⟩ := Sys.exists_sites N' A'
  obtain ⟨Q, Q', f, q, q', ne, ne', o, o', r, k, -, le, -, r', d⟩ := h.exists_spectators v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) x y l
    Set.countable_empty (c.union c') (Set.empty_disjoint _) ⟨On.inl oN, On.inl oA, On.inr oN', On.inr oA'⟩
  rw [Set.empty_union] at o o'
  have m : sys N A * sys Q ⊥ = sys (N ⊓ Q) A := by rw [sys_mul (On.inl oN) (On.inl oA) o (On _).bot, sup_bot_eq]
  have m' : sys N' A' * sys Q' ⊥ = sys (N' ⊓ Q') A' := by rw [sys_mul (On.inr oN') (On.inr oA') o' (On _).bot, sup_bot_eq]
  have s := congrArg Sys.rank m
  have s' := congrArg Sys.rank m'
  simp only [Sys.rank_mul, Sys.rank_sys, excess_bot₂] at s s'
  have x' := m ▸ x.mul (Sys.over_const q ne)
  have w : (sys (N ⊓ Q) (f.preimage A')).Over v.const v.field :=
    Sys.over_sys.2 ⟨v.const.inf n q, Class.HasMap.preimage (v.const_le k) a', r' ▸ s ▸ (Sys.over_sys.1 x').2.2⟩
  have ⟨there, back⟩ := mul_const e (z.mul x) q ne
  rw [mul_assoc, m] at there back
  exact ⟨_, w, (into_mul_const_right q' ne').1 (m' ▸ into_sys k le (by rw [r', r, s']) (by simp)),
    (there.trans e (mul_of_dist e x' w z (s ▸ d)) (z.mul x')).mono (zero_add _).le,
    ((mul_of_dist e w x' z (by rwa [dist_comm, r'])).trans e back (z.mul x')).mono (add_zero _).le⟩

end JetsInto

end SteinbergRankThree.Surface.Var
