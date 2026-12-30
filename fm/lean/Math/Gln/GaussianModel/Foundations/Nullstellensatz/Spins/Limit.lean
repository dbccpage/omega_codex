import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Power
import Gln.GaussianModel.Foundations.Nullstellensatz.Ultraproducts

noncomputable section
namespace GaussianFoundations.Nullstellensatz.SitedUltraproduct
open GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology Equiv

variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {K K' : I → Lin} {L Ω Ω' : Lin} [∀ i, Sited (K i)] [∀ i, Sited (K' i)] [Sited L] [Sited Ω] [Sited Ω']
  (Λ : SitedUltraproduct 𝒰 K Ω) {y z : ∀ i, Flag ((K i).Sub ι)} {v w : Flag (Ω.Sub ι)} {S : Set Site} {a b : ℝ}

structure FlagLim (y : ∀ i, Flag ((K i).Sub ι)) (v : Flag (Ω.Sub ι)) : Prop where
  supported : ∃ S : Set Site, S.Countable ∧ ∀ i t, On S (y i t)
  bounded : ∃ a b, ∀ i, (y i).LawSupportedIn (Icc a b)
  near : Near v fun t => Λ.lim (y · t)

theorem exists_flagLim [Complete Ω] (c : S.Countable) (o : ∀ i t, On S (y i t)) (h : ∀ i, (y i).LawSupportedIn (Icc a b)) : ∃ v, Λ.FlagLim y v :=
  ⟨_, ⟨S, c, o⟩, ⟨a, b, h⟩, near_reg (.of_bounded (a := a) (b := b + 1)
    (fun s t l => Λ.lim_mono ⟨S, c, (o · t)⟩ ⟨S, c, (o · s)⟩ (.of_forall fun i => (y i).antitone l))
    (by simp [(lawSupportedIn_Icc_iff.1 (h _)).1]) (by simp [(lawSupportedIn_Icc_iff.1 (h _)).2]))⟩

theorem flagLim_of_steps (c : S.Countable) (o : ∀ i t, On S (y i t)) (h : ∀ i, (y i).LawSupportedIn (Icc a b)) (e : ∀ t, Λ.lim (y · t) = v t) : Λ.FlagLim y v :=
  ⟨⟨S, c, o⟩, ⟨a, b, h⟩, fun s t l => by simpa [e] using v.antitone l.le⟩

theorem flagLim_ind {X : ∀ i, (K i).Sub ι} (h : Families.supported K X) : Λ.FlagLim (fun i => ind (X i)) (ind (Λ.lim X)) :=
  let ⟨S, c, o⟩ := h
  Λ.flagLim_of_steps (a := 0) (b := 1) c (fun i => (isLat_class (On S)).ind (o i)) (fun _ => lawSupportedIn_Icc_iff.2 (by simp only [ind_apply]; grind))
    fun t => by simp only [ind_apply]; split_ifs <;> simp

theorem flagLim_const (c : ℝ) : Λ.FlagLim (ι := ι) (fun _ => const c) (const c) :=
  Λ.flagLim_of_steps (a := c) (b := c) countable_empty (fun _ => (isLat_class (On ∅)).const c) (fun _ => lawSupportedIn_Icc_iff.2 (by simp only [const_apply]; grind))
    fun t => by simp only [const_apply]; split_ifs <;> simp

theorem _root_.GaussianFoundations.Nullstellensatz.exists_countable_steps {C : Flag (L.Sub ι)} (o : ∀ t, On S (C t)) : ∃ T ⊆ S, T.Countable ∧ ∀ t, On T (C t) :=
  let ⟨T, l, c, o⟩ := On.exists_countable_family fun q : ℚ => o q
  ⟨T, l, c, C.in_of_dense (On.closed T ι) (Dense.mono (range_subset_iff.2 o) Rat.denseRange_cast)⟩

theorem flagLim_into [Λ.Termwise] (σ : ∀ i, SitedFieldEmbedding L (K i)) {C : Flag (L.Sub ι)} (h : C.LawSupportedIn (Icc a b)) :
    Λ.FlagLim (fun i => img (σ i).toEmb C) (img (Λ.into σ).toEmb C) :=
  let ⟨_, _, c, o⟩ := exists_countable_steps fun t => on_univ (C t)
  Λ.flagLim_of_steps c (fun i t => (σ i).on (o t)) (fun _ => h.map _) fun _ => rfl

variable (ι) in
def toLim : Lim (Ω.Sub ι) 𝒰 fun i => (K i).Sub ι where
  Rel X Y := Families.supported K X ∧ Λ.lim X = Y
  top := ⟨Families.top _, Λ.lim_top⟩
  inf h k := ⟨Families.inf _ h.1 k.1, h.2 ▸ k.2 ▸ Λ.lim_inf h.1 k.1⟩
  tendsto h := h.2 ▸ Λ.tendsto_rk h.1

namespace FlagLim
variable {Λ} (h : Λ.FlagLim y v)
include h

theorem mem (t) : Families.supported K (y · t) := h.supported.imp fun _ k => ⟨k.1, (k.2 · t)⟩

theorem unique (k : Λ.FlagLim z w) (e : ∀ᶠ i in 𝒰, y i = z i) : v = w :=
  h.near.eq (by convert k.near using 2; exact Λ.lim_congr (h.mem _) (k.mem _) (e.mono fun i e => by rw [e]))

theorem le (k : Λ.FlagLim z w) (e : ∀ᶠ i in 𝒰, y i ≤ z i) : v ≤ w :=
  le_of_lt_steps fun s _ l => (h.near l).1.trans ((Λ.lim_mono (h.mem s) (k.mem s) (e.mono fun _ e => e s)).trans (k.near.le s))

theorem lawSupportedIn_limit (k : ∀ᶠ i in 𝒰, (y i).LawSupportedIn (Icc a b)) : v.LawSupportedIn (Icc a b) := by
  simp only [lawSupportedIn_Icc_iff] at k ⊢
  refine ⟨top_unique (le_trans ?_ (h.near.le a)), fun t l => ?_⟩
  · simp [Λ.lim_congr (h.mem a) (Families.top _) (k.mono fun _ k => k.1)]
  obtain ⟨s, l, l'⟩ := exists_between l
  simpa [Λ.lim_congr (h.mem s) (Families.bot _) (k.mono fun _ k => k.2 s l)] using (h.near l').1

theorem isWeight (k : ∀ i, IsWeight (y i)) : ∃ b, (∀ i, (y i).LawSupportedIn (Icc 0 b)) ∧ v.LawSupportedIn (Icc 0 b) :=
  let ⟨_, b, m⟩ := h.bounded
  have m i : (y i).LawSupportedIn (Icc 0 b) := ((k i).ae.and (m i)).mono fun _ h => ⟨h.1, h.2.2⟩
  ⟨b, m, h.lawSupportedIn_limit (.of_forall m)⟩

theorem isIn {p : Ω.Sub ι → Prop} (c : IsClosed {X | p X}) (k : ∀ t, p (Λ.lim (y · t))) (t) : p (v t) := h.near.isIn c k t

protected theorem «on» [Λ.Termwise] (o : ∀ᶠ i in 𝒰, ∀ t, On S (y i t)) (t) : On S (v t) :=
  h.isIn (On.closed S ι) (fun t => Λ.on_lim (h.mem t) (o.mono fun _ o => o t)) t

theorem tends : (Λ.toLim ι).Tends y v := ⟨_, fun t => ⟨h.mem t, rfl⟩, h.near⟩

theorem unifSq : UnifSq 𝒰 y := fun _ e =>
  let ⟨a, b, k⟩ := h.bounded
  ⟨a ^ 2 + b ^ 2, .of_forall fun i => (integral_nonpos_of_ae (Eventually.mono (k i) fun x m =>
    max_le (show _ ≤ (0 : ℝ) by obtain l | l := le_total 0 x <;> nlinarith [m.1, m.2]) le_rfl)).trans e.le⟩

theorem integral_joint (k : Λ.FlagLim z w) {f : ℝ × ℝ → ℝ} (c : Continuous f) :
    Tendsto (fun i => ∫ p, f p ∂joint (y i) (z i)) 𝒰 (𝓝 (∫ p, f p ∂joint v w)) := by
  obtain ⟨a, b, m⟩ := h.bounded; obtain ⟨a', b', m'⟩ := k.bounded
  obtain ⟨C, C0, l⟩ := ((isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := a') (b := b')) |>.image c).isBounded.exists_pos_norm_le
  have e {L : Lin} [Ranked L] {y z : Flag (L.Sub ι)} (m : y.LawSupportedIn (Icc a b)) (m' : z.LawSupportedIn (Icc a' b')) :
      ∫ p, max (-C) (min C (f p)) ∂joint y z = ∫ p, f p ∂joint y z :=
    integral_congr_ae (((ae_fst y z m).and (ae_snd y z m')).mono fun p m => by have := abs_le.1 (l _ ⟨p, m, rfl⟩); grind)
  simpa only [e (m _) (m' _), e (h.lawSupportedIn_limit (.of_forall m)) (k.lawSupportedIn_limit (.of_forall m'))] using
    h.tends.integral_joint k.tends h.unifSq k.unifSq (f := fun p => max (-C) (min C (f p))) (by fun_prop) C fun p =>
      le_trans (by grind) (le_mul_of_one_le_right C0.le (le_add_of_nonneg_left (by positivity)))

theorem integral {f : ℝ → ℝ} (c : Continuous f) : Tendsto (fun i => ∫ x, f x ∂(y i).law) 𝒰 (𝓝 (∫ x, f x ∂v.law)) := by
  simpa only [integral_fst _ _ f] using h.integral_joint h (f := fun p => f p.1) (by fun_prop)

protected theorem pair (k : Λ.FlagLim z w) : Tendsto (fun i => pair (y i) (z i)) 𝒰 (𝓝 (pair v w)) := h.integral_joint k (by fun_prop)

protected theorem dist (k : Λ.FlagLim z w) : Tendsto (fun i => dist (y i) (z i)) 𝒰 (𝓝 (dist v w)) := h.integral_joint k (by fun_prop)

protected theorem mean : Tendsto (fun i => (y i).mean) 𝒰 (𝓝 v.mean) := h.integral continuous_id

protected theorem entropy : Tendsto (fun i => entropy (y i)) 𝒰 (𝓝 (entropy v)) := h.integral Real.continuous_negMulLog

protected theorem meanOn {X : ∀ i, (K i).Sub ι} (x : Families.supported K X) : Tendsto (fun i => (y i).meanOn (X i)) 𝒰 (𝓝 (v.meanOn (Λ.lim X))) := by
  simpa using h.pair (Λ.flagLim_ind x)

protected theorem perm [Λ.Termwise] (g : Perm Site) : Λ.FlagLim (fun i => img (perm g) (y i)) (img (perm g) v) :=
  let ⟨_, c, o⟩ := h.supported; let ⟨a, b, m⟩ := h.bounded
  ⟨⟨_, c.image g, fun i t => On.image (o i t) g⟩, ⟨a, b, fun i => (m i).map _⟩, fun s t l => by simpa [Λ.lim_perm g (h.mem _)] using h.near l⟩

protected theorem fEmb [Λ.Termwise] (Λ' : SitedUltraproduct 𝒰 K' Ω') [Λ'.Termwise] (σ : ∀ i, SitedFieldEmbedding (K i) (K' i)) :
    Λ'.FlagLim (fun i => img (σ i).toEmb (y i)) (img (Λ.fEmb Λ' σ).toEmb v) :=
  let ⟨_, c, o⟩ := h.supported; let ⟨a, b, m⟩ := h.bounded
  ⟨⟨_, c, fun i t => (σ i).on (o i t)⟩, ⟨a, b, fun i => (m i).map _⟩, fun s t l => by simpa [← Λ.fEmb_lim Λ' σ (h.mem _)] using h.near l⟩

variable [Complete Ω]

protected theorem comp {φ : ℝ → ℝ} (s : Score φ) (c : Continuous φ) : Λ.FlagLim (fun i => (y i).comp φ s) (v.comp φ s) := by
  obtain ⟨S, n, o⟩ := h.supported; obtain ⟨a, b, m⟩ := h.bounded
  obtain ⟨u, k⟩ := Λ.exists_flagLim n (fun i => In.comp (o i) (isLat_class (On S)) s) fun i => (m i).comp s measurableSet_Icc s.mono.mapsTo_Icc
  have e {L : Lin} [Ranked L] (y z : Flag (L.Sub ι)) : ∫ p, |φ p.1 - p.2| ∂joint y z = dist (y.comp φ s) z := by
    simpa [Flag.dist_def] using (integral_joint_comp y z s .id fun p => |p.1 - p.2|).symm
  have := h.integral_joint k (f := fun p => |φ p.1 - p.2|) (by fun_prop)
  simp only [e, dist_self, tendsto_const_nhds_iff, zero_eq_dist] at this; rwa [this]

protected theorem smul (c : ℝ) : Λ.FlagLim (fun i => c • y i) (c • v) := h.comp _ (by fun_prop)

protected theorem shift (c : ℝ) : Λ.FlagLim (fun i => (y i).shift c) (v.shift c) := h.comp _ (by fun_prop)

variable [∀ i, Complete (K i)]

protected theorem add (k : Λ.FlagLim z w) : Λ.FlagLim (fun i => y i + z i) (v + w) := by
  obtain ⟨S, c, o⟩ := h.supported; obtain ⟨a, b, m⟩ := h.bounded; obtain ⟨S', c', o'⟩ := k.supported; obtain ⟨a', b', m'⟩ := k.bounded
  obtain ⟨u, l⟩ := Λ.exists_flagLim (y := fun i => y i + z i) (a := a + a') (b := b + b') (c.union c')
    (fun i => In.add (fun t => On.inl (o i t)) (fun t => On.inr (o' i t)) (isLat_class (On _)) (On.closed _ _)) fun i => by
      rw [LawSupportedIn, law_add]
      exact (ae_map_iff (by fun_prop) measurableSet_Icc).2 (((ae_fst _ _ (m i)).and (ae_snd _ _ (m' i))).mono fun p m =>
        ⟨add_le_add m.1.1 m.2.1, add_le_add m.1.2 m.2.2⟩)
  rwa [← h.tends.add k.tends h.unifSq k.unifSq l.tends (by simp)]

protected theorem times (k : Λ.FlagLim z w) (hy : ∀ i, IsWeight (y i)) (hz : ∀ i, IsWeight (z i)) :
    Λ.FlagLim (fun i => times (y i) (z i)) (times v w) := by
  obtain ⟨S, c, o⟩ := h.supported; obtain ⟨b, m, hv⟩ := h.isWeight hy; obtain ⟨S', c', o'⟩ := k.supported; obtain ⟨b', m', hw⟩ := k.isWeight hz
  obtain ⟨u, l⟩ := Λ.exists_flagLim (c.union c') (fun i => on_times (hy i) (hz i) (fun t => On.inl (o i t)) fun t => On.inr (o' i t))
    fun i => lawSupportedIn_times (m i) (m' i) le_rfl le_rfl
  rwa [times_eq (w := u) ⟨_, hv⟩ ⟨_, hw⟩ _ (tendsto_nhds_unique l.mean (by simpa only [mean_times (hy _) (hz _)] using h.pair k)).le]
  intro a a0 b b0
  obtain e | e := le_or_gt (a * b) 0
  · simp [IsWeight.eq_top ((l.isWeight fun i => (hy i).times (hz i)).imp fun _ => And.right) e]
  have t : Tendsto (fun r => r * a * (r * b)) (𝓝[<] 1) (𝓝[≤] (a * b)) := tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds, mem_of_superset (Ioo_mem_nhdsLT one_pos) fun r m =>
      mul_le_mul (mul_le_of_le_one_left a0 m.2.le) (mul_le_of_le_one_left b0 m.2.le) (mul_nonneg m.1.le b0) a0⟩
  refine ge_of_tendsto ((u.tendsto_left _).comp t) (mem_of_superset (Ioo_mem_nhdsLT one_pos) fun r m => ?_)
  refine (inf_le_inf (h.near (mul_lt_of_lt_one_left (pos_of_mul_pos_left e b0) m.2)).1
    (k.near (mul_lt_of_lt_one_left (pos_of_mul_pos_right e a0) m.2)).1).trans (le_trans ?_ (l.near.le _))
  exact (Λ.lim_inf (h.mem _) (k.mem _)).ge.trans (Λ.lim_mono (Families.inf _ (h.mem _) (k.mem _)) (l.mem _)
    (.of_forall fun i => inf_le_times (hy i) (hz i) (mul_nonneg m.1.le a0) (mul_nonneg m.1.le b0) le_rfl))

omit h in
protected theorem statePower [Λ.Termwise] {y : ∀ i, RankOneConstantFlag (K i)} {v} (h : Λ.FlagLim y v) (P : Spins) (hy : ∀ i, IsWeight (y i)) (d) :
    Λ.FlagLim (fun i => P.statePower (y i) d) (P.statePower v d) := by
  induction d with
  | zero => exact Λ.flagLim_const 1
  | succ d ih => exact ih.times (h.perm _) (fun i => P.isWeight_statePower (hy i) d) fun i => (hy i).map _

omit h [Complete Ω] [∀ i, Complete (K i)] in
theorem isState [Λ.Termwise] {y : ∀ i, RankOneConstantFlag (K i)} {v} (h : Λ.FlagLim y v) (k : ∀ i, IsState S (y i)) : IsState S v :=
  ⟨h.on (.of_forall fun i => (k i).on), (h.isWeight fun i => (k i).bounded).imp fun _ => And.right, tendsto_nhds_unique h.mean (by simp [(k _).mean])⟩

end FlagLim
end GaussianFoundations.Nullstellensatz.SitedUltraproduct
