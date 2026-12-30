import Gln.Reciprocity.FontaineMazur.Local.Kernel.TameDivisors

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Places P law} {Q Q' : Form K} {κ : (Pt K → ℝ) → Λ} {E f g D : Pt K → ℝ} {a ε θ : ℝ} {q δ : Λ}

namespace Germs

theorem off_of_eventually (h : IsBump f) (z : ∀ᶠ x in 𝓝 1, f x = 0) : Off f :=
  ⟨h, notMem_tsupport_iff_eventuallyEq.2 z⟩

theorem vanishes (h : Off f) : ∀ᶠ x in 𝓝 1, f x = 0 := notMem_tsupport_iff_eventuallyEq.1 h.one_notMem

theorem off_add (h : Off f) (h' : Off g) : Off (f + g) := off_of_eventually (h.1.add h'.1) <| by
  filter_upwards [vanishes h, vanishes h'] with x a b
  simp [a, b]

theorem off_smul (h : Off f) (ha : 0 ≤ a) : Off (a • f) :=
  off_of_eventually (h.1.smul ha) ((vanishes h).mono fun x e => by simp [e])

theorem off_of_le (h : Off f) (hg : IsBump g) (le : g ≤ f) : Off g :=
  off_of_eventually hg ((vanishes h).mono fun x e => ((le x).trans e.le).antisymm (hg.nonneg x))

theorem off_reflect (h : Off f) : Off (reflect f) := off_of_eventually h.1.reflect <|
  ((continuous_inv.tendsto' (1 : Pt K) 1 inv_one).eventually (vanishes h)).mono fun x e => by simp [e]

theorem exists_cover (h : Off f) : ∃ χ, IsTestDivisor χ ∧ Off χ ∧ ∀ x ∈ tsupport f, χ x = 1 := by
  obtain ⟨χ, hχ, -, one, sub⟩ := exists_plateau h.hasCompactSupport.isCompact (isOpen_compl_singleton (x := 1))
    (subset_compl_singleton_iff.2 h.one_notMem)
  exact ⟨χ, hχ, ⟨hχ.isBump, fun mem => sub mem rfl⟩, one⟩

theorem size_inf_le {q' : Λ} (le : q ≤ q') (δ : Λ) : size (δ ⊓ q') ≤ size (δ ⊓ q) + (size q' - size q) := by
  linarith [size_sup_add_size_inf δ q, size_sup_add_size_inf δ q', size_mono (sup_le_sup_left le δ)]

def germs (Q : Form K) : Filter (Pt K → ℝ) where
  sets := {s | ∀ᶠ θ in 𝓝[>] 0, ∀ ξ, Tame Q 1 ξ → Thin θ 1 ξ → 0 < deg ξ → ξ ∈ s}
  univ_sets := by simp
  sets_of_superset h le := by
    rw [mem_setOf_eq] at h ⊢
    filter_upwards [h] with _ h ξ a b c using le (h ξ a b c)
  inter_sets h h' := by
    rw [mem_setOf_eq] at h h' ⊢
    filter_upwards [h, h'] with _ h h' ξ a b c using ⟨h ξ a b c, h' ξ a b c⟩

theorem eventually_iff {p : (Pt K → ℝ) → Prop} :
    (∀ᶠ ξ in germs Q, p ξ) ↔ ∀ᶠ θ in 𝓝[>] 0, ∀ ξ, Tame Q 1 ξ → Thin θ 1 ξ → 0 < deg ξ → p ξ := Iff.rfl

theorem tame : ∀ᶠ ξ in germs Q, Tame Q 1 ξ := eventually_iff.2 (.of_forall fun _ _ h _ _ => h)

theorem positive : ∀ᶠ ξ in germs Q, 0 < deg ξ := eventually_iff.2 (.of_forall fun _ _ _ _ h => h)

theorem narrow (pos : 0 < θ) : ∀ᶠ ξ in germs Q, Thin θ 1 ξ := eventually_iff.2 <| by
  filter_upwards [Ioo_mem_nhdsGT pos] with _ h _ _ t _ using t.mono h.2.le

theorem below (h0 : 0 ≤ D) (pos : 0 < a) (le : ∀ᶠ x in 𝓝 1, a ≤ D x) : ∀ᶠ ξ in germs Q, ξ ≤ D := by
  obtain ⟨r, r0, le⟩ := Metric.eventually_nhds_iff.1 le
  filter_upwards [narrow pos, narrow (half_pos r0)] with ξ t t' x
  by_cases z : ξ x = 0
  · exact z.le.trans (h0 x)
  · exact (t.le x).trans (le ((t'.near x z).trans_lt (half_lt_self r0)))

theorem neBot (h : G.HasCurve V Q) : (germs Q).NeBot := by
  refine ⟨fun e => ?_⟩
  obtain ⟨θ, no, hθ⟩ := ((eventually_iff.1 (eventually_false_iff_eq_bot.2 e)).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨χ, hχ, le, one, near⟩ := exists_plateau_ball (1 : Pt K) hθ.1
  obtain ⟨C, t, hC⟩ := ((eventually_tame h hχ).and (eventually_ge_atTop 1)).exists
  have pos : 0 < θ / C := div_pos hθ.1 (by linarith)
  refine no ((θ / C) • χ) (t.smul pos.le ?_ fun x ne => ?_) ⟨fun x => ?_, fun x ne => (near x (right_ne_zero_of_mul ne)).le⟩ ?_
  · rw [div_mul_cancel₀ _ (by linarith)]; exact hθ.2.le
  · rw [sub_zero]; linarith [x.abs_u_le, near x ne, hθ.2]
  · exact (mul_le_of_le_one_right pos.le (le x)).trans (div_le_self hθ.1.le hC)
  · rw [deg_smul]; exact mul_pos pos (hχ.isBump.deg_pos (x := 1) (by simp [one]))

theorem admissible (h : IsBump D) : ∀ᶠ d in atTop, Admissible d D := by
  obtain ⟨d, -, adm⟩ := h.exists_admissible
  exact (eventually_ge_atTop d).mono fun _ => adm.mono_degree

variable (G V Q) in
theorem relVal_eq (hf : Off f) : ∀ᶠ d in atTop, ∀ {S : (Pt K → ℝ) → G.Sub}, IsCurve V Q d S →
    ∀ᶠ ξ in germs Q, d * relVal (S f) (S ξ) = deg ξ := by
  obtain ⟨d₀, -, adm⟩ := hf.exists_admissible
  filter_upwards [eventually_ge_atTop (d₀ + 3)] with d hd S hS
  refine eventually_iff.2 ((eventually_apart hf.one_notMem).mono fun _ apart ξ t n _ => ?_)
  simpa using pair_relVal hS .zero hf.isDivisor t.isDivisor (apart ξ n)
    (by simpa using (adm.add (t.admissible (by norm_num))).mono_degree hd)

variable (h : IsKernel G V Q κ)
include h

theorem kernel_mono (hf : Off f) (hg : Off g) (le : f ≤ g) : κ f ≤ κ g := by
  have o := off_of_le hg (hg.1.sub hf.1 le) (sub_le_self _ hf.nonneg)
  rw [← add_sub_cancel f g, h.map_add hf o]
  exact le_add_of_nonneg_right (h.nonneg o)

theorem kernel_zero : κ 0 = 0 := by
  simpa using h.map_smul (f := 0) (off_of_eventually .zero (by simp)) le_rfl

theorem exists_sandwich (hf : Off f) (pos : 0 < ε) : ∃ g g', IsTestDivisor g ∧ IsTestDivisor g' ∧ Off g ∧ Off g' ∧
    g ≤ f ∧ f ≤ g' ∧ size (κ g') ≤ size (κ g) + ε := by
  obtain ⟨χ, hχ, oχ, one⟩ := exists_cover hf
  obtain ⟨t, t0, small⟩ := exists_pos_mul_lt pos (size (κ χ))
  obtain ⟨g, hg, le, ge, -⟩ := hf.exists_test_below t0
  have o := off_of_le hf hg.isBump le
  refine ⟨g, g + t • χ, hg, hg.add (hχ.smul t0.le), o, off_add o (off_smul oχ t0.le), le, fun x => ?_, ?_⟩
  · by_cases mem : x ∈ tsupport f
    · simpa [one x mem] using ge x
    · exact (image_eq_zero_of_notMem_tsupport mem).le.trans ((hg.add (hχ.smul t0.le)).nonneg x)
  · rw [h.map_add o (off_smul oχ t0.le), h.map_smul oχ t0.le, size_add, size_smul]; linarith

theorem lengthMod_near (hf : Off f) (pos : 0 < ε) : ∀ᶠ d in atTop, ∀ {S : (Pt K → ℝ) → G.Sub}, IsCurve V Q d S →
    ∀ᶠ ξ in germs Q, ∀ δ : Λ, 0 ≤ δ →
      |d * lengthMod δ (S f) (S ξ) - deg ξ * (size δ - size (δ ⊓ κ f))| ≤ ε * deg ξ := by
  have test {g} (hg : IsTestDivisor g) (o : Off g) : ∀ᶠ d in atTop, ∀ {S : (Pt K → ℝ) → G.Sub}, IsCurve V Q d S →
      ∀ᶠ ξ in germs Q, ∀ δ : Λ, 0 ≤ δ →
        |d * lengthMod δ (S g) (S ξ) - deg ξ * (size δ - size (δ ⊓ κ g))| ≤ ε / 2 * deg ξ := by
    obtain ⟨C, t, hC⟩ := ((eventually_tame h.hasCurve hg).and (eventually_ge_atTop 1)).exists
    filter_upwards [h.thin C, relVal_eq G V Q o] with d H e S hS
    obtain ⟨θ, θ0, H⟩ := H hS t o.one_notMem _ (half_pos pos)
    filter_upwards [e hS, tame, narrow θ0] with ξ e tξ n δ hδ
    refine le_trans ?_ (H (.zero t.zero_le) (tξ.mono hC) n δ hδ)
    rw [zero_add, zero_add, right_one, lengthMod_eq, ← e, ← abs_neg]
    exact le_of_eq (by congr 1; ring)
  obtain ⟨g, g', hg, hg', o, o', le, ge, near⟩ := exists_sandwich h hf (half_pos pos)
  have k := kernel_mono h o hf le
  have k' := kernel_mono h hf o' ge
  filter_upwards [test hg o, test hg' o'] with d H H' S hS
  filter_upwards [H hS, H' hS, positive] with ξ H H' ξ0 δ hδ
  have a := mul_le_mul_of_nonneg_left (lengthMod_mono (le_refl δ) (hS.anti hg.isDivisor hf.isDivisor le) (le_refl (S ξ))) hS.pos.le
  have b := mul_le_mul_of_nonneg_left (lengthMod_mono (le_refl δ) (hS.anti hf.isDivisor hg'.isDivisor ge) (le_refl (S ξ))) hS.pos.le
  have c : size (δ ⊓ κ f) ≤ size (δ ⊓ κ g) + ε / 2 := by linarith [size_inf_le k δ, size_mono k']
  have e : size (δ ⊓ κ g') ≤ size (δ ⊓ κ f) + ε / 2 := by linarith [size_inf_le k' δ, size_mono k]
  exact abs_le.2 ⟨by linarith [(abs_le.1 (H' δ hδ)).1, mul_le_mul_of_nonneg_left e ξ0.le],
    by linarith [(abs_le.1 (H δ hδ)).2, mul_le_mul_of_nonneg_left c ξ0.le]⟩

theorem le_of_small (hf : Off f) (h0 : 0 ≤ q) (H : ∀ ε > 0, ∃ᶠ d in atTop, ∃ S : (Pt K → ℝ) → G.Sub, IsCurve V Q d S ∧
    ∀ᶠ ξ in germs Q, d * lengthMod q (S f) (S ξ) ≤ ε * deg ξ) : q ≤ κ f := by
  have := neBot h.hasCurve
  refine inf_eq_left.1 (Depth.eq_of_le_of_size_le inf_le_left (le_of_forall_pos_le_add fun ε pos => ?_))
  obtain ⟨d, ⟨S, hS, a⟩, b⟩ := ((H _ (half_pos pos)).and_eventually (lengthMod_near h hf (half_pos pos))).exists
  obtain ⟨ξ, a, b, ξ0⟩ := (a.and ((b hS).and positive)).exists
  exact le_of_mul_le_mul_left (by linarith [(abs_le.1 (b q h0)).1]) ξ0

theorem le_of_below (hf : Off f) (hD : IsDivisor D) (le : ∀ᶠ ξ in germs Q, ξ ≤ D) (h0 : 0 ≤ q)
    (H : ∃ᶠ d in atTop, ∃ S : (Pt K → ℝ) → G.Sub, IsCurve V Q d S ∧ (S f).red q ≤ (S D).red q) : q ≤ κ f :=
  le_of_small h hf h0 fun ε pos => H.mono fun d ⟨S, hS, H⟩ => ⟨S, hS, by
    filter_upwards [le, tame, positive] with ξ le t ξ0
    rw [lengthMod_eq_zero_iff.2 (H.trans (Bundle.Sub.red_mono (hS.anti t.isDivisor hD le) _)), mul_zero]
    positivity⟩

theorem frequently {p : ℝ → ((Pt K → ℝ) → G.Sub) → Prop} (H : ∀ᶠ d in atTop, ∀ {S}, IsCurve V Q d S → p d S) :
    ∃ᶠ d in atTop, ∃ S, IsCurve V Q d S ∧ p d S :=
  ((H.and (eventually_gt_atTop 0)).mono fun _ H => (h.hasCurve.exists_curve H.2).imp fun _ hS => ⟨hS, H.1 hS⟩).frequently

end Germs

end FontaineMazurTheory.Local.Kernel
