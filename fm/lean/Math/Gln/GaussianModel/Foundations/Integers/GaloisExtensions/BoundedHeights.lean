import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.Ultrapower

noncomputable section
namespace GaussianFoundations.Integers.Twist
open Lin.Sub Filter Topology Galois Criterion MeasureTheory
variable {L M M' Ω : Lin} [World L] [Tensor M] [Complete M] [Tensor M'] [Complete M'] [Tensor Ω] {ι : Type} [Finite ι] {C C' : ℝ}
  {G : Type} [Group G] [MetricSpace G] {D : Setting L M G} (Λ : Power M M') [Λ.Termwise] {s t : ℕ → ℝ}

theorem Setting.mem_of_star_of_mem_sup_twist_range [Theory] [IsTopologicalGroup G] [CompactSpace G] (l : ∀ n, t n ≤ 0) {Y : M'.Sub ι} (k : star Λ D.ρ.fixed Y)
    (m : (D.Kb Λ ⊔ (D.twist Λ t).range) Y) : D.Kb Λ Y := by
  obtain ⟨H, E, -, e⟩ := D.compositum _ (D.twist_mem Λ l)
  refine E.fixed_iff.2 ⟨m, fun h => ?_⟩
  obtain ⟨π, p⟩ := exists_termwise Λ Λ (D.ρ (h.1 ()))
  have fix {ι : Type} [Finite ι] {Y : M'.Sub ι} (k : star Λ D.ρ.fixed Y) : π Y = Y := by
    obtain ⟨X, x, rfl⟩ := (star_apply Λ).1 k
    simp only [p, D.ρ.fixed_apply.1 (x _)]
  have : D.Kb Λ ⊔ (D.twist Λ t).range ≤ agree (E h) (π.toPartialFieldEmb ⊤) := sup_le
    (fun _ _ X x => ⟨⟨E.le x, trivial⟩, ((E.fixed_iff.1 x).2 h).trans (fix (D.Kb_le_star_fixed Λ x)).symm⟩)
    ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨⟨SubField.sup_right (SitedFieldEmbedding.range_self _ X), trivial⟩, (e h X).trans (by simp [twist_apply, p])⟩)
  exact (this m).2.trans (fix k)

variable [MeasurableSpace G]

structure Frame (D : Setting L M G) (ι : Type) [Finite ι] where
  A : M.Sub ι
  u : Label M G
  S : Set Site
  normal : D.ρ.Normal u
  on : u.In (On S)
  off : On Sᶜ A
  δ : ℝ
  δ_pos : 0 < δ
  small (H : Subgroup G) : (∀ h ∈ H, ∫ g, dist (D.ρ h (D.ρ g A)) (D.ρ g A) ∂u.law ≤ 2 * δ) → H = ⊥

namespace Frame
variable (f : Frame D ι)

abbrev X (σ τ : SitedFieldEmbedding M Ω) : Ω.Sub ι := mix f.u (fun g => D.ρ g f.A) σ τ

def HasNearbyBoundedHeight (s t C : ℝ) : Prop := ∃ Y, D.HasExponentialHeightBound Y C ∧ dist (f.X (D.β s) (D.β t)) Y < f.δ

variable [CompactSpace G] [BorelSpace G]

theorem integrand : f.u.Integrand fun g => D.ρ g f.A := (Label.hasIntegral_of_continuous (D.ρ.continuous _) f.on fun g => (D.ρ g).on f.off).1

theorem HasNearbyBoundedHeight.flow {f : Frame D ι} {s t s' t' : ℝ} (h : f.HasNearbyBoundedHeight s t C) (r : ℝ) (a : s + r = s') (b : t + r = t') (l : C * Real.exp r ≤ C') :
    f.HasNearbyBoundedHeight s' t' C' := by
  obtain ⟨Y, y, d⟩ := h
  have : D.β r (f.X (D.β s) (D.β t)) = f.X (D.β s') (D.β t') := map_mix f.integrand ((D.β r).toPartialFieldEmb ⊤) (by simp [a]) (by simp [b])
  exact ⟨_, (y.flow r).mono l, by simpa [← this] using d⟩

theorem lim_X : Λ.lim (fun n => f.X (D.β (s n)) (D.β (t n))) = f.X (D.twist Λ s) (D.twist Λ t) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨r, U, d⟩ := exists_riemann f.integrand (half_pos hε)
  have := le_of_tendsto' (Λ.tendsto_dist _ _) fun n => (d (D.β (s n)) (D.β (t n))).le
  refine (dist_triangle_right _ _ _).trans ((add_le_add this ?_).trans (add_halves ε).le)
  simpa [Setting.twist_apply] using (d (D.twist Λ s) (D.twist Λ t)).le

variable [IsTopologicalGroup G]

theorem fixed_X (s t : ℝ) : D.ρ.fixed (f.X (D.β s) (D.β t)) := by
  have n : D.ρ.Normal (f.u.image (D.β t).toEmb) := fun g V m => by simp [f.normal g V m]
  simpa only [D.comm] using! n.fixed_integral (f.on.emb _) ((D.β s).on f.off)

variable [Theory]

theorem le_of_near (l : ∀ n, s n ≤ 0) (h : ∀ n, f.HasNearbyBoundedHeight (s n) (t n) C) : (D.twist Λ s).range ≤ D.Kb Λ ⊔ (D.twist Λ t).range := by
  choose Y y d using h
  replace d := le_of_tendsto' (Λ.tendsto_dist _ _) fun n => (d n).le
  rw [f.lim_X Λ] at d
  obtain ⟨H, E, -, e⟩ := D.compositum (D.twist Λ s) (F := D.Kb Λ ⊔ (D.twist Λ t).range) fun _ _ _ x => SubField.sup_left (D.twist_mem Λ l x)
  have ms {ι : Type} [Finite ι] (B : M.Sub ι) := SubField.sup_right (F := D.Kb Λ ⊔ (D.twist Λ t).range) ((D.twist Λ s).range_self B)
  have mt (B : M.Sub ι) := E.fixed_iff.1 (SubField.sup_right ((D.twist Λ t).range_self B))
  have mY := E.fixed_iff.1 (SubField.sup_left (D.Kb_lim_of_height_bound Λ y))
  have bot := f.small (H.map (Pi.evalMonoidHom _ ())) <| by
    rintro _ ⟨h, m, rfl⟩
    have a := (E ⟨h, m⟩).dist_eq (mix_mem f.integrand ms (mt · |>.1)) mY.1
    rw [mY.2, map_mix f.integrand (E ⟨h, m⟩) (σ' := (D.twist Λ s).comp (D.ρ (h ()))) (fun B => ⟨ms B, e _ B⟩) fun B => (mt B).imp_right (· _)] at a
    have := (dist_triangle_right _ _ _).trans (add_le_add (a.trans_le d) d)
    rw [(hasIntegral_mix f.integrand _ _).dist_eq (hasIntegral_mix f.integrand _ _)] at this
    simpa [two_mul] using this
  refine (SitedFieldEmbedding.range_le _).2 fun _ _ B => E.fixed_iff.2 ⟨ms B, fun h => ?_⟩
  rw [e, show h.1 () = 1 from (Subgroup.eq_bot_iff_forall _).1 bot _ ⟨h, h.2, rfl⟩, D.ρ.one_apply]

theorem mem_of_le (l : ∀ n, t n ≤ 0) (h : (D.twist Λ s).range ≤ D.Kb Λ ⊔ (D.twist Λ t).range) :
    D.Kb Λ (Λ.lim fun n => f.X (D.β (s n)) (D.β (t n))) :=
  D.mem_of_star_of_mem_sup_twist_range Λ l (star_lim Λ fun _ => f.fixed_X _ _) <| f.lim_X Λ ▸
    mix_mem f.integrand (fun B => h (SitedFieldEmbedding.range_self _ B)) fun B => SubField.sup_right (SitedFieldEmbedding.range_self _ B)

include Λ

theorem triangle : ∃ C ≥ 1, ∀ s ≤ 0, ∀ r ≤ 0, ∀ t ≤ 0, f.HasNearbyBoundedHeight s r 1 → f.HasNearbyBoundedHeight r t 1 → f.HasNearbyBoundedHeight s t C := by
  by_contra! h
  choose s hs r hr t ht a b no using fun n : ℕ => h (n + 1) (by simp)
  obtain ⟨Y, ⟨C, y⟩, d⟩ := D.exists_bounded_near_of_Kb_lim Λ (f.mem_of_le Λ ht ((f.le_of_near Λ hs a).trans (sup_le le_sup_left (f.le_of_near Λ hr b)))) f.δ_pos
  obtain ⟨n, d, l⟩ := (d.and (Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop C))).exists
  exact no n ⟨Y n, (y n).mono (le_add_of_le_of_nonneg l zero_le_one), d⟩

theorem bounded : ∃ a > 0, ∃ C, ∀ n : ℕ, f.HasNearbyBoundedHeight 0 (-((n + 1) * a)) C := by
  obtain ⟨C, one, h⟩ := f.triangle Λ
  have low (C : ℝ) : ∃ a > 0, C * Real.exp (-a) ≤ 1 :=
    ((eventually_gt_atTop 0).and ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).eventually_le_const (by simp))).exists
  obtain ⟨a, ha, la⟩ := low C
  obtain ⟨Y, ⟨H, y⟩, d⟩ := D.dense (f.fixed_X 0 (-a)) _ f.δ_pos
  obtain ⟨b, hb, lb⟩ := low H
  have first : f.HasNearbyBoundedHeight (-b) (-b - a) 1 := HasNearbyBoundedHeight.flow ⟨Y, y, d⟩ (-b) (by ring) (by ring) lb
  have (n : ℕ) : f.HasNearbyBoundedHeight (-b) (-b - (n + 1) * a) C := by
    induction n with
    | zero => exact first.flow 0 (by simp) (by simp) (by simpa)
    | succ n i =>
      refine h _ (by linarith) _ (by linarith) _ ?_ first (i.flow (-a) (by ring) (by push_cast; ring) la)
      linarith [show 0 ≤ ((n + 1 : ℕ) + 1) * a by positivity]
  exact ⟨a, ha, _, fun n => (this n).flow b (by ring) (by ring) le_rfl⟩

end Frame

variable [CompactSpace G] [IsTopologicalGroup G] [Theory] (D)

theorem Setting.exists_frame [BorelSpace G] : ∃ (ι : Type) (_ : Finite ι), Nonempty (Frame D ι) := by
  obtain ⟨ι, _, A, -, free⟩ := ((Theory.out M).facts D.galExt D.rich).primitive D.lie
  obtain ⟨R, c, o⟩ := GaussianFoundations.exists_on A
  obtain ⟨u, S, d, n⟩ := (Theory.out M).exists_normal D.galExt D.rich c
  obtain ⟨V, v, lie⟩ := D.lie
  have cont : Continuous fun p : G × G => dist (D.ρ p.1 (D.ρ p.2 A)) (D.ρ p.2 A) := by
    simp only [← D.ρ.mul_apply]; exact ((D.ρ.continuous A).comp (by fun_prop)).dist ((D.ρ.continuous A).comp continuous_snd)
  obtain ⟨δ, pos, l⟩ := ((isOpen_interior (s := V)).isClosed_compl.preimage continuous_fst).isCompact.exists_forall_le' cont.continuousOn (a := 0)
    fun p m => dist_pos.2 fun e => m <| by
      have : p.2 * p.1 * p.2⁻¹ = 1 := free _ (show D.ρ _ A = A by rw [D.ρ.mul_apply, D.ρ.mul_apply, e, D.ρ.inv_apply_apply])
      exact conj_eq_one_iff.1 this ▸ mem_interior_iff_mem_nhds.2 v
  refine ⟨ι, _, ⟨A, u, S, fun g _ m => n.normal g m, n.on, On.compl o d.symm, δ / 3, by positivity, fun H k => lie H fun h m => ?_⟩⟩
  by_contra out
  have := u.prob
  have i := integral_mono (μ := u.law) (integrable_const δ) ((cont.comp (.prodMk_right h)).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun g => l (h, g) fun i => out (interior_subset i)
  simp only [integral_const, probReal_univ, one_smul, Function.comp_apply] at i
  linarith [k h m]

omit [MeasurableSpace G] in
theorem Setting.exists_low : ∃ t : ℕ → ℝ, (∀ n, t n ≤ 0) ∧ Tendsto t atTop atBot ∧ (diag Λ).range ≤ D.Kb Λ ⊔ (D.twist Λ t).range := by
  borelize G
  obtain ⟨ι, _, ⟨f⟩⟩ := D.exists_frame
  obtain ⟨a, ha, C, h⟩ := f.bounded Λ
  have e : diag Λ = D.twist Λ fun _ => 0 := SitedFieldEmbedding.ext (by simp [diag_apply, twist_apply])
  exact ⟨_, fun n => neg_nonpos.2 (by positivity),
    tendsto_neg_atTop_atBot.comp ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const ha),
    e ▸ f.le_of_near Λ (fun _ => le_rfl) h⟩

end GaussianFoundations.Integers.Twist
