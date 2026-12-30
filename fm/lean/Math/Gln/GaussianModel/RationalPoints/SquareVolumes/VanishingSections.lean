import Gln.GaussianModel.RationalPoints.SquareVolumes.MixedVolumes
import Gln.GaussianModel.RationalPoints.ProfileCalculus.Cutting
import Gln.GaussianModel.RationalPoints.TestFunctions.Main

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Topology Rules MeasureTheory
variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {L L' : Lin} [World L] [World L'] [Sheaves L] [Places L] {Z : Flow}
  {c : Curve L Z} {Λ : Flat c L'} {F G : Axis c} {Y : L'.Sub ι} {Y' : L'.Sub κ} {ψ d : Z → ℝ}

theorem Crossed.exists_optimal (h : Crossed Λ F G Y Y') : ∃ X X', Λ.Optimal X Y ∧ Λ.Optimal X' Y' ∧
    ∀ n, F.Off (X n) ∧ G.Off (X n) ∧ F.Off (X' n) ∧ G.Off (X' n) ∧ Indep (X n) (X' n) := by
  obtain ⟨-, T, -, t, -, -, o⟩ := h.indep.exists_countable
  obtain ⟨S, T, -, t, d, o, o'⟩ := h.indep.exists_countable
  obtain ⟨X, p, a⟩ := Λ.exists_optimal_off h.mem.1 h.mem.2 (t.union (F.countable.union G.countable))
    (by simpa only [Set.compl_union] using On.inter (On.mono o d.subset_compl_right) h.on)
  choose R l r e using id a
  obtain ⟨X', p', a'⟩ := Λ.exists_optimal_off h.mem'.1 h.mem'.2 ((Set.countable_iUnion r).union (F.countable.union G.countable))
    (by simp only [Set.compl_union]; exact On.inter (On.mono o' fun s m i => (Set.mem_iUnion.1 i).elim fun n i => l n i (.inl m)) h.on')
  refine ⟨X, X', p, p', fun n => ⟨⟨p.alg n, On.mono (a n) (by grind)⟩, ⟨p.alg n, On.mono (a n) (by grind)⟩, ⟨p'.alg n, On.mono (a' n) (by grind)⟩,
    ⟨p'.alg n, On.mono (a' n) (by grind)⟩, R n, ⟨R n, le_rfl, r n, e n⟩, On.mono (a' n) fun s m i => m (.inl (Set.mem_iUnion_of_mem n i))⟩⟩

theorem exists_crossed (h : Λ.Off F Y) (h' : Λ.Off F Y') (i : Indep Y Y') (w : ℝ) : ∃ G, w ≤ G.width ∧ Crossed Λ F G Y Y' := by
  obtain ⟨S, T, s, t, -, o, o'⟩ := i.exists_countable
  obtain ⟨G, l, d⟩ := Axis.exists_wide c ((s.union t).union F.countable) w
  simp only [Set.disjoint_union_left] at d
  exact ⟨G, l, ⟨h.1, h.2.1⟩, ⟨h'.1, h'.2.1⟩, On.inter h.2.2 (On.mono o d.1.1.subset_compl_right),
    On.inter h'.2.2 (On.mono o' d.1.2.subset_compl_right), i, d.2⟩

omit [Sheaves L] [Places L] in
theorem of_h0 {A : L.Sub ι} (b : Bdl A) {w r a : ℝ} (h : ∃ᶠ t in atTop, w * h0 ⊥ A t = r * t - a) : w * rk A = r ∧ w * ht A = a := by
  have p := (tendsto_sub_h0 b).const_mul w
  have e : w * rk A = r := by
    refine sub_eq_zero.1 (tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds ((p.sub_const a).div_atTop tendsto_id) ?_)
    exact (h.and_eventually (eventually_gt_atTop 0)).mono fun t h => eq_div_of_mul_eq h.2.ne' (by dsimp; linarith)
  exact ⟨e, tendsto_nhds_unique_of_frequently_eq p tendsto_const_nhds (h.mono fun t h => by linear_combination t * e - h)⟩

variable [c.Spectral] [c.spectrum.Growth]

variable (Λ ι) in
theorem exists_h0_Γ_K (s : Smooth ψ) (a : ℝ) : ∃ w, ∀ (F : Axis c) (Y : L'.Sub ι), w ≤ F.width → Λ.Off F Y → SlopesGe 0 ⊥ Y a → ∀ t ≥ comass ψ + 2,
    F.width * h0 ⊥ (Λ.Γ F Y ⊓ (Λ.emb (F.K ψ)).pow ι) t = ((F.width - mass ψ) * rk Y - ht Y) * (t - comass ψ) - c.spectrum.energy ψ * rk Y := by
  obtain ⟨a', m⟩ := Zeros.Spectrum.exists_margin (S := c.spectrum) s.adj.test one_pos
  refine ⟨mass ψ + a' - a, fun F Y l h g t r => ?_⟩
  obtain ⟨G, l', x⟩ := exists_crossed h (Class.top (ι := Unit) _) (by simp) t
  set K := G.K (Z.adj ψ) ⊓ G.T t with hK
  have k : Bdl K := G.bundle_kernel_inf_truncation s.adj t
  have k' := Λ.emb.bdl_iff.2 k
  have b : Bdl Y := h.2.1
  have o : On G.sites (Λ.emb K) := Λ.emb.on_iff.2 (by rw [hK]; in_class)
  have e : F.width * h0 ⊥ (Λ.Γ F Y ⊓ (Λ.emb (F.K ψ)).pow ι) t = G.width * h0 ⊥ (Y ⊓ (Λ.emb K).pow ι) F.width := by
    rw [← Λ.rk_Γ_T G (Class.inf _ (off_of_const (Λ.const_Γ F Y) x.on_Γ) (Class.pow _ ⟨Λ.K_emb (F.alg_K ψ), Λ.emb.bdl_iff.2 (F.bundle_kernel s),
      Λ.emb.on_iff.2 (F.on_K x.disjoint.subset_compl_right)⟩)) l',
      ← Λ.rk_Γ F (Class.inf _ h (Class.pow _ ⟨Λ.K_emb (by rw [hK]; in_class), k', On.mono o x.disjoint.subset_compl_left⟩)), mul_left_comm]
    simp only [Λ.Γ_inf, Lax.map_pow, hK, Hom.map_inf, x.Γ_K, x.symm.Γ_K, Λ.Γ_const G (Λ.const_Γ F Y) x.on_Γ, Axis.symm x.disjoint s.isOpen,
      Λ.Γ_const F (Λ.C_emb (G.const_T t)) (Λ.emb.on_iff.2 (G.on_T x.disjoint.subset_compl_left))]
    congr 3; ext; simp [forall_and, and_assoc]
  have i : Indep Y (Λ.emb K) := (On.indep_compl o x.off'.2.2).symm
  have p := adds_pow_sub (X' := ⊥) ⟨Bdl.bot, b, bot_le⟩ k'
  rw [bot_inf_eq] at p
  have q : SlopesGe 0 ⊥ (Λ.emb K) (-(mass ψ + a')) := by
    have := G.slopesGe_K s.adj m (w := t) (by simp; linarith) l'
    rw [slopesGe_iff ⟨Bdl.bot, ‹_›, bot_le⟩] at this ⊢
    have u := h0_sub_h1 ⊥ K (mass ψ + a')
    have v := h0_sub_h1 ⊥ (Λ.emb K) (mass ψ + a')
    rw [← tendsto_nhds_unique tendsto_const_nhds ((Λ.optimal_emb (by rw [hK]; in_class) k).tendsto_h0 _), Λ.emb.ht_eq k] at v
    simp at this u v ⊢; linarith
  have u := G.ht_K s.adj (w := t) (by simp; linarith) l'
  have v := G.rk_K_T s.adj.profile l'
  rw [max_eq_left (by simp; linarith)] at v
  rw [e, (p.ge g q).h0_eq p.isSubbundlePair_tensor (by linarith), ht_inf_pow b k', rk_inf_pow i, Λ.emb.ht_eq k]
  simp at u v ⊢; linear_combination (F.width * rk Y - ht Y) * v - rk Y * u

variable (Λ ι) in
theorem exists_ht_Γ_K (s : Smooth ψ) (a : ℝ) : ∃ w, ∀ (F : Axis c) (Y : L'.Sub ι), w ≤ F.width → Λ.Off F Y → SlopesGe 0 ⊥ Y a →
    let A := Λ.Γ F Y ⊓ (Λ.emb (F.K ψ)).pow ι
    let r := (F.width - mass ψ) * rk Y - ht Y
    Bdl A ∧ F.width * rk A = r ∧ F.width * ht A = r * comass ψ + c.spectrum.energy ψ * rk Y ∧ SlopesGe 0 ⊥ A (-(comass ψ + 2)) := by
  refine (exists_h0_Γ_K ι Λ s a).imp fun w h F Y l o g => ?_
  intro A r
  have h : ∀ t ≥ comass ψ + 2, F.width * h0 ⊥ A t = r * (t - comass ψ) - c.spectrum.energy ψ * rk Y := h F Y l o g
  have b : Bdl A := Bdl.inf (Λ.C_le_neutral (Λ.const_Γ F Y)).1 (Bdl.pow (Λ.emb.bdl_iff.2 (F.bundle_kernel s)))
  obtain ⟨u, v⟩ := of_h0 (w := F.width) (r := r) (a := r * comass ψ + c.spectrum.energy ψ * rk Y) b
    ((eventually_ge_atTop (comass ψ + 2)).frequently.mono fun t l => by linarith [h t l])
  refine ⟨b, u, v, (slopesGe_iff ⟨Bdl.bot, b, bot_le⟩).2 (le_of_mul_le_mul_left (le_of_eq ?_) F.width_pos)⟩
  have := h0_sub_h1 ⊥ A (comass ψ + 2)
  simp only [neg_neg, ht_bot, rk_bot] at this ⊢
  linear_combination h _ le_rfl - F.width * this + v - (comass ψ + 2) * u

variable {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] [Module k L'.M] [Scalars k L'] [Λ.emb.KeepsScalars k]

theorem exists_cutting (s : Smooth ψ) (compact : HasCompactSupport ψ) (f : Matrix (ι × κ) μ k) (cont : Continuous d)
    (one : ∀ z : Z.Seq, rk (mix f (Λ.tr z Y) Y') ≤ 1) (slope : ∀ (z : Z.Seq) t, h0 ⊥ (mix f (Λ.tr z Y) Y') t ≤ max (t - d z.lim) 0) :
    ∃ w, ∀ F G, Crossed Λ F G Y Y' → w ≤ F.width → w ≤ G.width →
      F.width * (h0 ⊥ (mix f (Λ.Γ F Y) Y') G.width - h0 ⊥ (mix f (Λ.Γ F Y) Y' ⊓ (Λ.emb (F.K ψ)).pow μ) G.width) ≤
        mass ψ * G.width - (∫ z, ψ z * d z) + (F.width - mass ψ) * comass ψ + c.spectrum.energy ψ := by
  obtain ⟨a', m⟩ := Zeros.Spectrum.exists_margin (S := c.spectrum) s.test one_pos
  obtain ⟨C, large, pos⟩ := ((eventually_gt_atTop (comass ψ + a')).and (eventually_gt_atTop 0)).exists
  obtain ⟨D, b⟩ := IsCompact.bddAbove_image compact cont.continuousOn
  refine ⟨max (mass ψ + 2) (C + D), fun F G h l l' => ?_⟩
  obtain ⟨X, X', p, p', o⟩ := h.exists_optimal
  have t := p.to_Γ F fun n => (o n).1.2
  have t' := p'.to_Γ G fun n => (o n).2.2.2.1.2
  have := F.width_pos
  have := G.width_pos
  let B (ε : ℝ) := mass ψ * (G.width + ε + ε * C) - (∫ z, ψ z * d z) + (1 + ε) * ((F.width - mass ψ) * comass ψ + c.spectrum.energy ψ) + 2 * F.width * ε
  refine (ge_of_tendsto (x := 𝓝[>] 0) ((by fun_prop : Continuous B).continuousWithinAt) (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => ?_)).trans
    (by simp [B, add_assoc])
  have u : ∀ᶠ n in hyperfilter ℕ, ∀ z ∈ tsupport ψ, rk (mix f (c.tr z (X n)) (X' n)) ≤ 1 + ε ∧
      h0 ⊥ (mix f (c.tr z (X n)) (X' n)) (G.width - C) ≤ G.width - C - d z + ε := Flow.Seq.uniformly compact fun z i => by
    have q : Λ.To (fun n => mix f (c.tr (z n) (X n)) (X' n)) (mix f (Λ.tr z Y) Y') := (((p.tr z).lim.left κ).sup (p'.lim.right ι)).limit_scalarComap f
    have v := slope z (G.width - C)
    rw [max_eq_left (by linarith [b ⟨_, i, rfl⟩, le_of_max_le_right l'])] at v
    filter_upwards [q.tendsto_rk.eventually_le_const ((one z).trans_lt (lt_add_of_pos_right _ e)),
      q.eventually_h0_lt (v.trans_lt (lt_add_of_pos_right _ (half_pos e))),
      ((cont.tendsto _).comp z.tendsto).eventually_le_const (lt_add_of_pos_right _ (half_pos e))] with n x y (w : d (z n) ≤ _)
    exact ⟨x, by linarith⟩
  have q : Λ.To (fun n => mix f (F.Γ (X n)) (G.Γ (X' n))) (mix f (Λ.Γ F Y) (Λ.Γ G Y')) := ((t.left κ).sup (t'.right ι)).limit_scalarComap f
  have q' : Λ.To (fun n => mix f (F.Γ (X n)) (X' n)) (mix f (Λ.Γ F Y) Y') := ((t.left κ).sup (p'.lim.right ι)).limit_scalarComap f
  obtain ⟨n, u, x, y⟩ := (u.and (((q.tendsto_rk.const_mul G.width).eventually_const_le (sub_lt_self _ e)).and
    ((q'.inf ((Λ.to_emb (F.K ψ)).pow μ)).eventually_h0_lt (w := G.width) (lt_add_of_pos_right _ e)))).exists
  obtain ⟨o₁, o₂, o₃, o₄, i⟩ := o n
  have dis := h.disjoint
  have v : G.width * rk (mix f (F.Γ (X n)) (G.Γ (X' n))) ≤ h0 ⊥ (mix f (F.Γ (X n)) (X' n)) G.width := by
    rw [← G.rk_Γ (by in_class)]; gcongr
    rw [mix, mix, G.Sections_scalarComap]
    exact scalarComap_mono f (le_trans (by simp [G.Γ_const (F.const_Γ (X n)) (by in_class)]) (Lax.sup_le ..))
  have cut := F.cutting s compact m (by linarith [le_of_max_le_left l]) le_rfl large o₁ (p.bdl n) o₃ (p'.bdl n) i f G.width fun z m => (u z m).1
  have int {g : Z → ℝ} (h : Continuous g) : Integrable fun z => ψ z * g z := (s.continuous.mul h).integrable_of_hasCompactSupport compact.mul_right
  have le : ∫ z, ψ z * (h0 ⊥ (mix f (c.tr z (X n)) (X' n)) (G.width - C) + (1 + ε) * C) ≤ mass ψ * (G.width + ε + ε * C) - ∫ z, ψ z * d z := by
    rw [mass, ← integral_mul_const, ← integral_sub (int continuous_const) (int cont)]
    refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (s.nonneg z) (add_nonneg (by simp) (by positivity)))
      ((int continuous_const).sub (int cont)) (.of_forall fun z => ?_)
    by_cases m : z ∈ tsupport ψ
    · simp only [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith [(u z m).2]) (s.nonneg z)
    · simp [image_eq_zero_of_notMem_tsupport m]
  simp only [F.T_width, inf_top_eq, show (⊤ : L.Sub Unit).pow μ = ⊤ by ext; simp, ← mix.eq_1] at cut
  rw [h.rk_mix] at x
  simp only [B]; nlinarith

end GaussianFoundations.Points.Square
