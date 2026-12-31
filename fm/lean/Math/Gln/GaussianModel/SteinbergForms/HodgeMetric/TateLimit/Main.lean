import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.Limit

noncomputable section

namespace SteinbergForms.Cover

open GaussianFoundations GaussianFoundations.Laurent Filter Submodule Topology

theorem pos_add {a b : Width} (p : a.Pos) (q : b.Pos) : (a + b).Pos := fun i => add_pos (p i) (q i)

theorem exists_linear {f : Width → Width} (add : ∀ a b, a.Pos → b.Pos → f (a + b) = f a + f b) (nn : ∀ a, a.Pos → 0 ≤ f a) :
    ∃ φ : Width →L[ℝ] Width, Monotone φ ∧ ∀ a, a.Pos → φ a = f a := by
  have (a : Width) : ∃ c : Width, c.Pos ∧ (a + c).Pos :=
    ⟨fun i => |a i| + 1, fun _ => by positivity, fun i => by dsimp; linarith [neg_abs_le (a i)]⟩
  choose c p q using this
  have key (a b : Width) (r : b.Pos) (s : (a + b).Pos) : f (a + c a) - f (c a) = f (a + b) - f b := by
    rw [sub_eq_sub_iff_add_eq_add, ← add _ _ (q a) r, ← add _ _ s (p a), add_right_comm]
  let φ : Width →+ Width := .mk' (fun a => f (a + c a) - f (c a)) fun a b => by
    rw [key _ _ (pos_add (p a) (p b)) (add_add_add_comm a .. ▸ pos_add (q a) (q b)), add_add_add_comm, add _ _ (q a) (q b), add _ _ (p a) (p b)]
    abel
  have e (a) (h : a.Pos) : φ a = f a := by simp [φ, add _ _ h (p a)]
  have k : Continuous φ := φ.continuous_of_isBounded_nhds_zero (
      set_pi_mem_nhds Set.finite_univ (s := fun _ => Set.Ioo (-1) 1) fun _ _ => Ioo_mem_nhds (by simp) (by simp)) <|
    (Metric.isBounded_Icc (-φ 1) (φ 1)).subset <| Set.image_subset_iff.2 fun a m => by
      have r : (a + 1).Pos := fun i => by dsimp; linarith [(m i trivial).1]
      have s : (1 - a).Pos := fun i => by dsimp; linarith [(m i trivial).2]
      exact ⟨neg_le_iff_add_nonneg.2 (by rw [← map_add, e _ r]; exact nn _ r), sub_nonneg.1 (by rw [← map_sub, e _ s]; exact nn _ s)⟩
  refine ⟨φ.toRealLinearMap k, (monotone_iff_map_nonneg φ).2 fun a h => ?_, e⟩
  refine ge_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto' (f := fun s => φ (a + both s)) (by fun_prop) 0 _
    (congrArg φ (add_zero a))).mono_left inf_le_left) (eventually_mem_nhdsWithin.mono fun s m => ?_)
  have r : (a + both s).Pos := fun i => add_pos_of_nonneg_of_pos (h i) m
  exact (e _ r).ge.trans' (nn _ r)

namespace Host

variable {R : Type} [MeanField R] {α : Type*} [MulAction Laurent.Sym α] {z : α} {H : Host R} {L E : H.Line} {f p q r : R} {Ψ Φ Θ : Width}

namespace Triv

theorem form (t : H.Triv L Ψ q) (m : H.Mult E Φ p) (h : f ∈ H.Hom L E) : p * f * q⁻¹ ∈ H.S (Φ - Ψ) := t.dvd (m.comp h)

theorem le (t : H.Triv L Ψ q) (m : H.Mult L Φ p) (u : IsUnit p) : Ψ ≤ Φ := fun i =>
  sub_nonneg.1 (H.nonneg (t.dvd m) (u.mul (isUnit_inv t.unit)).ne_zero i)

theorem mono (t : H.Triv L Ψ q) (s : H.Triv E Φ p) (l : H.IsLine L) (l' : H.IsLine E) (w : H.width L ≤ H.width E) : Ψ ≤ Φ :=
  have ⟨_, m, u⟩ := H.exists_unit' l l' w
  t.le (s.mult.comp m) (s.unit.mul u)

theorem smul (t : H.Triv L Ψ q) (g : Laurent.Sym) : H.Triv (g • L) Ψ (g • q) := by
  have mult {L Ψ q} (g : Laurent.Sym) (m : H.Mult L Ψ q) : H.Mult (g • L) Ψ (g • q) := fun t h => by
    simpa [smul_mul'] using H.smul_mem g (m (g⁻¹ • t) (by simpa using H.smul_hom g⁻¹ h))
  refine ⟨t.unit.map (MulSemiringAction.toRingHom _ _ g), mult g t.mult, fun {Θ p} m => ?_, fun ε e => ?_⟩
  · simpa [smul_mul', perm_inv] using H.smul_mem g (t.dvd (Θ := Θ) (p := g⁻¹ • p) (by simpa using mult g⁻¹ m))
  · obtain ⟨s, m, a, b⟩ := t.gen ε e
    refine ⟨g • s, Submodule.mul_induction_on m 
      (fun _ a _ b => by rw [smul_mul']; exact mul_mem_mul (by simpa using H.smul_hom g a) (H.smul_mem g b))
      fun _ _ a b => by rw [smul_add]; exact add_mem a b, ?_⟩
    rw [← smul_mul', MeanField.norm_smul]; exact ⟨H.smul_mem g a, b⟩

theorem add (t : H.Triv L Ψ q) (s : H.Triv E Φ p) (k : H.Triv (L * E) Θ r) (l : H.IsLine L) (l' : H.IsLine E) (w : (H.width L).Pos)
    (w' : (H.width E).Pos) (d : L ⫫ E) (a : L ⫫ p) : Θ = Ψ + Φ := by
  refine (k.le (t.mult.mul s.mult l l' w w' d a) (t.unit.mul s.unit)).antisymm <| le_sub_iff_add_le.1 <|
    t.le (H.mult_of_fresh l w (apart_prod.2 ⟨d, a⟩) fun x m b => ?_) (k.unit.mul (isUnit_inv s.unit))
  obtain ⟨_, _⟩ := apart_prod.1 b
  rw [mul_assoc, comm _ x, ← mul_assoc]
  exact s.form k.mult (H.twist m l')

end Triv

theorem HasLimits.exists_pullback (lim : H.HasLimits) : ∃ φ : Width →L[ℝ] Width, Monotone φ ∧
    ∀ L, H.IsLine L → (H.width L).Pos → ∃ q, H.Triv L (φ (H.width L)) q := by
  have (w : Width) (p : w.Pos) : ∃ Ψ, ∀ L, H.IsLine L → H.width L = w → ∃ q, H.Triv L Ψ q := by
    obtain ⟨E, l', rfl⟩ := H.exists_line' w
    obtain ⟨Ψ, _, s⟩ := lim.exists_triv l' p
    refine ⟨Ψ, fun L l e => ?_⟩
    obtain ⟨Φ, q, t⟩ := lim.exists_triv l (e ▸ p)
    exact ⟨q, (t.mono s l l' e.le).antisymm (s.mono t l' l e.ge) ▸ t⟩
  choose! f h using this
  obtain ⟨φ, m, e⟩ := exists_linear (f := f) (fun a b pa pb => by
    obtain ⟨E, l', rfl⟩ := H.exists_line' b
    obtain ⟨p, s⟩ := h _ pb E l' rfl
    obtain ⟨L, l, rfl, d⟩ := H.exists_line a (E, p)
    obtain ⟨d, d'⟩ := apart_prod.1 d
    obtain ⟨q, t⟩ := h _ pa L l rfl
    obtain ⟨r, k⟩ := h _ (pos_add pa pb) _ (H.isLine_mul l l' d) (by simp)
    exact t.add s k l l' pa pb d d') fun a pa => by
    obtain ⟨L, l, rfl⟩ := H.exists_line' a
    obtain ⟨q, t⟩ := h _ pa L l rfl
    obtain ⟨s, m, u⟩ := H.exists_unit' H.isLine_one l fun i => by simpa using (pa i).le
    exact H.nonneg (t.mult s m) (t.unit.mul u).ne_zero
  exact ⟨φ, m, fun L l p => e _ p ▸ h _ p L l rfl⟩

end Host

end SteinbergForms.Cover
