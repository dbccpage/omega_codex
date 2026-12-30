import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.FrobeniusFixesType

namespace SteinbergRankThree.Gauss.Parabolic.Laws
open Filter Topology GaussianFoundations.Motives MulAction

variable [Datum] {p : ℕ} [Fact p.Prime] {s : Split ℚ_[p]} {ι : Qbar →+* PadicAlgCl p} {O : Set G} {T I : Type*} [TopologicalSpace T]
  [MulAction G T] [ContinuousSMul G T] [CompactSpace T] {τ : CMPoint → T} {f : I → C(T, ℝ)} {N : ℕ} {ζ : T} {γ k : G} (h : Laws s ι O τ f N)
include h

omit [ContinuousSMul G T] [CompactSpace T] in
theorem exists_meeting : ∃ R V, IsCompact V ∧ ∀ (j : ℕ) (tests : Finset I), ∀ Y ∈ typical s ι ⊓ divisible.comap (·.n),
    ∃ x ∈ Y, x.γ ∈ O ∩ elliptic s ∧ ∃ i i' : Fin R, i ≠ i' ∧ ∃ w ∈ strip s V (2 * j), ∃ w' ∈ strip s V (2 * j), ∀ t ∈ tests,
      |f t ((unip s i.1 0 * (slopeAt s ^ j * w * (slopeAt s ^ j)⁻¹)) • τ x.y) -
        f t ((unip s i'.1 0 * (slopeAt s ^ j * w' * (slopeAt s ^ j)⁻¹)) • τ x.y)| ≤ 1 / (j + 1) := by
  classical
  obtain ⟨γ₀, a, b, e⟩ := exists_elliptic h.integral h.unit
  obtain ⟨W, nbd, c, pos, many⟩ := h.many γ₀ b _ (inter_mem (h.nhds γ₀ a) (isClopen_elliptic.isOpen.mem_nhds e))
  obtain ⟨N', unit, jac⟩ := h.jacobian
  obtain ⟨R, V, cpt, jac⟩ := jac W nbd _ (half_pos pos)
  choose move moved using h.move
  refine ⟨R, V, cpt, fun j tests Y y => ?_⟩
  have m := pow_mem (slopeAt_mem (s := s)) j
  have t := (tendsto_move (ι := ι) m).inf (show Tendsto _ (divisible.comap (·.n)) (divisible.comap (·.n)) from tendsto_comap_iff.2 tendsto_comap)
  have small (i : Fin R) : unip s (((p ^ 3) ^ j * i : ℕ) : ℚ_[p]) 0 ∈ G.level N' :=
    unip_mem_level h.integral unit (IsUltrametricDist.norm_natCast_le_one ..) (by simp)
  obtain ⟨n, a, b⟩ := ((frequently_many (mem_map.1 (t y)) nbd pos many).and_eventually
    (jac (2 * j) (⟨_, small ·⟩) (tests.image (move (slopeAt s ^ j))) (1 / (j + 1)) (by positivity))).exists
  obtain ⟨_, ⟨x, ⟨o, y⟩, -, rfl⟩, i, i', ne, w, a, w', a', near⟩ := b _ (by exact slice_mono fun _ h => h.1.1) a
  have e (i : ℕ) (w) : (unip s i 0 * (slopeAt s ^ j * w * (slopeAt s ^ j)⁻¹)) • τ (x.move m).y =
      slopeAt s ^ j • τ (G.toGt (unip s (((p ^ 3) ^ j * i : ℕ) : ℚ_[p]) 0 * w) • x.y) := by
    have : unip s i 0 = slopeAt s ^ j * unip s (((p ^ 3) ^ j * i : ℕ) : ℚ_[p]) 0 * (slopeAt s ^ j)⁻¹ := by
      simp [slope_unip, (Fact.out : p.Prime).ne_zero]
    rw [Periodic.move_y, h.equivariant, h.equivariant, this]; simp only [mul_smul, inv_smul_smul]
  refine ⟨x.move m, y, ?_, i, i', ne, w, a, w', a', fun t k => by rw [e, e]; simpa only [moved] using near _ (Finset.mem_image_of_mem _ k)⟩
  rwa [Periodic.move_γ, ((mem_levi_iff_commute.1 x.levi).pow_right j).symm.mul_inv_cancel]

theorem exists_elliptic_limit : ∃ ζ ∈ limits s ι O τ, (∃ γ ∈ stabilizer G ζ, γ ∈ levi s ∧ γ ∈ elliptic s) ∧
    ∃ x ≠ 0, ∃ m ∈ levi s, ∃ m' ∈ levi s, m' * unip s x 0 * m ∈ stabilizer G ζ := by
  classical
  obtain ⟨R, V, cpt, key⟩ := h.exists_meeting
  generalize e : typical s ι ⊓ divisible.comap (·.n) = 𝓣 at key
  let α := ℕ × Finset I × Finset 𝓣.sets
  choose x mem o i i' ne w a w' a' near using fun a : α => key a.1 a.2.1 _ (a.2.2.eventually_all.2 fun A _ => eventually_mem_set.2 A.2)
  obtain ⟨𝒰, top⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop ×ˢ atTop : Filter (ℕ × Finset I × Finset 𝓣.sets))
  have j := tendsto_fst.mono_left top
  have t : Tendsto x 𝒰 𝓣 := fun A m =>
    ((tendsto_snd.snd.mono_left top).eventually_ge_atTop {⟨A, m⟩}).mono fun a l => mem a _ (Finset.singleton_subset_iff.1 l)
  replace t := t.mono_right e.ge
  have middle {w : α → G} (k : ∀ a, w a ∈ strip s V (2 * a.1)) :
      ∃ m ∈ levi s, Tendsto (fun a : α => slopeAt s ^ a.1 * w a * (slopeAt s ^ a.1)⁻¹) 𝒰 (𝓝 m) := by
    obtain ⟨_, b⟩ := exists_tendsto_mem 𝒰 cpt (f := w) fun a => (k a).1
    obtain ⟨_, c⟩ := exists_tendsto_mem 𝒰 cpt (f := fun a : α => slopeAt s ^ (2 * a.1) * w a * (slopeAt s ^ (2 * a.1))⁻¹) fun a => (k a).2
    exact tendsto_middle j b c
  obtain ⟨m, l, u⟩ := middle a
  obtain ⟨m', l', u'⟩ := middle a'
  obtain ⟨γ, v⟩ := exists_tendsto_mem 𝒰 h.compact (f := fun a => (x a).γ) fun a => (o a).1
  obtain ⟨ζ, z⟩ := exists_tendsto 𝒰 fun a => τ (x a).y
  obtain ⟨r, same⟩ := 𝒰.eventually_exists_iff.1 (.of_forall fun a => (⟨(i a, i' a), rfl, rfl⟩ : ∃ r : Fin R × Fin R, i a = r.1 ∧ i' a = r.2))
  have small : ∀ᶠ x in map x 𝒰, x.γ ∈ O := eventually_map.2 (.of_forall fun a => (o a).1)
  have e : (unip s r.1.1 0 * m) • ζ = (unip s r.2.1 0 * m') • ζ := h.separates _ _ fun t => sub_eq_zero.1 <| by
    have lim := (((f t).continuous.tendsto _).comp ((u.const_mul (unip s r.1.1 0)).smul z)).sub
      (((f t).continuous.tendsto _).comp ((u'.const_mul (unip s r.2.1 0)).smul z))
    refine tendsto_nhds_unique lim (squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp j))
    filter_upwards [same, (tendsto_snd.fst.mono_left top).eventually_ge_atTop {t}] with a e k
    simpa only [e.1, e.2, Function.comp, Real.norm_eq_abs] using! near a t (Finset.singleton_subset_iff.1 k)
  refine ⟨ζ, mem_limits (t.mono_right inf_le_left) small (tendsto_map' z), ⟨γ, h.smul_limit t small (tendsto_map' v) (tendsto_map' z),
    isClosed_levi.mem_of_tendsto v (.of_forall fun a => (x a).levi),
    isClopen_elliptic.isClosed.mem_of_tendsto v (.of_forall fun a => (o a).2)⟩, -r.2.1 + r.1.1, ?_, m, l, _, inv_mem l', ?_⟩
  · obtain ⟨a, e⟩ := same.exists
    simpa [neg_add_eq_zero, Fin.val_inj, e] using (ne a).symm
  · rw [← inv_smul_eq_iff, ← mul_smul, mul_inv_rev, ← mul_assoc, mul_assoc m'⁻¹, unip_inv, unip_mul, neg_add_cancel] at e; exact e

variable [T2Space T]

omit h [CompactSpace T] in
theorem isClosed_stabiliser (ζ : T) : IsClosed (stabilizer G ζ : Set G) := isClosed_eq (continuous_id.smul continuous_const) continuous_const

theorem exists_unip_limit : ∃ ζ ∈ limits s ι O τ, (∀ x y, unip s x y • ζ = ζ) ∧ ∀ k : G, k⁻¹ • ζ ∈ limits s ι O τ → IsParabolic s k := by
  obtain ⟨ζ, z, ⟨γ, a, b, c⟩, x, n, m, l, m', l', k⟩ := h.exists_elliptic_limit
  have e := mul_mem ((Subgroup.mem_normalizer_iff.1 (h.normalises z) _).1 k) (inv_mem k)
  have law {H : Type} [Group H] {a m m' : H} (u) (l : Commute m a) (l' : Commute m' a) :
      a * (m' * u * m) * a⁻¹ * (m' * u * m)⁻¹ = m' * (a * u * a⁻¹ * u⁻¹) * m'⁻¹ := by
    rw [show a * (m' * u * m) * a⁻¹ = a * m' * a⁻¹ * (a * u * a⁻¹) * (a * m * a⁻¹) by group, l.symm.mul_inv_cancel, l'.symm.mul_inv_cancel]; group
  rw [law _ (mem_levi_iff_commute.1 l) (mem_levi_iff_commute.1 l'), commutator_unip, conj_unip l'] at e
  have all := unip_mem (isClosed_stabiliser ζ) (h.normalises z) e
    (fun e => mul_ne_zero cube_ne n (eq_zero_of_unip (conj_eq_one_iff.1 ((conj_unip l').trans e)))) a b c
  obtain ⟨J, conj, laws⟩ := h.inertia
  refine ⟨ζ, z, all, fun k w => ?_⟩
  obtain ⟨closed, normal, -, C, cpt, bdd⟩ := laws _ w
  refine isParabolic_of_radical closed normal (fun x y => ?_) cpt bdd
  have m := (laws _ z).2.2.1 _ (mem_stabilizer_iff.1 (all (x / (((p : ℚ_[p]) ^ 3)⁻¹ - 1)) (y / (((p : ℚ_[p]) ^ 3)⁻¹ - 1))))
  rw [commutator_unip, mul_div_cancel₀ _ cube_ne, mul_div_cancel₀ _ cube_ne] at m
  simpa only [inv_inv] using conj k⁻¹ _ _ m

omit [T2Space T] in
theorem exists_fixed (m : γ ∈ G.level N) (l : γ ∈ levi s) :
    ∃ ζ : T, γ • ζ = ζ ∧ ∀ k ∈ levi s, k * γ * k⁻¹ ∈ G.level N → k • ζ ∈ limits s ι O τ := by
  have : (typical s ι ⊓ divisible.comap (·.n) ⊓ (𝓝 γ).comap (·.γ)).NeBot := inf_neBot_iff.2 fun Y y Y' ⟨V, v, sub⟩ => by
    obtain ⟨W, w, c, pos, many⟩ := h.many γ l V v
    obtain ⟨n, k⟩ := (frequently_many y w pos many).exists
    have := (Fact.out : p.Prime).pos
    obtain ⟨_, x, a, -⟩ := k.nonempty (by positivity)
    exact ⟨x, a.2, sub a.1⟩
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (typical s ι ⊓ divisible.comap (·.n) ⊓ (𝓝 γ).comap (·.γ))
  obtain ⟨t, g⟩ := (le_inf_iff.1 le).imp_right tendsto_iff_comap.2
  obtain ⟨ζ, z⟩ := exists_tendsto 𝒰 (τ ·.y)
  exact ⟨ζ, h.smul_limit t (g (h.nhds _ m)) g z, fun k a b => h.smul_mem (t.trans inf_le_left) a ((g.const_mul k).mul_const k⁻¹ (h.nhds _ b)) z⟩

theorem exists_limit : ∃ ζ, limits s ι O τ = {ζ} ∧ ∀ g : G, g • ζ = ζ ↔ IsParabolic s g := by
  obtain ⟨ζ, z, unip, par⟩ := h.exists_unip_limit
  have conj : ∀ ζ' ∈ limits s ι O τ, ∃ k ∈ G.level N ⊓ levi s, k • ζ = ζ' := fun ζ' w => by
    obtain ⟨u, m, rfl⟩ := h.conj _ z _ w
    obtain ⟨x, y, a, b⟩ := (par u⁻¹ (by rwa [inv_inv])).exists_levi h.integral h.unit
    exact ⟨_, inv_mem (Subgroup.mem_inf.2 ⟨mul_mem (a (inv_mem m)) (inv_mem m), b⟩), by rw [mul_inv_rev, mul_smul, unip_inv, unip, inv_inv]⟩
  have fix : G.level N ⊓ levi s ≤ stabilizer G ζ :=
    (isProfinite_level.anti inf_le_left).jordan (isClosed_stabiliser ζ) fun γ m => by
      obtain ⟨ζ', e, k⟩ := h.exists_fixed m.1 m.2
      obtain ⟨u, a, rfl⟩ := conj ζ' (by simpa using k 1 (one_mem _) (by simpa using m.1))
      exact ⟨u, a, by simp [mul_smul, e]⟩
  have one : ∀ ζ' ∈ limits s ι O τ, ζ' = ζ := fun ζ' w => by obtain ⟨k, a, rfl⟩ := conj ζ' w; exact fix a
  refine ⟨ζ, Set.eq_singleton_iff_unique_mem.2 ⟨z, one⟩, fun g => ⟨fun e => par g (by rwa [inv_smul_eq_iff.2 e.symm]), fun P => ?_⟩⟩
  obtain ⟨x, y, -, m⟩ := P.exists_levi h.integral h.unit
  obtain ⟨ζ', -, k⟩ := h.exists_fixed (one_mem _) (one_mem _)
  obtain rfl : ζ' = ζ := by simpa using one _ (k 1 (one_mem _) (by simp))
  simpa [mul_smul] using (one _ (k _ m (by simp))).trans (unip x y).symm

end SteinbergRankThree.Gauss.Parabolic.Laws
