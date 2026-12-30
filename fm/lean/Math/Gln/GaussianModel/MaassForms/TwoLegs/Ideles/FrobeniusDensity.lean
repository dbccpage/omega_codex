import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.EulerProducts
import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section
namespace Maass.Legs.Transfer
open GaussianFoundations GaussianFoundations.Integers Filter Topology Frobenius
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {p : ℕ} {z : Z}

structure Frob (p : ℕ) (z : Z) : Prop where
  prime : p.Prime
  pos : Z.pos z = Real.log p
  period : ∃ v, (¬∀ t, ∃ u ∈ N.act.periods v, Z.pos u = t) ∧ ∃ u ∈ N.act.periods v, IsConj u z

variable (Θ) in
def Settings : Prop := ∀ ⦃Z : Flow⦄ (N : Cover Θ Z), ∃ κ, Setting N κ

variable {N} in
theorem Frob.mem_classes (h : Frob N p z) {κ H} (d : Decomposes N κ p H) : z ∈ Cross.classes H (Real.log p) := by
  obtain ⟨v, n, u, m, c⟩ := h.period
  obtain ⟨g, rfl⟩ := isConj_iff.1 c
  exact conj_mem_classes (d.periods v n u m (by simpa using h.pos)) g

variable [Integers.Large L]

theorem likely_finite : ∀ᶠ x in likely Θ.primes, ¬∀ t, ∃ u ∈ N.act.periods x.2, Z.pos u = t := by
  obtain ⟨s, t, ne⟩ := Θ.exists_ne
  have m (t) : N.field (Θ.A t) := N.le (Θ.mem t)
  filter_upwards [(N.unramified (m s) (m t)).eventually_ne (dist_ne_zero.2 ne)] with x n h
  obtain ⟨u, k, e⟩ := h (s - t)
  exact n (by rw [← k _ _ (m t), N.act_theta, e, add_sub_cancel, dist_self])

theorem dense_frob (s : Settings Θ) {w : Z} {V} (h : V ∈ 𝓝 w) {P : ℕ → Prop} (large : ∀ᶠ p in atTop, P p) :
    ∀ᶠ t in atTop, ∃ p z, P p ∧ Frob N p z ∧ z * Z.real (-t) ∈ V := by
  obtain ⟨A, a, B, b, l⟩ := mem_nhds_prod_iff.1 (continuous_mul.tendsto' (w, 1) w (mul_one w) h)
  obtain ⟨Z', f, lie, ker⟩ := exists_lie_hom b
  obtain ⟨M, mem, act⟩ := N.exists_quotient f
  obtain ⟨r, r0, ball⟩ := Metric.mem_nhds_iff.1 ((MonoidHom.isOpenMap_of_sigmaCompact (f : Z →* Z') f.surjective (map_continuous f)).image_mem_nhds a)
  refine (M.dense_periods lie (Q := fun u => ∃ p z, P p ∧ Frob N p z ∧ IsConj (f z) u) (most_le_likely ?_) (f w) r0).mono ?_
  · obtain ⟨κ, s⟩ := s M
    obtain ⟨W, n, triv⟩ := lie
    have := Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ large.and (s.small W n))
    filter_upwards [N.exists_period, likely_finite N, likely_finite M, likely_of_ae (Q := fun x => P x.1 ∧ (x.1.1.Prime → ∃ H, Decomposes M κ x.1 H ∧
      ∀ u ∈ H, Z'.pos u = 0 → u ∈ W)) (this.mono fun _ h => .of_forall fun _ => h)] with x ⟨z, m, e⟩ n n' ⟨q, dec⟩ u m' e'
    obtain ⟨H, dec, small⟩ := dec x.1.2
    obtain ⟨g, _, ⟨c, i, k, o, rfl⟩, rfl⟩ := exists_conj_pow (j := 1) (w := u)
      (dec.periods _ n' (f z) (fun _ _ X k => by rw [act _ k, m _ _ (mem.1 k).1]) (by simpa)) (by simpa using dec.periods _ n' u m' e')
    obtain rfl : i = 1 := (triv (H ⊓ Z'.ker) fun u k => small u k.1 (Z'.mem_ker.1 k.2)).le ⟨k, Z'.mem_ker.2 o⟩
    exact ⟨_, z, q, ⟨x.1.2, e, _, n, z, m, .refl z⟩, isConj_iff.2 ⟨g, by simp⟩⟩
  rintro t ⟨u, y, ⟨p, z, q, fr, c⟩, c', d⟩
  obtain ⟨g, rfl⟩ := f.surjective.exists.1 (isConj_iff.1 c)
  obtain ⟨k, rfl⟩ := f.surjective.exists.1 (isConj_iff.1 c')
  obtain ⟨x, m, e⟩ := ball (a := f (k⁻¹ * g * z * (k⁻¹ * g)⁻¹ * Z.real (-t))) <| by
    rw [Metric.mem_ball, ← dist_mul_left (f k), ← dist_mul_right _ _ (f k)⁻¹]
    simpa [mul_assoc, Z'.real_comm] using d
  obtain ⟨v, n, u, mu, c⟩ := fr.period
  refine ⟨p, k⁻¹ * g * z * (k⁻¹ * g)⁻¹, q, ⟨fr.prime, by simp [fr.pos]; ring, v, n, u, mu, c.trans (isConj_iff.2 ⟨_, rfl⟩)⟩, ?_⟩
  rw [← mul_inv_cancel_left x (_ * Z.real _)]
  exact l (a := (x, _)) ⟨m, ker _ (by rw [map_mul, map_inv]; exact inv_mul_eq_one.2 e)⟩

theorem eq_one_of_frob (s : Settings Θ) {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] {H : Subgroup Z}
    (o : IsOpen (H : Set Z)) (real : ∀ t, Z.real t ∈ H) {f : Z → G} (mul : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) (c : ∀ a ∈ H, ContinuousAt f a)
    (h : ∀ V ∈ 𝓝 1, ∀ᶠ p in atTop, ∀ z ∈ H, Frob N p z → f z ∈ V) {w} (m : w ∈ H) : f w = 1 := by
  by_contra n
  obtain ⟨V, v, l⟩ := exists_nhds_one_split4 (compl_singleton_mem_nhds (Ne.symm n))
  have one : f 1 = 1 := by simpa using mul 1 H.one_mem 1 H.one_mem
  have a : Tendsto (fun z => f w / f z) (𝓝 w) (𝓝 1) := div_self' (f w) ▸ tendsto_const_nhds.div' (c w m)
  have b : Tendsto f (𝓝 1) (𝓝 1) := one ▸ c 1 H.one_mem
  obtain ⟨t, ⟨p, z, x, fr, i, y⟩, p', z', x', fr', i', y'⟩ := ((dense_frob N s (inter_mem (o.mem_nhds m) (a v)) (h V v)).and
    (dense_frob N s (inter_mem (o.mem_nhds H.one_mem) (b v)) (h _ (inv_mem_nhds_one _ v)))).exists
  replace i := (H.mul_mem_cancel_right (real _)).1 i
  replace i' := (H.mul_mem_cancel_right (real _)).1 i'
  refine l y (x z i fr) (x' z' i' fr') y' ?_
  simp only [mul _ i _ (real _), mul _ i' _ (real _), Set.mem_singleton_iff]
  rw [mul_assoc, inv_mul_cancel_left, mul_assoc, div_mul_cancel]

end Maass.Legs.Transfer
