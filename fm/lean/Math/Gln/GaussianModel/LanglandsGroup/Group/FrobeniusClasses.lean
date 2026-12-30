import Gln.GaussianModel.LanglandsGroup.Group.LieQuotients
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology
open Maass.Legs (CoverPoint Restricts)

variable {L Ω : Lin} [World L] [Tensor Ω] {Θ : Integers.Theta L} {Y Z : Flow} {N : Cover Θ Z} {M : Cover Θ Y} {p : Nat.Primes} {z u : Z}
  {H : Type} [Group H] [TopologicalSpace H] {ι : Type} [Finite ι] {ℓ : ℝ}

theorem hasLength_base_iff (x : CoverPoint N Ω) : Flow.line.HasLength x.base.periods ℓ ↔ Z.HasLength x.periods ℓ :=
  ⟨fun l => ⟨l.pos, l.mem.elim fun _ h => h.2 ▸ x.mem_periods_base.1 h.1, fun u m => l.dvd (Z.toLine u) (x.mem_periods_base.2 ⟨u, m, rfl⟩)⟩,
    x.hasLength_base⟩

theorem exists_point_below {f} (r : Restricts N M f) (x : CoverPoint N Ω) (l : Z.HasLength x.periods ℓ) :
    ∃ y : CoverPoint M Ω, Y.HasLength y.periods ℓ ∧ ∀ u ∈ x.periods, f u ∈ y.periods :=
  ⟨x.restrict M.act.constants_le le_rfl r.le, (hasLength_base_iff _).1 (x.hasLength_base l),
    fun u m ι _ X a => (congrArg (x ·) (r.act_eq u a)).trans (m ι X (r.le a))⟩

namespace IsFrobenius

theorem conj (h : IsFrobenius N p z) (g : Z) : IsFrobenius N p (g * z * g⁻¹) := by
  obtain ⟨pos, Ω, _, x, m, l⟩ := h
  let y : CoverPoint N Ω := x.comp (.ofPEmb (N.act g).toPartialRankEmbedding N.act.constants_le (N.act g).map_perm)
    (fun _ _ _ n => (congrArg (Neutral ·) (N.act.const g n)).mpr n) fun _ _ _ => N.act.mem g
  have k : g * z * g⁻¹ ∈ y.periods := fun ι _ X a =>
    show x (N.act g _) = x (N.act g X) by simpa [a] using m ι _ (N.act.mem g a)
  refine ⟨by simpa, Ω, _, y, k, l.pos, ⟨_, k, by simpa⟩, fun u n => ?_⟩
  simpa using l.dvd (g⁻¹ * u * g) fun ι _ X a => by
    simpa [a, N.act.one_apply] using show x (N.act g _) = x (N.act g _) from n ι _ (N.act.mem g⁻¹ a)

theorem of_isConj (h : IsFrobenius N p z) (c : IsConj z u) : IsFrobenius N p u := (isConj_iff.1 c).elim fun g e => e ▸ h.conj g

theorem restrict {f} (h : IsFrobenius N p z) (r : Restricts N M f) : IsFrobenius M p (f z) :=
  have ⟨Ω, _, x, m, l⟩ := h.point
  have ⟨y, l, k⟩ := exists_point_below r x l
  ⟨(r.pos_eq z).trans h.pos, Ω, _, y, k z m, l⟩

end IsFrobenius

variable [Integers.Large L]

theorem hasLength_of_moves (pos : Z.pos z = Real.log p) (x : CoverPoint N Ω) (m : z ∈ x.periods) {X : L.Sub ι} (k : Θ.field X)
    (ne : x (N.act u X) ≠ x X) : Z.HasLength x.periods (Real.log p) :=
  x.hasLength p.2 m pos fun h => (h (Z.pos u)).elim fun _ h => ne (N.apply_eq N.toAbove h.2 k ▸ h.1 ι X (N.le k))

theorem hasLength_of_ne (pos : Z.pos z = Real.log p) (x : CoverPoint N Ω) (m : z ∈ x.periods) {s t} (ne : x (Θ.A s) ≠ x (Θ.A t)) :
    Z.HasLength x.periods (Real.log p) := hasLength_of_moves (u := Z.real (s - t)) pos x m (Θ.mem t) (by simpa [N.act_theta])

theorem IsFrobenius.of_ne (pos : Z.pos z = Real.log p) (x : CoverPoint N Ω) (m : z ∈ x.periods) {s t} (ne : x (Θ.A s) ≠ x (Θ.A t)) :
    IsFrobenius N p z := ⟨pos, Ω, _, x, m, hasLength_of_ne pos x m ne⟩

section
variable [Sheaves L] [Places L] (N)

theorem likely_ne {X X' : L.Sub ι} (x : N.field X) (x' : N.field X') (ne : X ≠ X') : ∀ᶠ v in likely Θ.primes, val v.2 X ≠ val v.2 X' :=
  ((N.unramified x x').eventually (lt_mem_nhds (dist_pos.2 ne))).mono fun _ => dist_pos.1

theorem likely_hasLength : ∀ᶠ x in likely Θ.primes, Z.HasLength (CoverPoint.place N x.2).periods (Real.log x.1) := by
  obtain ⟨s, t, ne⟩ := Θ.exists_ne
  filter_upwards [N.exists_period, likely_ne Θ.cover (Θ.mem s) (Θ.mem t) ne] with x ⟨u, m, e⟩ ne
  exact hasLength_of_ne e _ m ne

theorem likely_isFrobenius : ∀ᶠ x in likely Θ.primes,
    (∃ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1) ∧ ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → IsFrobenius N x.1 u :=
  (likely_hasLength N).mono fun x l => ⟨l.mem, fun _ m e => ⟨e, _, _, .place N x.2, m, l⟩⟩

theorem likely_unramified (lie : Z.Lie) : ∀ᶠ x in likely Θ.primes, (CoverPoint.place N x.2).Unramified := by
  obtain ⟨V, n, h⟩ := lie
  obtain ⟨A, a, -, i, -⟩ := N.exists_generator
  refine (N.asymptotic a i le_rfl (θ := 1) (by simpa [N.act.one_apply a] using tendsto_const_nhds) n).mono fun x k u m e => ?_
  exact (h ((CoverPoint.place N x.2).periods ⊓ Z.ker) fun u m => by simpa using k u m.1 (by simpa using m.2)).le ⟨m, e⟩

variable {N} in
theorem eventually_isFrobenius {Fr : Nat.Primes → Z} (pos : ∀ p, Z.pos (Fr p) = Real.log p)
    (h : ∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, IsConj (Fr x.1) u) : ∀ᶠ p in cofinite, IsFrobenius N p (Fr p) :=
  (exists_of_likely (h.and (likely_isFrobenius N))).mono fun p ⟨_, ⟨u, m, c⟩, _, k⟩ =>
    (k u m (by obtain ⟨g, rfl⟩ := isConj_iff.1 c; simp [pos])).of_isConj c.symm

end

variable (N) (π : Z →ₜ* H) (lie : NoSmallSubgroups H)
include lie

theorem eventually_periods : ∀ᶠ p : Nat.Primes in cofinite, ∀ ⦃Ω Ω' : Lin⦄ [Tensor Ω] [Tensor Ω'] (x : CoverPoint N Ω) (x' : CoverPoint N Ω'),
    Z.HasLength x.periods (Real.log p) → Z.HasLength x'.periods (Real.log p) →
      ∀ z ∈ x.periods, ∀ z' ∈ x'.periods, Z.pos z' = Z.pos z → ∃ g, π z' = π (g * z * g⁻¹) := by
  obtain ⟨Y, M, q, ρ, lie, r, e⟩ := exists_factor N π lie
  refine (exists_of_likely ((likely_hasLength M).and (likely_unramified M lie))).mono fun p ⟨v, l, free⟩ Ω Ω' _ _ x x' k k' z m z' m' pos => ?_
  have key {Ω : Lin} [Tensor Ω] (x : CoverPoint N Ω) (k : Z.HasLength x.periods (Real.log p)) {z} (m : z ∈ x.periods) :
      ∃ g, g⁻¹ * q z * g ∈ (CoverPoint.place M v).periods := by
    obtain ⟨y, k, h⟩ := exists_point_below r x k
    exact ((CoverPoint.place M v).exists_conj y l free k).imp fun g i => (i _).2 (by simpa [mul_assoc] using! h z m)
  obtain ⟨g, a⟩ := key x k m
  obtain ⟨g', a'⟩ := key x' k' m'
  obtain ⟨c, hc⟩ := q.surjective (g' * g⁻¹)
  have := inv_mul_eq_one.1 (free _ (mul_mem (inv_mem a) a') (by simp [pos]))
  refine ⟨c, ?_⟩
  rw [← e, ← e]; congr 1
  simpa [hc, mul_assoc] using (congrArg (g' * · * g'⁻¹) this).symm

theorem eventually_conj : ∀ᶠ p in cofinite, ∀ z z', IsFrobenius N p z → IsFrobenius N p z' → ∃ g, π z' = π (g * z * g⁻¹) :=
  (eventually_periods N π lie).mono fun _ h z z' ⟨e, _, _, x, m, l⟩ ⟨e', _, _, x', m', l'⟩ => h x x' l l' z m z' m' (e'.trans e.symm)

theorem eventually_unramified : ∀ᶠ p : Nat.Primes in cofinite, ∀ ⦃Ω : Lin⦄ [Tensor Ω] (x : CoverPoint N Ω),
    Z.HasLength x.periods (Real.log p) → ∀ u ∈ x.periods, Z.pos u = 0 → π u = 1 :=
  (eventually_periods N π lie).mono fun _ h _ _ x l u m e => by simpa using h x x l l 1 (one_mem _) u m (by simpa)

end LanglandsGroupTheory
