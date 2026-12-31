import Gln.GaussianModel.MaassForms.Defs.Representation
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

noncomputable section
namespace Maass.Representation
open GaussianFoundations GaussianFoundations.Integers Filter Topology Set Places
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {Q R : ℕ → Z → Prop} {d : ℕ}

theorem obeys_iff : FrobeniusObeys N Q ↔ ∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 ∧ Q x.1 u := by
  rw [likely_iff]; rfl

theorem obeys_mono (h : FrobeniusObeys N Q) (k : ∀ p u, Q p u → R p u) : FrobeniusObeys N R :=
  obeys_iff.2 ((obeys_iff.1 h).mono fun _ ⟨u, m, p, q⟩ => ⟨u, m, p, k _ _ q⟩)

def periodGroup (N : Cover Θ Z) (v : L.Place) : Subgroup Z where
  carrier := N.act.periods v
  one_mem' _ _ _ m := by rw [N.act.one_apply m]
  mul_mem' a b _ _ _ m := (N.act.val_mul b m _).trans (a _ _ m)
  inv_mem' {u} a _ _ _ m := by rw [← N.act.val_mul a m, inv_mul_cancel, N.act.one_apply m]

variable [Integers.Large L]

theorem exists_lie (ρ : Z →ₜ* Matrix (Fin d) (Fin d) ℝ) {P : ℕ → Matrix (Fin d) (Fin d) ℝ → Prop} (h : FrobeniusObeys N fun p u => P p (ρ u)) :
    ∃ (Z' : Flow) (M : Cover Θ Z') (f : Z.Hom Z') (ρ' : Z' →ₜ* Matrix (Fin d) (Fin d) ℝ),
      Z'.Lie ∧ (∀ z, ρ' (f z) = ρ z) ∧ FrobeniusObeys M fun p u => P p (ρ' u) := by
  obtain ⟨Z', q, π, lie, e, -, real⟩ := Motives.Onto.exists_lie (G := (Matrix (Fin d) (Fin d) ℝ)ˣ)
    ⟨ρ.toMonoidHom.toHomUnits, Units.continuous_iff.2 ⟨ρ.continuous, ρ.continuous.comp continuous_inv⟩⟩
    (open scoped Matrix.Norms.Frobenius in Galois.noSmallSubgroups_of_injective (Units.coeHom _) Units.continuous_val Units.val_injective)
  let f : Z.Hom Z' := ⟨q.hom, q.surjective, q.pos_hom, real⟩
  let ρ' : Z' →ₜ* Matrix (Fin d) (Fin d) ℝ := .comp ⟨Units.coeHom _, Units.continuous_val⟩ π
  have e z : ρ' (f z) = ρ z := congrArg Units.val (e z)
  obtain ⟨M, field, act⟩ := N.exists_quotient f
  refine ⟨Z', M, f, ρ', lie, e, obeys_iff.2 ((obeys_iff.1 h).mono fun x ⟨u, m, p, k⟩ => ⟨f u, fun ι _ B b => ?_, by simpa, by rwa [e]⟩)⟩
  rw [act u b]
  exact m ι B (field.1 b).1

variable (N) in
theorem period_unique (lie : Z.Lie) : ∀ᶠ x in likely Θ.primes, InjOn Z.pos (N.act.periods x.2) := by
  obtain ⟨A, m, -, i⟩ := N.exists_primitive
  obtain ⟨V, n, small⟩ := lie
  filter_upwards [N.asymptotic m i le_rfl (θ := fun _ => 1) (by simpa [N.act.one_apply m] using tendsto_const_nhds) n] with x h u a w b e
  have := small (periodGroup N x.2 ⊓ Z.ker) fun g k => by simpa using h g k.1 (by simpa using k.2)
  rw [← inv_mul_eq_one, ← Subgroup.mem_bot, ← this]
  exact ⟨(periodGroup N x.2).mul_mem ((periodGroup N x.2).inv_mem a) b, by simp [e]⟩

theorem exists_classes (lie : Z.Lie) (h : FrobeniusObeys N Q) : ∃ (n : ℕ) (Fr : ℕ → Z), (∀ p, Z.pos (Fr p) = Real.log p) ∧
    Statement.HasLFunctions n (fun p => Zeros.toKer Z (Fr p)) ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∃ w, Q p (w * Fr p * w⁻¹) := by
  obtain ⟨_, _, _, _, _, _, -, -, -, k⟩ := (fieldOfIntegers.2 L Θ).1.cover
  obtain ⟨_, _, n, Fr, -, -, -, -, -, ⟨_, -, -, o⟩, conj, euler⟩ := k N lie
  have : ∀ᶠ x in likely Θ.primes, ∃ w, Q x.1 (w * Fr x.1 * w⁻¹) := by
    filter_upwards [obeys_iff.1 h, period_unique N lie, (likely_iff (Q := fun x => ∃ u ∈ N.act.periods x.2, IsConj (Fr x.1) u)).2 conj]
      with x ⟨u, m, p, q⟩ i ⟨u', m', c⟩
    obtain ⟨w, rfl⟩ := isConj_iff.1 c
    exact ⟨w, i m m' (by simp [p, o.pos]) ▸ q⟩
  exact ⟨n, Fr, o.pos, euler, (eventually_prime (exists_of_likely this)).mono fun _ h p => (h p).choose_spec⟩

theorem exists_return (ρ : Z →ₜ* Matrix (Fin d) (Fin d) ℝ) (orth : ∀ z, ρ z⁻¹ = star (ρ z)) {V} (n : V ∈ 𝓝 1) : ∃ᶠ t in atTop, ρ (Z.real t) ∈ V := by
  have u z : ρ z * star (ρ z) = 1 := by simp [← orth, ← map_mul]
  have : FirstCountableTopology (Matrix (Fin d) (Fin d) ℝ) := inferInstanceAs (FirstCountableTopology (Fin d → Fin d → ℝ))
  obtain ⟨x, -, f, mono, l⟩ := (isCompact_closedBall (0 : ℝ) 1).matrix.tendsto_subseq (x := fun k : ℕ => ρ (Z.real k))
    fun k i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary (Matrix.mem_unitaryGroup_iff.2 (u _)) i j)
  have one : x * star x = 1 := tendsto_nhds_unique (l.mul l.star) (by simp [u])
  have l := one ▸ (l.comp (tendsto_id.atTop_add_atTop tendsto_id)).mul l.star
  refine (tendsto_atTop_mono (g := fun k : ℕ => (f (k + k) - f k : ℝ)) (fun k => ?_) tendsto_natCast_atTop_atTop).frequently
    ((l.eventually_mem n).frequently.mono fun k h => by simpa [Z.real_sub, div_eq_mul_inv, orth] using h)
  rw [le_sub_iff_add_le]
  exact_mod_cast mono.add_le_nat k k

theorem mem_of_obeys (lie : Z.Lie) (ρ : Z →ₜ* Matrix (Fin d) (Fin d) ℝ) (orth : ∀ z, ρ z⁻¹ = star (ρ z)) {S} (closed : IsClosed S)
    (conj : ∀ w z, ρ z ∈ S → ρ (w * z * w⁻¹) ∈ S) (h : FrobeniusObeys N fun _ u => ρ u ∈ S) (z : Z) : ρ z ∈ S := by
  by_contra n
  obtain ⟨U, a, V, b, s⟩ := mem_nhds_prod_iff.1 ((closed.preimage
    (by fun_prop : Continuous fun x : Z × Matrix (Fin d) (Fin d) ℝ => ρ x.1 * x.2)).compl_mem_nhds (x := (z, 1)) (by simpa))
  obtain ⟨r, r0, a⟩ := Metric.mem_nhds_iff.1 a
  have all : ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → ρ u ∈ S := by
    filter_upwards [obeys_iff.1 h, period_unique N lie] with x ⟨u, m, p, q⟩ i w m' p' using i m m' (p.trans p'.symm) ▸ q
  obtain ⟨t, v, u, _, m, c, l⟩ := ((exists_return ρ orth b).and_eventually (N.dense_periods lie (most_le_likely all) z r0)).exists
  obtain ⟨w, rfl⟩ := isConj_iff.1 c
  refine @s (w⁻¹ * (u * Z.real (-t)) * w, _) ⟨a ?_, v⟩ ?_
  · rw [Metric.mem_ball, ← dist_mul_left w, ← dist_mul_right _ _ w⁻¹]
    simpa [mul_assoc] using l
  · change ρ _ * ρ _ ∈ S
    rw [← map_mul, mul_assoc _ w, ← Z.real_comm t w]
    convert conj w⁻¹ u m using 2
    simp [mul_assoc, Z.real_neg]

end Maass.Representation
