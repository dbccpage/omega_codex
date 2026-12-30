import Gln.GaussianModel.RationalPoints.Curves.Defs
import Gln.GaussianModel.RationalPoints.Curves.EulerFactors
import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Integers Places Zeros
open Complex (I)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

theorem order_completedZeta_eq_zero {s : ℂ} (h : s.re ≠ 1 / 2) : analyticOrderNatAt completedRiemannZeta s = 0 := by
  rw [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (.inr (completedZeta_ne_zero (Join.weilBound ℚ).zeta h))]; rfl

variable (N) in
theorem likely_unramified (lie : Z.Lie) : ∀ᶠ x in likely Θ.primes,
    ∀ u ∈ N.act.periods x.2, ∀ u' ∈ N.act.periods x.2, Z.pos u = Z.pos u' → u = u' := by
  obtain ⟨V, n, h⟩ := lie
  obtain ⟨A, m, -, i⟩ := N.exists_primitive
  filter_upwards [N.asymptotic m i le_rfl (θ := fun _ => 1) (by simpa [N.act.one_apply m] using tendsto_const_nhds) n] with x k u a u' a' e
  let S : Subgroup Z := {
    carrier := N.act.periods x.2
    one_mem' := fun _ _ B b => by rw [N.act.one_apply b]
    mul_mem' := fun a a' _ _ B b => (N.act.val_mul a' b _).trans (a _ B b)
    inv_mem' := fun {u} a _ _ B b => by rw [← N.act.val_mul a b, inv_mul_cancel, N.act.one_apply b] }
  have t := h (S ⊓ Z.ker) fun z ⟨a, b⟩ => by simpa using k z a (by simpa using b)
  have : u⁻¹ * u' ∈ S ⊓ Z.ker := ⟨S.mul_mem (S.inv_mem a) a', by simp [Z.pos_mul, e]⟩
  rwa [t, Subgroup.mem_bot, inv_mul_eq_one] at this

theorem IsFrobenius.isConj (lie : Z.Lie) {Fr Fr'} (h : IsFrobenius N Fr) (h' : IsFrobenius N Fr') :
    ∀ᶠ p : Nat.Primes in cofinite, IsConj (Fr p) (Fr' p) := by
  have k {Fr} (h : IsFrobenius N Fr) : ∀ᶠ x in Integers.likely Θ.primes, ∃ u ∈ N.act.periods x.2, IsConj (Fr x.1) u := likely_iff.2 h.likely
  have pos {a b : Z} (c : IsConj a b) : Z.pos b = Z.pos a := by obtain ⟨c, rfl⟩ := isConj_iff.1 c; simp [Z.pos_mul]
  filter_upwards [exists_of_likely ((likely_unramified N lie).and ((k h).and (k h')))] with p ⟨v, e, ⟨u, a, c⟩, u', a', c'⟩
  obtain rfl := e u a u' a' (by rw [pos c, pos c', h.pos, h'.pos])
  exact c.trans c'.symm

theorem HasOrder.unique (lie : Z.Lie) {π : Irrep Z} {m m'} : HasOrder N π m → HasOrder N π m' → m = m' := by
  rintro ⟨Fr, _, _, F, f, l, e⟩ ⟨Fr', _, _, F', f', l', e'⟩
  refine Nat.cast_injective (e.symm.trans ((order_congr l l' (fun _ => π.unitary _) (fun _ => π.unitary _) ?_ (by simp)
    (by simp [Complex.ext_iff])).trans e'))
  filter_upwards [eventually_prime (f.isConj lie f')] with p h hp c
  obtain ⟨g, e : g * Fr p * g⁻¹ = Fr' p⟩ := isConj_iff.1 (h hp)
  rw [← e, π.phase_eq, mul_assoc, map_mul, ← smul_mul_assoc, Matrix.det_one_sub_mul_comm, mul_smul_comm, ← map_mul, inv_mul_cancel_right]

variable {L' : Lin} [World L'] [Sheaves L'] [Places L']

theorem _root_.GaussianFoundations.Curve.Arithmetic.spectral {c : Curve L' Z} (h : c.Arithmetic) : Nonempty c.Spectral := by
  have := Zeros.riemann (Join.weilBound ℚ).zeta
  obtain ⟨⟨C, box⟩, primes⟩ := h
  obtain ⟨κ, k⟩ := Cross.exists_crosses c.square
  obtain ⟨S, h⟩ := Cross.exists_solved k ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => by
    simpa using (Cross.orbits_point (c.place v) l).le_atom k (fun _ => l) l.pos q (Cross.weight_of_quadratic (C := c.square) box _)⟩⟩
  exact ⟨κ, S, h⟩

theorem _root_.GaussianFoundations.Integers.Realisation.orders (R : Realisation N L') (lie : Z.Lie) [R.curve.Spectral] : R.curve.spectrum.Orders N := by
  have := Zeros.riemann (Join.weilBound ℚ).zeta
  obtain ⟨p₀, Fr, pos, orbit, conj, -⟩ := R.exists_frobenius lie (R.arithmetic lie).zeros
  have h := R.curve.solved
  have frob : Frobenius (Curve.Spectral.κ R.curve) p₀ Fr := fun p prime le => by
    obtain ⟨v, e, -⟩ := orbit p prime le
    have s : R.curve.periods (R.curve.place v.place) = _ := v.stab_eq
    exact ⟨pos p, fun j q => pos p ▸ e ▸ h.frobenius v.pos (s ▸ Cross.orbits_point (R.curve.place v.place) (s ▸ Z.hasLength_zpowers v.pos)) q⟩
  intro π m
  obtain ⟨F, l, e⟩ := order_eq_m h.crosses h.gives h.integral frob π.ρ π.char_mem
  have a := l.holomorphic.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have o : HasOrder N π (analyticOrderNatAt F (1 / 2 - π.t * I)) := ⟨Fr, p₀, _, F, ⟨pos, (likely_iff.1 conj :)⟩, l,
    (Nat.cast_analyticOrderNatAt (a.analyticOrderAt_ne_top_of_isPreconnected (convex_halfSpace_re_gt 0).isPreconnected (x := 1) (by simp) (by simp)
      (by simp [analyticOrderAt_eq_zero.2 (.inr (mt (l.riemann 1 (by simp)) (by simp)))]))).symm⟩
  rw [show R.curve.spectrum.m π.unitaryFactor₂.char π.t = _ from (e π.t).symm, Nat.cast_inj]
  exact ⟨o.unique lie, (· ▸ o)⟩

variable (N) in
theorem existsUnique_hasOrder (lie : Z.Lie) (π : Irrep Z) : ∃! m, HasOrder N π m := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨_⟩ := (R.arithmetic lie).spectral
  exact existsUnique_of_exists_of_unique ((R.curve.solved.integral _ _).imp fun m => (R.orders lie π m).2) fun _ _ => HasOrder.unique lie

end GaussianFoundations.Points
