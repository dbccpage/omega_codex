import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.Riemann
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.MatrixCoefficients
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.ExplicitFormulas
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Frobenius

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Set hiding unit
open Filter Topology MeasureTheory Matrix Systems
open Zeros (URep toKer haar)
open Integers (placesOver PrimePlace)
open scoped Classical
variable {Z : Flow}

theorem exists_unitaryRep_char_eq [Calculus] {φ : Z.ker → ℂ} (h : IsChar ⊤ φ) (c : Continuous φ) : ∃ σ : URep Z, σ.char = φ ∘ toKer Z := by
  rw [← h.sum_pieces]
  refine Multiset.sum_induction (fun φ : Z.ker → ℂ => ∃ σ : URep Z, σ.char = φ ∘ toKer Z) _ (fun φ ψ ⟨σ, s⟩ ⟨ρ, r⟩ => ⟨σ.sum ρ, by rw [URep.sum_char, s, r]; rfl⟩)
    ⟨⟨Empty, 1, continuous_const, by simp, by simp⟩, by ext; simp [URep.char]⟩ fun u m => ?_
  have cont := continuous_of_mem_translates (h.mem_translates m) c
  obtain ⟨d, ρ, i, rfl⟩ := isIrr_of_mem m
  obtain ⟨σ, -, e, -⟩ := Zeros.exists_unitaryRep_trace_det_eq ⟨ρ.comp (Subgroup.topEquiv (G := Z.ker)).symm.toMonoidHom, continuous_matrix fun a b =>
    let ⟨_, m, e⟩ := entry_mem (isSemisimple_of_irreducible i) a b; (continuous_of_mem_translates m cont).congr fun g => e ⟨g, trivial⟩⟩
  exact ⟨σ, funext fun z => (e z).trans (char_of_mem ρ trivial).symm⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z)

def lift : Lift Z.ker where
  galois := T.galois.comp ⟨Z.ker.subtype, continuous_subtype_val⟩
  surjective := T.surjective.forall.2 fun z => ⟨toKer Z z, Packets.galois_phase T z⟩
  frob p := toKer Z (if h : p.Prime then T.cls ⟨p, h⟩ else 1)
  isFrobenius {p} h := by
    change Motives.IsFrobMod p (T.galois (Z.phase _))
    simpa [h] using Packets.isFrobMod_of_inClass (T := T) (p := ⟨p, h⟩) (z := T.cls ⟨p, h⟩) ⟨1, by simp⟩

theorem lift_galois (g) : (lift T).galois g = T.galois g := rfl

theorem lift_frob (p : Nat.Primes) : (lift T).frob p = toKer Z (T.cls p) := congrArg (toKer Z) (dite_eq_left p.2)

theorem exists_near {P : PrimePlace L → Prop} (h : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, P (p, v)) {z : Z} {V} (n : V ∈ 𝓝 z) :
    ∀ᶠ t in atTop, ∃ ω, P ω ∧ Z.real (-t) * T.θ ω ∈ V := by
  obtain ⟨f, one, zero, k, mem⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := z))
    (isOpen_interior (s := V ∩ {y | Z.pos z - 1 < Z.pos y})).isClosed_compl (disjoint_singleton_left.2 (not_not.2 (mem_interior_iff_mem_nhds.2
      (inter_mem n ((Z.continuous_pos.tendsto z).eventually_const_lt (sub_one_lt _))))))
  have supp {y} (n : f y ≠ 0) := interior_subset (not_not.1 (mt (@zero y) n))
  filter_upwards [(T.equidistributed f f.2 k).eventually_ne (f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z) k (fun y => (mem y).1)
    (by simp [one rfl])).ne', (eventually_cofinite.1 h).eventually_all.2 fun p _ => eventually_ge_atTop (Real.log p - Z.pos z + 1)] with t ne far
  contrapose! ne
  refine (tsum_congr fun p => mul_eq_zero_of_right _ (integral_eq_zero_of_ae ?_)).trans tsum_zero
  by_cases good : ∀ᵐ v ∂placesOver D p, P (p, v)
  · exact good.mono fun v h => by_contra fun n => ne _ h (supp n).1
  · exact .of_forall fun v => by_contra fun n => by have := (supp n).2; simp [T.pos_θ] at this; linarith [far p good]

instance : (lift T).IsDense := ⟨fun N g => Metric.mem_closure_iff.2 fun ε pos => by
  obtain ⟨t, ⟨p, v⟩, ⟨l, small, x, i⟩, near⟩ := (exists_near T
    (P := fun ω => N ≤ ω.1 ∧ ↑(T.inertia ω.1) ⊆ Metric.ball (1 : Z) (ε / 2) ∧ T.InClass ω.1 (T.θ ω)) (by
      filter_upwards [Motives.eventually_primes_iff.2 ((eventually_ge_atTop N).mono fun _ h _ => h),
        Packets.inertia_small T (Metric.ball_mem_nhds 1 (half_pos pos))] with p a b using (Packets.ae_inClass T p).mono fun _ c => ⟨a, b, c⟩)
    ((Zeros.continuous_toKer Z).tendsto' g g (by simp) (Metric.ball_mem_nhds g (half_pos pos)))).exists
  refine ⟨toKer Z (x * T.cls p * x⁻¹), ⟨p, l, p.2, lift_frob T p ▸ (toKer Z).map_isConj (isConj_iff.2 ⟨x, rfl⟩)⟩, ?_⟩
  refine (dist_triangle_left _ _ (toKer Z (T.θ (p, v)))).trans_lt ((add_lt_add (by simpa using near) ?_).trans_eq (add_halves ε))
  change dist (Z.phase _) (Z.phase _) < _
  rw [← dist_mul_left (Z.phase (x * T.cls p * x⁻¹))⁻¹, inv_mul_cancel, ← map_inv, ← map_mul, Z.phase_apply, T.pos_inertia p _ i]
  simpa using small i⟩

variable [Calculus] [Weights] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ}

variable {T} in
theorem matches_of_realises {U : Motive S ι} {w π} (h : T.Realises U w π) : ∃ ρ : (lift T).above k →ₜ* unitaryGroup (Fin U.d) ℂ,
    (lift T).Matches U.ρ ρ ∧ IsIrreducible (matrices ρ) ∧ ∀ g, ρ g = π ⟨g.1, g.1.2, g.2⟩ := by
  let e : (lift T).above k →ₜ* T.above k := ⟨.mk' (fun g => ⟨g.1, g.1.2, g.2⟩) fun _ _ => rfl, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨π.comp e, Motives.eventually_primes_iff.1 ?_,
    (isIrreducible_comp (e := e) (ρ := fun g => (π g).1) fun g => ⟨⟨⟨g, g.2.1⟩, g.2.2⟩, rfl⟩).2 h.irreducible, fun _ => rfl⟩
  obtain ⟨W, n, lie⟩ := Motives.Local.noSmall_unitary (ι := Fin U.d)
  obtain ⟨V, n, sub⟩ := (mem_nhds_subtype _ _ _).1 (π.continuous.tendsto' 1 1 (map_one π) n)
  filter_upwards [h.roots, Packets.inertia_small T n, Motives.eventually_primes_iff.2 (Links.eventually_good (S := S))] with p roots small good j g c
  have gal (z) : (lift T).galois (toKer Z z) = T.galois z := Packets.galois_phase T z
  obtain ⟨z, cls, eq⟩ : ∃ z, T.InClass p z ∧ toKer Z (z ^ j) = g :=
    (isConj_iff.1 c).elim fun x e => ⟨x * T.cls p * x.1⁻¹, ⟨x, by simp only [inv_mul_cancel, one_mem]⟩, by simp [← e, lift_frob]⟩
  obtain ⟨v, ⟨x, m, i⟩, roots⟩ := ((Packets.frequently_orbit cls k.fixingSubgroup_isOpen).and_eventually roots).exists
  have := T.normal p
  obtain ⟨u, i, pow⟩ : ∃ u ∈ T.inertia p, T.θ (p, v) ^ j = x * z ^ j * x⁻¹ * u :=
    ⟨_, QuotientGroup.eq.1 (by rw [← conj_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 i, QuotientGroup.mk_pow]), (mul_inv_cancel_left ..).symm⟩
  have up := good.inertia_le (T.galois_inertia p u i)
  have a : π ⟨u, T.pos_inertia p u i, up⟩ = 1 := (lie (((T.inertia p).subgroupOf _).map π.toMonoidHom) (image_subset_iff.2 fun _ m => sub (small m))).le ⟨_, i, rfl⟩
  have b : U.ρ ⟨_, up⟩ = 1 := (mem_kernel_char (isSemisimple_of_irreducible U.irreducible)).1
    (((good.isGood ι).of_mem (S.isChar ι) U.char_mem).le (T.galois_inertia p u i))
  have conj {G : Type} [Group G] (ρ : G →* Matrix (Fin U.d) (Fin U.d) ℂ) (x g) {u} (h : ρ u = 1) : (ρ (x * g * x⁻¹ * u)).charpoly = (ρ g).charpoly := by
    rw [map_mul, h, mul_one, map_mul, charpoly_mul_comm, ← map_mul, inv_mul_cancel_left]
  have down : (lift T).galois g = T.galois z ^ j := by rw [← eq, gal, map_pow]
  refine (congrArg _ (conj (matrices π) ⟨Z.phase x, Z.pos_phase x, by simpa using m⟩ (e g) (congrArg Subtype.val a)).symm).trans ?_
  rw [matrices_apply, roots j _ (⟨T.galois x, m⟩ * ⟨_, g.2⟩ * (⟨T.galois x, m⟩ : k.fixingSubgroup)⁻¹ * ⟨_, up⟩), conj _ _ _ b]
  · refine Multiset.map_congr rfl fun y m => ?_
    rw [PureSystem.norm_eigen (j := j) U.char_mem (PureSystem.hasWeight_iff.1 h.weight) good (Packets.isFrobMod_of_inClass cls) (down ▸ g.2) y
      (by rw [← down]; rwa [← eigen_char] at m), radius, Real.rpow_pow_comm (Nat.cast_nonneg _)]
  · change Z.phase x * g.1.1 * (Z.phase x)⁻¹ * u = _
    rw [pow, ← eq, Zeros.coe_toKer]; simp [Z.phase_apply u, T.pos_inertia p u i]
  · change T.galois x * (lift T).galois g * (T.galois x)⁻¹ * T.galois u = _
    rw [pow, down]; simp

instance [h : HasPackets T] : (lift T).Carries ι := ⟨fun {k _ S} U => by
  choose w π real using fun U : Motive S ι => h.theorems.one U
  obtain ⟨ρ, m, irr, e⟩ := matches_of_realises (real U)
  obtain ⟨N, -, le, c⟩ := h.connected real
  refine ⟨ρ, m, irr, N, le, ?_⟩
  convert c.image (fun A => (A U).1.trace) (Continuous.continuousOn (by fun_prop))
  have val (g : (lift T).above k) : char (matrices ρ) g = (π U ⟨g.1, g.1.2, g.2⟩).1.trace := by rw [char_coe, matrices_apply, e]
  rw [image_image]
  exact subset_antisymm (image_subset_iff.2 fun g m => ⟨_, by exact m, (val ⟨g, le m⟩).symm⟩)
    (image_subset_iff.2 fun g m => ⟨⟨g, g.2.1⟩, m, val ⟨⟨g, g.2.1⟩, g.2.2⟩⟩)⟩

instance {Θ : Integers.Theta L} {F} (G : Ground Θ F) (E : Extension Θ F Z) : (lift (G.tower E)).Analytic := ⟨fun φ h => by
  choose σ e using fun i => exists_unitaryRep_char_eq (h i).1 (h i).2
  have mean (i) := integral_char (haar Z) (h i).1 (h i).2
  obtain ⟨z, formula, max⟩ := haveFormulas G E σ
  simp only [HasFormula, e, Function.comp, map_one, map_pow, Zeros.toKer_coe, mean] at formula max
  exact ⟨z, formula, fun f B s c k le => max f B s c k fun _ => le _ _⟩⟩

end GaussianFoundations.SlidingFunctions.Consequences
