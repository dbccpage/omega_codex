import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Counting
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.SlidingMeans
import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Module Set Matrix
open Integers (placesOver most_iff)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)

class Earlier : Prop where
  lead (ℓ : ℕ) [Fact ℓ.Prime] : ∃ R : Digits L ℓ, Nonempty (Lead R)
  space {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ} : M.Integral → Space T c M
  coherence {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ} : M.Integral → ∀ N > 0, T.HasCoherence c (fun ζ => M.form 0 (T.galois ζ)) N
  means {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ} : M.Integral → MeansSlide T c M
  every {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ} : M.Integral → M.t = 0 → EveryPrime T c M
  recurrentFamilyOfRecurs {ℓ : ℕ} [Fact ℓ.Prime] {S : System ⊥ ℓ} {M : Coefs ℓ} {r β Q} : M.IsModuleOfSystem S → M.t = 0 → M.RecurrenceHypothesis r β Q → T.RecurrenceConclusion M r β

theorem relation {I J V W : Type} [Fintype I] [Fintype J] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {v : I → V} {a : J → ℂ}
    {b : J → I → ℂ} {i} (ind : LinearIndependent ℂ v) (h : v i = ∑ j, a j • ∑ i, b j i • v i) (w : I → W) : w i = ∑ j, a j • ∑ i, b j i • w i := by
  obtain ⟨f, e⟩ := ((Basis.span ind).constr ℂ w).exists_extend
  have e (i) : f (v i) = w i := by simpa only [Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply, Basis.coe_span_apply] using congr($e (Basis.span ind i))
  simpa [e] using congr(f $h)

variable [Calculus] {ℓ : ℕ} [Fact ℓ.Prime] {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {H : Subgroup GalQ}
  {u v f : GalQ → ℂ} {w : ℤ}

theorem shortfall [H.FiniteIndex] (c : IsChar H f) (wt : OfWeight f w) (m : u ∈ pieces H f) :
    ∀ᶠ z in cofiniteFrobeniusFilter T, T.galois z ∈ H → dim u - (u (T.galois z) / size w z).re ≤ H.index * dim f - (induce H ⊤ f (T.galois z) / size w z).re := by
  have res {x : GalQ → ℂ} (c : IsChar H x) := (c.induce le_top).restrict (le_top (a := H))
  have mem : u ∈ pieces H (unit H * induce H ⊤ f) := by
    rw [c.pieces_bind (unit H * induce H ⊤ ·) (fun _ _ => by ext; simp [induce_apply, Finset.sum_add_distrib, mul_add]) fun _ => res]
    exact Multiset.mem_bind.2 ⟨u, m, (isIrr_of_mem m).mem_restrict_induce le_top⟩
  obtain ⟨s, e⟩ := Multiset.exists_cons_of_mem mem
  have eq : s.sum = unit H * induce H ⊤ f + (-1 : ℂ) • u := by rw [← (res c).sum_pieces, e]; simp
  have rest : IsChar H s.sum := .multiset_sum fun v m => (isIrr_of_mem (e ▸ Multiset.mem_cons_of_mem m)).isChar
  have d : (dim s.sum : ℝ) = H.index * dim f - dim u := Complex.ofReal_injective <| by
    push_cast
    rw [rest.cast_dim, c.cast_dim, (isIrr_of_mem m).isChar.cast_dim, eq]
    simp [induce_apply, card_reps (relIndex_ne_zero H ⊤), sub_eq_add_neg]
  filter_upwards [eventually_norm T rest (eq ▸ wt.induce.restrict.add ((wt.of_mem c m).smul _))] with z le i
  have := (Complex.re_le_norm _).trans le
  rw [d, eq] at this
  simp [i, add_div, neg_div] at this ⊢; linarith

variable [Relations] [Weights] [Earlier T] (wt : OfWeight (S.char ι) w)
set_option quotPrecheck false in
local notation "𝓤" => parts k.fixingSubgroup (S.char ι)
include wt

theorem normalised_trace_near_dim (m : u ∈ pieces k.fixingSubgroup (S.char ι)) (ε : ℝ) (pos : ε > 0) :
    ∃ g : ℝ → Z, Continuous g ∧ (∀ a b, g (a + b) = g a * g b) ∧ ∃ δ > 0, ∀ᶠ z in cofiniteFrobeniusFilter T,
      dist (Z.phase z) 1 < δ → dist (Z.phase (g (Z.pos z))) 1 < δ → dim u - ε ≤ (normalised T u w z).re := by
  obtain ⟨S', M, Q, -, of, t, rec, int⟩ := PureSystem.recurs (Rankin.r_pos m) wt
  obtain ⟨g, c, add, at', δ, pos, near⟩ := Earlier.recurrentFamilyOfRecurs (T := T) of t rec ε pos
  obtain ⟨η, e, inside⟩ := Metric.isOpen_iff.1 (isOpen_pre T k.fixingSubgroup_isOpen) 1 (one_mem _)
  have ph (z : Z) : dist (Z.phase z) 1 = dist z (Z.real (Z.pos z)) := by rw [← dist_mul_left (Z.real (Z.pos z)), Z.real_mul_phase, mul_one]
  refine ⟨g, c, add, min η (δ / 3), by positivity, eventually_frobs.2 ?_⟩
  filter_upwards [near, Rankin.eventually_good S, inertia_small T (Metric.ball_mem_nhds 1 (show 0 < δ / 3 by positivity)),
    eventually_frobs.1 (shortfall T (S.isChar ι) wt m), eventually_frobs.1 (normalised_eq T m (w := w))] with p near good small short eq z cls a b
  rw [lt_min_iff] at a b
  obtain ⟨σ, frob, same⟩ := isFrobMod_of_inClass cls
  have le := near ((ae_inClass T p).mono fun v h => by
    obtain ⟨x, i⟩ := exists_conj cls h
    have i := small i
    rw [Metric.mem_ball, ← dist_mul_left (x * z * x⁻¹), mul_inv_cancel_left, mul_one] at i
    rw [ph, pos_of_inClass cls] at a b
    rw [← dist_mul_left x, ← dist_mul_right _ _ x⁻¹, ← Z.real_comm, mul_inv_cancel_right] at a
    rw [at', dist_comm] at b
    linarith [dist_triangle4 (T.θ (p, v)) (x * z * x⁻¹) (Z.real (Real.log p)) (g (Real.log p))]) σ frob
  have short := short z cls (by simpa using inside a.1)
  rw [eq_of_mem_kernel ((good.isGood ι).induce.le same), ← (int p σ good frob.mod).2, S.dim_char] at short
  rw [← radius, ← size_eq (pos_of_inClass cls) p.2, ← le_div_iff₀ (size_pos ..)] at le
  rw [eq z cls]
  simp at le short ⊢; linarith

theorem packets_of_system (pos : 0 < S.r) : ∃ P : 𝓤 → Finset (Z → ℂ), (∀ u v, ∀ χ ∈ P u, χ ∈ P v → u = v) ∧
    ∀ u : 𝓤, IsPacket (pre T k.fixingSubgroup) (dim u.1) (P u) ∧ TendsToZeroInMeanSquare T atTop (normalised T u w - packet (dim u.1) (P u)) := by
  classical
  obtain ⟨R, ⟨c⟩⟩ := Earlier.lead T ℓ
  obtain ⟨M₀, of, -⟩ := Links.exists_coefs pos
  obtain ⟨M, of, int, -, -, 𝔠, one, spans, i, inj⟩ := (S.relations ι).separate of
  have := Earlier.space (T := T) c int
  have := Earlier.means (T := T) c int
  obtain ⟨_, le⟩ := finrank_slides T c M
  rw [Links.s_eq of ι, ← Finset.sum_coe_sort] at le
  have m (u : 𝓤) := mem_parts.1 u.2
  have pure (u) := wt.of_mem (S.isChar ι) (m u)
  let first : (M.TypeIndex → Z → ℂ) →ₗ[ℂ] Z → ℂ := .mulLeft ℂ (fun ζ => (size w ζ : ℂ)⁻¹) ∘ₗ .proj 0
  have back (u) (φ : Z → ℂ) : first (fun i ζ => 𝔠 i u * size w ζ * φ ζ) = φ := by ext; simp [first, one]
  refine exists_packets (W := fun u : 𝓤 => slidingSubmodule T c M w (𝔠 · u)) (V := (first.domRestrict (slides T c M)).range) k.fixingSubgroup_isOpen
    (fun u => ?_) (fun u v len pos => ?_) (fun u φ h => ⟨⟨_, h⟩, back u φ⟩) ((LinearMap.finrank_range_le _).trans le) fun full u v φ a b ne => ?_
  · have cls := (isIrr_of_mem (m u)).isChar.mem_classes
    exact ⟨(isIrr_of_mem (m u)).dim_pos, bdd_normalised T (m u) (pure u),
      ⟨fun z n => by simp [normalised, cls.1 (T.galois z) n], fun g i z => by simp [normalised, cls.2 (T.galois g) i, size_mul, mul_comm]⟩,
      (Rankin.eventually_good S).mono fun p g x i z => by
        simp [normalised, size, T.pos_inertia p x i, ((g.isGood ι).of_mem (S.isChar ι) (m u)).le (T.galois_inertia p x i) _],
      fun _ => translates_le_slidingSubmodule, exists_mean T c (m u) (pure u) (spans _ (m u)) (congrFun one _), normalised_trace_near_dim T wt (m u)⟩
  · have twist : Twists ι u v ↔ u = v := by
      refine ⟨fun h => ?_, fun e => ⟨0, by simp [e]⟩⟩
      obtain ⟨j, e⟩ := twists_iff.1 h
      obtain rfl : j = 0 := by have := (pure v).unique (e ▸ (pure u).twist ι j) (isIrr_of_mem (m v)); omega
      ext σ; simp [e]
    convert (PureMotives.mean_places T ⟨_, S.isSystem ι, m u⟩ ⟨_, S.isSystem ι, m v⟩ (pure u) (pure v) pos).congr' _
    · exact twist.symm
    filter_upwards [ae_window ((normalised_eq T (m u) (w := w)).and (normalised_eq T (m v) (w := w))) 0 len] with ξ h
    rw [add_zero] at h
    exact integral_congr_ae (h.mono fun ω h => by simp only [h.1, size_eq (T.pos_θ ω) ω.1.2])
  have : (first.domRestrict (slides T c M)).ker = ⊥ := Submodule.finrank_eq_zero.1 (by
    have := (first.domRestrict (slides T c M)).finrank_range_add_finrank_ker; omega)
  have := @LinearMap.ker_eq_bot.1 this ⟨_, mem_slidingSubmodule.1 a⟩ ⟨_, mem_slidingSubmodule.1 b⟩ ((back ..).trans (back ..).symm)
  obtain ⟨z, ne⟩ := Function.ne_iff.1 ne
  exact Subtype.ext (inj (m u) (m v) (by simpa [show φ z ≠ 0 from ne] using congr($(this).1 i z)))

omit [Relations] [Earlier T] in
theorem tendsto_class {R : Digits L ℓ} {c : Lead R} {M : Coefs ℓ} [Space T c M] [every : EveryPrime T c M] {x ψ} {p : Nat.Primes} (of : M.IsModuleOfSystem S)
    (cls : M.IntClass S x) (eq : ∀ σ, ι (M.form 0 σ ⬝ᵥ x : ℤ_[ℓ]) = f σ) (b : ψ ∈ bounded Z) (slide : ψ ∈ slidingSubmodule T c M w 1)
    (most : Tendsto (fun ω => f (T.galois (T.θ ω)) / size w (T.θ ω) - ψ (T.θ ω)) (Integers.most D) (𝓝 0)) (good : S.Good p) (un : T.inertia p ≤ kernel ψ) :
    ∀ᵐ v ∂placesOver D p, Tendsto (fun j : ℕ => f (T.galois (T.θ (p, v) ^ j)) / size w (T.θ (p, v) ^ j) - ψ (T.θ (p, v) ^ j)) atTop (𝓝 0) := by
  obtain ⟨Q, pure⟩ := PureSystem.pure of wt
  obtain ⟨cont, C, le⟩ := b
  let Δ (z) := f (T.galois z) / size w z - ψ z
  suffices main : ∀ r : ℂ →L[ℝ] ℝ, r 1 = 1 → ∀ᵐ v ∂placesOver D p, Tendsto (fun j : ℕ => r (Δ (T.θ (p, v) ^ j))) atTop (𝓝 0) by
    filter_upwards [main Complex.reCLM rfl, main (Complex.reCLM + Complex.imCLM) (by simp)] with v a b
    change Tendsto (fun j => Δ _) _ _
    simpa using a.ofReal.add ((b.sub a).ofReal.mul_const Complex.I)
  intro r one
  have diff {z} (h : S.FrobPow (T.galois z)) : (M.int x 0 (T.galois z) - size w z * r (ψ z)) / size w z = r (Δ z) := by
    simp only [Δ, ← eq, cls.int 0 h]
    simpa [sub_div, one] using (r.map_smul (M.int x 0 (T.galois z) / size w z) 1).symm
  have slide : T.Slide c M fun _ z => size w z * r (ψ z) := by simpa [← Complex.real_smul] using (mem_slidingSubmodule.1 slide).2 r.toLinearMap
  have := every.out pure cls.integral (continuous_size.fun_mul (r.continuous.comp' cont)) slide ⟨‖r‖ * C, fun z => ?_⟩ (fun ε pos => most_iff.2 ?_)
    p ((Links.coefs_good of).2 good) fun g i z => by simp [size, T.pos_inertia p g i, un i z]
  · filter_upwards [this, T.isFrobenius p] with v h f
    refine (h (by simpa using cls.small good f)).congr fun i => ?_
    rw [← diff (by simpa using (good.frobPow f).pow i), size_pow, size_eq (T.pos_θ _) p.2, radius, mul_comm (i : ℝ), Real.rpow_mul_natCast (by simp)]
  · rw [abs_mul, abs_size, mul_comm, size, div_mul_eq_mul_div]; gcongr; exact r.le_opNorm_of_le (le z)
  filter_upwards [((r.continuous.abs.tendsto' 0 0 (by simp)).comp most).eventually_le_const pos, most_of_cofiniteFrobeniusFilter (eventually_frobPow T S)] with ω near f
  rwa [← radius, ← size_eq (T.pos_θ ω) ω.1.2, ← div_le_iff₀ (size_pos ..), ← abs_size, ← abs_div, abs_size, diff f]

variable [IntegerFacts]

theorem tendsto_powers {φ : 𝓤 → Z → ℂ} (per : ∀ u, φ u ∈ periodic Z) (fade : ∀ u : 𝓤, TendsToZeroInMeanSquare T atTop (normalised T u w - φ u)) {p : Nat.Primes}
    (good : S.Good p) (un : ∀ u, T.inertia p ≤ kernel (φ u)) (u : 𝓤) : ∀ᵐ v ∂placesOver D p,
      Tendsto (fun j : ℕ => u.1 (T.galois (T.θ (p, v) ^ j)) / size w (T.θ (p, v) ^ j) - φ u (T.θ (p, v) ^ j)) atTop (𝓝 0) := by
  have m (u : 𝓤) := mem_parts.1 u.2
  obtain ⟨R, ⟨c⟩⟩ := Earlier.lead T ℓ
  obtain ⟨M, of, t⟩ := Links.exists_coefs (Rankin.r_pos (m u))
  have int := IntegerFacts.integral of t
  have := Earlier.space (T := T) c int
  have := Earlier.means (T := T) c int
  have := Earlier.every (T := T) c int t
  obtain ⟨n, x, a, sum, h⟩ := (S.relations ι).spans of t _ (m u)
  choose cls b _ eq using h
  simp only [Pi.one_apply, one_mul, mul_one, ← Finset.sum_coe_sort 𝓤] at sum eq
  let Δ (u : 𝓤) (z) := u.1 (T.galois z) / size w z - φ u z
  have split (j z) : (∑ u : 𝓤, b j u * u.1 (T.galois z)) / size w z - (∑ u : 𝓤, b j u • φ u) z = ∑ u : 𝓤, b j u * Δ u z := by
    simp [Δ, mul_sub, Finset.sum_div, mul_div_assoc]
  have most (u) : Tendsto (fun ω => Δ u (T.θ ω)) (Integers.most D) (𝓝 0) := tendsto_of_norm 1 fun ε pos => by
    filter_upwards [most_iff.1 ((fade u).most ((measurable_normalised T (IsMotive.mem_adic ⟨_, S.isSystem ι, m u⟩)).sub (per u).1.1.measurable) pos),
      most_of_cofiniteFrobeniusFilter (normalised_eq T (m u) (w := w))] with ω h e
    simpa [e] using h
  have slide (u) := slides_of_tendsToZeroInMeanSquare T c (m u) (wt.of_mem (S.isChar ι) (m u)) ((S.relations ι).spans of t _ (m u)) rfl (per u) (fade u)
  have main (j) := tendsto_class T wt (c := c) (f := fun σ => ∑ u : 𝓤, b j u * u.1 σ) (ψ := ∑ u : 𝓤, b j u • φ u) of (cls j) (eq j 0)
    ((bounded Z).sum_smul_mem _ fun u _ => (per u).1) ((slidingSubmodule T c M w 1).sum_smul_mem _ fun u _ => slide u)
    (by simpa only [split, mul_zero, Finset.sum_const_zero] using tendsto_finsetSum .univ fun u _ => (most u).const_mul (b j u))
    good fun g i z => by simp [un _ i z]
  simp only [split] at main
  have ind : LinearIndepOn ℂ id (𝓤 : Set (GalQ → ℂ)) := (Characters.independent k.fixingSubgroup).mono fun _ m => isIrr_of_mem (mem_parts.1 m)
  have coef := relation (v := fun v : 𝓤 => v.1) ind (a := a) (b := fun j v => b j v) (i := u)
    (by ext σ; simp only [sum 0 σ, eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]) Δ
  filter_upwards [eventually_all.2 main] with v h
  change Tendsto (fun j => Δ u _) _ _
  simpa only [coef, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum .univ fun j _ => (h j).const_mul (a j)

end GaussianFoundations.SlidingFunctions.Packets
