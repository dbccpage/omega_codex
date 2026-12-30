import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Irreducible
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.WeilNumbers
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.PowerSums

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology Set Matrix ComplexConjugate
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ℓ n : ℕ} [Fact ℓ.Prime]
  {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {H : Subgroup GalQ} {u : GalQ → ℂ} {w : ℤ} {ψ : Z → ℂ}

theorem scalar_real {π : pre T H →ₜ* unitaryGroup (Fin n) ℂ} (irr : IsIrreducible (matrices π)) (ξ) : ∃ c : ℂ, (π ⟨_, real_mem_pre T ξ⟩).1 = c • 1 :=
  exists_scalar irr fun g => Commute.map (x := g) (y := ⟨_, real_mem_pre T ξ⟩) (Subtype.ext (Z.real_comm ..).symm) (matrices π)

theorem IsUnitary.real_mul (h : IsUnitary (pre T H) ψ) {ξ} (e : ψ (Z.real ξ) = ψ 1) (z) : ψ (Z.real ξ * z) = ψ z := by
  by_cases m : z ∈ pre T H; swap
  · rw [h.isIrr.isChar.eq_zero m, h.isIrr.isChar.eq_zero (by simpa using m)]
  obtain ⟨n, π, irr, rfl⟩ := id h
  obtain ⟨c, eq⟩ := scalar_real T irr ξ
  have all (g : pre T H) : char (fun g => (π g).1) (Z.real ξ * g) = c * char (fun g => (π g).1) g :=
    (char_coe _ (⟨_, real_mem_pre T ξ⟩ * g)).trans (by simp [eq])
  rw [all ⟨z, m⟩, show c = 1 by simpa [e, h.isIrr.one_ne_zero] using all 1, one_mul]

theorem conjugate_mem_periodic (h : ψ ∈ periodic Z) (g) : conjugate g ψ ∈ periodic Z :=
  have := h.2
  ⟨bounded_translate h.1 g⁻¹ g, Submodule.finiteDimensional_of_le (S₂ := (translates ⊤ ψ).map (.funLeft ℂ ℂ (g⁻¹ * ·)))
    (translates_le.2 fun z _ => ⟨_, translate_mem ψ (Subgroup.mem_top (z * g)), by ext; simp [conjugate, mul_assoc]⟩)⟩

variable [Calculus] [IntegerFacts] [Relations] [Weights]

theorem det_pow (h : IsMotive ι H u) (wt : OfWeight u w) : ∃ m > 0, ∃ V : Set GalQ, IsOpen V ∧ V.Nonempty ∧
    ∀ᶠ z in cofiniteFrobeniusFilter T, T.galois z ∈ V → T.galois z ∈ H → ((eigen u (T.galois z)).map (· / (size w z : ℂ))).prod ^ (m : ℕ) = 1 := by
  have := h.finiteIndex
  obtain ⟨w', pos, wt'⟩ := PureMotives.exists_weight h
  lift w to ℕ using wt'.unique wt h.isIrr ▸ pos
  obtain ⟨_, ⟨k, _, S, rfl, rfl⟩, mem⟩ := id h
  obtain ⟨S, wt, mem, -⟩ := exists_pure (mem_parts.2 mem) wt
  rw [mem_parts] at mem
  obtain ⟨E, _, field⟩ := (S.relations ι).field
  obtain ⟨m, pos, V, o, ne, real⟩ := exists_real_powers E
  refine ⟨2 * m, by positivity, V, o, ne, eventually_frobs.2 ?_⟩
  filter_upwards [real, Rankin.eventually_good S, eventually_frobs.1 (eventually_eigen T (S.isChar ι) wt)] with p real good norm z cls near i
  have frob := isFrobMod_of_inClass cls
  have j : T.galois z ^ 1 ∈ k.fixingSubgroup := pow_mem i 1
  have sub {a} (e : a ∈ eigen u (T.galois z)) : a ∈ eigen (S.char ι) (T.galois z ^ 1) := by simpa using Rankin.mem_eigen (S.isChar ι) mem i e
  have norm (τ : ℂ ≃+* ℂ) : ‖τ (eigen u (T.galois z)).prod‖ = size w z ^ dim u := by
    refine (map_multiset_prod (normHom.toMonoidHom.comp τ.toMonoidHom) _).trans ?_
    rw [Multiset.map_congr rfl (g := fun _ => size w z), Multiset.map_const', Multiset.prod_replicate, h.isChar.card_eigen i]
    exact fun a e => norm z cls i _ (by simpa using Rankin.map_mem_eigen good frob j (sub e) τ)
  have top {s : Multiset ℂ} (h : ∀ j, (s.map (· ^ j)).sum ∈ E) : s.prod ∈ E := by simpa [Multiset.esymm] using Traces.esymm_mem h s.card
  have := real _ near frob (eigen u (T.galois z)).prod
    (top fun j => h.isChar.apply_pow i j ▸ field u mem _ ((good.frobPow frob).pow j))
    (.multiset_prod fun a e => Rankin.isIntegral_eigen good frob j (sub e)) (w * dim u) fun τ => by
      rw [norm, pow_right_comm, size_eq (pos_of_inClass cls) p.2, radius_sq, zpow_natCast, pow_mul]
  rw [Multiset.prod_map_div, Multiset.map_id', div_pow, two_mul, pow_add]
  nth_rw 2 [this]
  rw [← mul_pow, Complex.mul_conj', show ‖(eigen u _).prod‖ = _ from norm 1]
  simp [h.isChar.card_eigen i, ← two_mul, pow_mul]

variable [Earlier T]

theorem real_of_top (h : IsMotive ι ⊤ u) (wt : OfWeight u w) (un : IsUnitary (pre T ⊤) ψ) (agree : Matches T w u ψ) (ξ) : ψ (Z.real ξ) = ψ 1 := by
  obtain ⟨n, π, irr, rfl⟩ := un
  obtain ⟨m, pos, V, o, ⟨σ, mem⟩, one⟩ := det_pow T h wt
  obtain ⟨z, rfl⟩ := T.surjective σ
  have all (g : pre T ⊤) (mem : T.galois g ∈ V) : (π g).1.det ^ m = 1 := by
    obtain ⟨f, _, le, gal, lim⟩ := exists_approach_in T h.isOpen g
    refine (isClosed_eq (f := fun A : unitaryGroup (Fin n) ℂ => A.1.det ^ m) (by fun_prop) continuous_const).mem_of_tendsto (lim π irr) ?_
    filter_upwards [le.eventually one, le.eventually agree, gal (o.mem_nhds mem)] with g one e mem
    rw [← one mem trivial, ← eigen_eq (eigen_of_powers h.isChar trivial e), det_eq_prod_roots_charpoly]
    exact congr($(eigen_char (matrices π) g).prod ^ m).symm
  obtain ⟨c, eq⟩ := scalar_real T irr (ξ / ↑(n * m))
  have := all (⟨_, real_mem_pre T (ξ / ↑(n * m))⟩ * ⟨z, trivial⟩) (by simpa)
  rw [map_mul, Submonoid.coe_mul, det_mul, mul_pow, all ⟨z, trivial⟩ mem, eq] at this
  rw [← mul_div_cancel₀ ξ (Nat.cast_ne_zero.2 (mul_pos irr.1 pos).ne'), Z.real_nat_mul]
  refine (char_coe (fun g => (π g).1) (⟨_, real_mem_pre T (ξ / ↑(n * m))⟩ ^ (n * m))).trans (.trans ?_ (char_one (matrices π)).symm)
  rw [map_pow, SubmonoidClass.coe_pow, eq, smul_pow, show c ^ (n * m) = 1 by simpa [pow_mul] using this]
  simp

structure IsPartner (H : Subgroup GalQ) (w : ℤ) (u : GalQ → ℂ) (ψ : Z → ℂ) : Prop where
  unitary : IsUnitary (pre T H) ψ
  periodic : ψ ∈ periodic Z
  agrees : Matches T w u ψ
  real_mul (ξ z) : ψ (Z.real ξ * z) = ψ z

theorem exists_isPartner (h : IsMotive ι H u) (wt : OfWeight u w) : ∃ ψ, IsPartner T H w u ψ := by
  have := h.finiteIndex
  obtain ⟨ψ, un, agree⟩ := exists_unitary T h wt
  have per := un.periodic (isOpen_pre T h.isOpen)
  refine ⟨ψ, un, per, agree, fun ξ => un.real_mul T ?_⟩
  have c := h.isChar.induce le_top
  obtain ⟨φ, per', e, other⟩ : ∃ φ ∈ periodic Z, φ (Z.real ξ) = φ 1 ∧ Matches T w (induce H ⊤ u) φ := by
    refine c.sum_pieces ▸ Multiset.sum_induction (fun f => ∃ φ ∈ periodic Z, φ (Z.real ξ) = φ 1 ∧ Matches T w f φ) _
      (fun _ _ ⟨_, a, b, c⟩ ⟨_, d, e, f⟩ => ⟨_, add_mem a d, by simp [b, e], c.add f⟩) ⟨0, zero_mem _, rfl, .zero⟩ fun v m => ?_
    have h := h.of_induce le_top m
    obtain ⟨φ, un, agree⟩ := exists_unitary T h (wt.induce.of_mem c m)
    exact ⟨φ, un.periodic (isOpen_pre T h.isOpen), real_of_top T h (wt.induce.of_mem c m) un agree ξ, agree⟩
  choose lift eq using T.surjective
  obtain rfl := other.unique (ψ := ∑ g ∈ reps H ⊤, conjugate (lift g) ψ) (.sum fun g _ => by simpa only [eq] using agree.conjugate (lift g)) per'
    (sum_mem fun g _ => conjugate_mem_periodic per _)
  simpa [conjugate, mul_assoc, Z.real_comm, card_reps (relIndex_ne_zero H ⊤), Subgroup.FiniteIndex.index_ne_zero] using e

variable (k) in
def colour : pre T k.fixingSubgroup →ₜ* T.above k :=
  ⟨(Z.phase.comp (Subgroup.subtype _)).codRestrict _ fun g => ⟨Z.pos_phase _, show T.galois (Z.phase g) ∈ k.fixingSubgroup from (galois_phase T g).symm ▸ g.2⟩,
    (Z.continuous_phase.comp continuous_subtype_val).subtype_mk _⟩

omit [NumberField k] [Calculus] [IntegerFacts] [Relations] [Weights] [Earlier T] in
theorem colour_coe (g : T.above k) : colour T k ⟨g, g.2.2⟩ = g := 
  Subtype.ext (show Z.phase g = g by simp [Z.phase_apply, show Z.pos g = 0 from g.2.1])

variable {T} {U : Motive S ι} {π : T.above k →ₜ* unitaryGroup (Fin U.d) ℂ}

omit [Calculus] [IntegerFacts] [Relations] [Weights] [Earlier T] in
theorem IsPartner.roots (h : IsPartner T k.fixingSubgroup w U.char ψ) (tr : ∀ g, (π g).1.trace = ψ g) {p : Nat.Primes} {z} (pos : Z.pos z = Real.log p)
    (e : ∀ j : ℕ, U.char (T.galois (z ^ j)) = size w (z ^ j) * ψ (z ^ j)) (n : ℕ) (g : T.above k) (σ : k.fixingSubgroup) (a : g = Z.phase (z ^ n))
    (b : σ = T.galois (z ^ n)) : (π g).1.charpoly.roots = (U.ρ σ).charpoly.roots.map (· / ((((p : ℝ) ^ n) ^ ((w : ℝ) / 2) : ℝ) : ℂ)) := eq_of_sums fun j => by
  rw [← Real.rpow_pow_comm (by simp), ← radius, ← size_eq pos p.2, ← size_pow, ← eigen_char U.ρ, b,
    ← eigen_of_powers (φ := ψ) (isChar_char U.ρ) (b ▸ σ.2) (by simp only [← pow_mul, e, implies_true]), ← Induction.trace_pow, ← SubmonoidClass.coe_pow,
    ← map_pow, tr, Subgroup.coe_pow, a, ← map_pow, Z.phase_apply, h.real_mul]

variable (T U) in
theorem exists_realises : ∃ w π, T.Realises U w π := by
  obtain ⟨w, -, wt⟩ := PureMotives.exists_weight U.isMotive
  obtain ⟨ψ, h⟩ := exists_isPartner T U.isMotive wt
  obtain ⟨n, π, irr, rfl⟩ := h.unitary
  obtain rfl : U.d = n := by simpa using h.agrees.dim_eq.trans (dim_char (matrices π))
  let i : T.above k →ₜ* pre T k.fixingSubgroup := ⟨Subgroup.inclusion inf_le_right, continuous_inclusion (inf_le_right (a := Z.ker))⟩
  refine ⟨w, π.comp i, PureSystem.hasWeight_iff.2 wt, ⟨irr.1, fun V s => irr.2 V fun g => ?_⟩, (eventually_frobs.1 h.agrees).mono fun p e =>
    (ae_inClass T p).mono fun v m => h.roots (fun g => (char_coe (matrices π) (i g)).symm) (T.pos_θ _) (e _ m)⟩
  convert s (colour T k g) using 4
  change matrices π g = matrices π (⟨_, real_mem_pre T _⟩ * g)
  rw [map_mul, (mem_kernel_char (ρ := matrices π) (g := ⟨_, real_mem_pre T _⟩) irr.semisimple).1
    fun z => (congrArg _ (Z.real_comm _ z).symm).trans (h.real_mul _ z), one_mul]

theorem partner_of_realises (h : T.Realises U w π) : ∃ ψ, IsPartner T k.fixingSubgroup w U.char ψ ∧ ∀ g, (π g).1.trace = ψ g := by
  obtain ⟨ψ, part⟩ := exists_isPartner T U.isMotive (PureSystem.hasWeight_iff.1 h.weight)
  let χ := char (matrices (π.comp (colour T k)))
  have un : IsUnitary (pre T k.fixingSubgroup) χ := ⟨_, π.comp (colour T k),
    ⟨h.irreducible.1, fun V s => h.irreducible.2 V fun g => colour_coe T g ▸ s ⟨g, g.2.2⟩⟩, rfl⟩
  have per := un.periodic (isOpen_pre T k.fixingSubgroup_isOpen)
  refine ⟨ψ, part, fun g => ?_⟩
  obtain ⟨f, le, _, -, lim⟩ := exists_approach T g
  refine .trans (by simp [χ, char_of_mem _ (show g.1 ∈ pre T _ from g.2.2), colour_coe]) (tendsto_nhds_unique_of_eventuallyEq (lim χ per) (lim ψ part.periodic)
    (le (eventually_frobs.2 ?_)))
  filter_upwards [h.roots, eventually_frobs.1 part.agrees, unramified T per, unramified T part.periodic] with p roots agree a b z cls
  obtain ⟨v, ⟨g, i, e⟩, roots, cls⟩ := ((frequently_orbit cls k.fixingSubgroup_isOpen).and_eventually (roots.and (ae_inClass T p))).exists
  suffices χ (T.θ (p, v)) = ψ (T.θ (p, v)) by
    simpa [eq_of_mem_kernel (a e), eq_of_mem_kernel (b e), mul_assoc, un.isIrr.isChar.mem_classes.2 g i, part.unitary.isIrr.isChar.mem_classes.2 g i] using this
  by_cases m : T.θ (p, v) ∈ pre T k.fixingSubgroup; swap
  · rw [un.isIrr.isChar.eq_zero m, part.unitary.isIrr.isChar.eq_zero m]
  have := congrArg Multiset.sum (roots 1 (colour T k ⟨_, m⟩) ⟨_, m⟩ (by rw [pow_one]; rfl) (by rw [pow_one]; rfl))
  rw [Multiset.sum_map_div, Multiset.map_id', ← trace_eq_sum_roots_charpoly, ← trace_eq_sum_roots_charpoly, pow_one, ← radius,
    ← size_eq (T.pos_θ (p, v)) p.2, ← char_coe U.ρ] at this
  exact (char_of_mem _ m).trans (this.trans (div_eq_of_eq_mul (by simp) (by simpa [mul_comm] using! agree _ cls 1)))

theorem every_realises {w : Motive S ι → ℤ} {π : ∀ U : Motive S ι, T.above k →ₜ* unitaryGroup (Fin U.d) ℂ} {p : Nat.Primes} {z}
    (h : ∀ U, T.Realises U (w U) (π U)) (good : S.Good p) (un : ∀ U (g : T.above k), g.1 ∈ T.inertia p → π U g = 1) (cls : T.InClass p z) (U) :
    ∀ (n : ℕ) (g : T.above k) (σ : k.fixingSubgroup), g = Z.phase (z ^ n) → σ = T.galois (z ^ n) →
      (π U g).1.charpoly.roots = (U.ρ σ).charpoly.roots.map (· / ((((p : ℝ) ^ n) ^ ((w U : ℝ) / 2) : ℝ) : ℂ)) := by
  choose ψ part tr using fun U => partner_of_realises (h U)
  have wt (U) := PureSystem.hasWeight_iff.1 (h U).weight
  refine (part U).roots (tr U) (pos_of_inClass cls) (every_good good (fun v m other => ?_) (mem_parts.2 U.char_mem) (wt U) (part U).agrees (part U).periodic cls)
  obtain ⟨U, rfl⟩ := Links.mem_pieces.1 (mem_parts.1 m)
  refine ⟨ψ U, (part U).periodic, (wt U).unique other U.isMotive.isIrr ▸ (part U).agrees, fun g i z => ?_⟩
  have mem : g ∈ T.above k := ⟨T.pos_inertia p g i, good.inertia_le (T.galois_inertia p g i)⟩
  by_cases m : z ∈ pre T k.fixingSubgroup
  · have := (tr U (colour T k ⟨z, m⟩ * ⟨g, mem⟩)).symm
    rw [map_mul, un U ⟨g, mem⟩ i, mul_one, tr] at this
    exact (((part U).real_mul ..).symm.trans (congrArg _ (mul_assoc ..).symm)).trans (this.trans ((part U).real_mul ..))
  · rw [(part U).unitary.isIrr.isChar.eq_zero m, (part U).unitary.isIrr.isChar.eq_zero (mt (Subgroup.mul_mem_cancel_right _ mem.2).1 m)]

end GaussianFoundations.SlidingFunctions.Packets
