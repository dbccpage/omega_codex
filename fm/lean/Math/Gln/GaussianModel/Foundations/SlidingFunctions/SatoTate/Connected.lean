import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.IrreduciblesAndMotives

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix NumberField Filter Topology
open Systems hiding kernel classes

theorem finite_squares (E : Type) [Field E] [NumberField E] : {p : Nat.Primes | ∃ x : E, x ^ 2 = p}.Finite := by
  choose x e using fun p : {p : Nat.Primes | ∃ x : E, x ^ 2 = p} => p.2
  have σ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine finite_coe_iff.1 (.of_injective (fun p (τ : E →ₐ[ℚ] ℂ) => τ (x p) = σ (x p)) fun p q h => ?_)
  have s (p) (τ : E →ₐ[ℚ] ℂ) : τ (x p) = σ (x p) ∨ τ (x p) = -σ (x p) := sq_eq_sq_iff_eq_or_eq_neg.1 (by simp [← map_pow, e])
  have (τ : E →ₐ[ℚ] ℂ) : τ (x p * x q) = σ (x p) * σ (x q) := by have := congr($h τ); have := s p τ; have := s q τ; rw [map_mul]; grind
  obtain ⟨r, i⟩ : IsSquare (p.1.1 * q.1.1) := Rat.isSquare_natCast_iff.1 ⟨Algebra.trace ℚ E (x p * x q) / finrank ℚ E, (algebraMap ℚ ℂ).injective (by
    simp only [← sq, map_pow, map_div₀, trace_eq_sum_embeddings, this]
    simp [finrank_pos.ne', mul_pow, ← map_pow, e])⟩
  obtain ⟨r, rfl⟩ : p.1.1 ∣ r := or_self_iff.1 (p.1.2.dvd_mul.1 ⟨_, i.symm⟩)
  exact Subtype.ext (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.1.2 q.1.2).1 ⟨r * r, mul_left_cancel₀ p.1.2.ne_zero (i.trans (by ring))⟩))

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {w : ℤ} {H : Subgroup (GL (Fin S.r) ℂ)}

variable (S ι) in
def Whole : Prop := ∀ (N : OpenSubgroup GalQ) (σ), point S ι σ ∈ zariski (point S ι '' {σ | σ.1 ∈ N})

variable [Calculus]

theorem Whole.const (h : Whole S ι) {F : Mat S.r → ℂ} (p : IsPoly F) (j : ℤ) {V : Set ℂ} (f : V.Finite)
    (m : ∀ σ, F (S.hom ι σ) / cyclo ι σ ^ j ∈ V) (σ) : F (S.hom ι σ) = cyclo ι σ ^ j * F 1 := by
  obtain ⟨a, b, e⟩ : ∃ a b : ℕ, j = a - b := ⟨j.toNat, (-j).toNat, by omega⟩
  have iff (σ v) : F (S.hom ι σ) / cyclo ι σ ^ j = v ↔ F (point S ι σ).1 * (point S ι σ).2 ^ b = v * (point S ι σ).2 ^ a := by
    rw [e, zpow_sub₀ cyclo_ne_zero, div_div_eq_mul_div, div_eq_iff (zpow_ne_zero _ cyclo_ne_zero), zpow_natCast, zpow_natCast]; rfl
  have : ∀ᶠ σ in 𝓝 1, ∀ v ∈ V \ {F 1}, F (S.hom ι σ) / cyclo ι σ ^ j ≠ v := f.sdiff.eventually_all.2 fun v n =>
    IsOpen.mem_nhds (by simp only [ne_eq, iff]; exact (isClosed_point (f := fun x => F x.1 * x.2 ^ b) (g := (v * ·.2 ^ a)) (by fun_prop) (by fun_prop)).not)
      (by simpa [show cyclo ι 1 = 1 from (chi (k := k) ι).map_one] using Ne.symm n.2)
  obtain ⟨U, u, l⟩ := (mem_nhds_subtype ..).1 this
  obtain ⟨E, _, -, s⟩ := Motives.GalQ.exists_field u
  rw [mul_comm, ← div_eq_iff (zpow_ne_zero _ cyclo_ne_zero), iff]
  exact zariski.eq (h ⟨_, E.fixingSubgroup_isOpen⟩ σ) (fun x => F x.1 * x.2 ^ b) (F 1 * ·.2 ^ a)
    (forall_mem_image.2 fun τ i => (iff ..).1 (by_contra fun n => l (s i) _ ⟨m τ, n⟩ rfl))

variable [Weights] (W : OneWeight S ι w) (h : Whole S ι)
include W h

theorem OneWeight.connectedSpace (f : IsForm (core S ι w) (mats H)) : ConnectedSpace H := by
  have := f.compactSpace
  refine connected_of_characters fun n π i fin => ?_
  obtain ⟨d, ρ, R, e, rfl, piece⟩ := exists_motive f i
  have p (L : Dual ℂ (Mat n)) := (IsPoly.linear L).comp e.poly
  have key (L : Dual ℂ (Mat n)) (σ : k.fixingSubgroup) : ∃ t : ℂ, cyclo ι σ = t ^ 2 ∧ L (R (S.hom ι σ)) / t ^ (w * d) ∈ L '' range (e.rep f) := by
    obtain ⟨t, -, r⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := σ))
    obtain ⟨v, m, z⟩ := Finset.prod_eq_zero_iff.1 <| zariski.eq (f.mem_zariski (subset_zariski (normal_mem r))) (fun x => ∏ v ∈ fin.toFinset, (L v - L (R x)))
      (fun _ => 0) (forall_mem_range.2 fun h => Finset.prod_eq_zero (fin.mem_toFinset.2 ⟨h, rfl⟩) (sub_self _)) (.prod _ fun _ => .sub (.const _) (p L))
    exact ⟨t⁻¹, by simp [eq_inv_of_mul_eq_one_left r], v, fin.mem_toFinset.1 m, by simp [sub_eq_zero.1 z, e.smul, _root_.zpow_mul, mul_comm (L _)]⟩
  obtain ⟨j, o | o⟩ := Int.even_or_odd' (w * d)
  · refine (e.eq_one_iff f W).2 ⟨j, fun σ => Matrix.ext fun a b => ?_⟩
    simpa [e.eq, e.one] using h.const (p (entryLinearMap ℂ ℂ a b)) j (fin.image (entryLinearMap ℂ ℂ a b)) (fun σ => by
      obtain ⟨t, c, m⟩ := key (entryLinearMap ℂ ℂ a b) σ
      rwa [o, _root_.zpow_mul, zpow_ofNat, ← c] at m) σ
  have sq := h.const (e.poly.trace.pow 2) (w * d) ((fin.image trace).image (· ^ 2)) fun σ =>
    have ⟨t, c, m⟩ := key (traceLinearMap ..) σ
    ⟨_, m, by simp [c, sq, mul_zpow, div_mul_div_comm]⟩
  obtain ⟨S', p⟩ := exists_power S d
  obtain ⟨E, _, m, -⟩ := Weights.traceFields k ℓ S' ι ⟨_, ρ, (e.irreducible_iff f).1 i, piece S' p⟩
  have := counts (k := k) ι
  obtain ⟨q, ⟨𝔭, N⟩, g, no⟩ := ((IdealMean.frequently (k := k)).and_eventually
    ((eventually_ofNorm S'.eventually_goodAt).and (finite_squares E).eventually_cofinite_notMem)).exists
  refine (no ⟨⟨_, m 𝔭 _ (g 𝔭 N) (frob 𝔭)⟩ / (n * q ^ j), E.subtype.injective ?_⟩).elim
  specialize sq (frobAt 𝔭)
  have z : (q : ℂ) ≠ 0 := mod_cast q.2.ne_zero
  have : (n : ℂ) ≠ 0 := mod_cast i.1.ne'
  rw [e.eq, e.one, cyclo_eq (g 𝔭 N) (frob 𝔭), ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), mem_ofNorm.1 N, Complex.ofReal_natCast, o,
    zpow_add_one₀ z, _root_.zpow_mul'] at sq
  simp only [map_pow, map_div₀, map_mul, map_zpow₀, map_natCast]
  simp [div_pow, sq]; field_simp

theorem OneWeight.connected (I : IntegerTraces) : Connected S ι := by
  have a := W.algebraic I
  obtain ⟨H, f⟩ := exists_form semisimple_normal a
  have := W.connectedSpace h f
  have c : IsPreconnected (core S ι w : Set (Mat S.r)) := isPreconnected_of_forall 1 fun g m => by
    obtain ⟨_, ⟨x, m, rfl⟩, γ, j⟩ := f.joined m
    exact ⟨range (fun h : H => h.1.1) ∪ range γ, union_subset (range_subset_iff.2 f.mem) (range_subset_iff.2 j), .inl ⟨1, rfl⟩, .inr ⟨0, γ.source⟩,
      .union x.1 ⟨⟨x, m⟩, rfl⟩ ⟨1, γ.target⟩ (isPreconnected_range (by fun_prop)) (isPreconnected_range γ.continuous)⟩
  let Φ (x : Mat S.r × ℂ) := ((w * x.2).exp • x.1, (2 * x.2).exp)
  have mem : MapsTo Φ (core S ι w ×ˢ univ) (group S ι) := fun x m => by
    simpa [Φ, Complex.exp_int_mul, ← Complex.exp_nat_mul] using
      group_mul ⟨W.mem_core.1 m.1, Prod.isUnit_iff.2 ⟨a.isUnit m.1, isUnit_one⟩⟩ (W.scalars x.2.exp_ne_zero)
  have cont : Continuous Φ := by fun_prop
  refine ⟨⟨⟨_, point_mem 1⟩, ?_⟩, fun n ψ k e => ?_, ⟨⟨1, W.mem_kernel.2 (one_mem _)⟩, ?_⟩, fun H g => W.connectedSpace h (W.isForm I g)⟩
  · refine (mem.image_subset.antisymm fun x m => ?_) ▸ (c.prod isPreconnected_univ).image Φ cont.continuousOn
    obtain ⟨t, n, e⟩ := exists_root (Prod.isUnit_iff.1 m.2).2.ne_zero
    refine ⟨(t ^ w • x.1, -t.log), ⟨W.mem_core.2 (by simpa [Prod.mul_def, e] using (group_mul m (W.scalars n)).1), trivial⟩, Prod.ext ?_ ?_⟩
    · simp [Φ, Complex.exp_neg, Complex.exp_int_mul, Complex.exp_log n, zpow_ne_zero w n]
    · simp [Φ, two_mul, Complex.exp_add, Complex.exp_neg, Complex.exp_log n, eq_inv_of_mul_eq_one_left e, sq]
  · have z : n ≠ 0 := by rintro rfl; have := e _ (W.scalars two_ne_zero); norm_num at this
    have := (c.prod isPreconnected_univ).constant_of_mapsTo (f := fun x => ψ (Φ x) / (2 * x.2 / n).exp) (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.isDiscrete
      ((k.comp cont.continuousOn mem).div (by fun_prop) (by simp)) (fun x m => by
        rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset z.bot_lt, div_pow, e _ (mem m)]; simp [Φ, ← Complex.exp_nat_mul, mul_div_cancel₀, z])
      (x := ((-1 : ℂ) ^ w • 1, Real.pi * Complex.I)) (y := (1, 0)) ⟨W.mem_core.2 (by simpa using (W.scalars (t := -1) (by simp)).1), trivial⟩ ⟨one_mem _, trivial⟩
    have u : ψ (1, 1) ≠ 0 := fun o => by simpa [o, z] using e _ (W.scalars one_ne_zero)
    simp [Φ, Complex.exp_int_mul, smul_smul, ← mul_zpow, ← mul_assoc] at this
    exact (Complex.isPrimitiveRoot_exp n z).unique (by simpa [u, div_eq_iff] using this)
  refine open scoped Matrix.Norms.Operator in (Units.isOpenEmbedding_val (R := Mat S.r)).isPreconnected_image.1 ?_
  convert! c
  exact Subset.antisymm (image_subset_iff.2 fun _ => W.mem_kernel.1) fun x m => ⟨(a.isUnit m).unit, W.mem_kernel.2 m, rfl⟩

end GaussianFoundations.SlidingFunctions.SatoTate
