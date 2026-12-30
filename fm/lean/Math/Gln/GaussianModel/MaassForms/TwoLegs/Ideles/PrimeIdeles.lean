import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.IdeleClasses
import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.Action
import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.QuadraticEulerFactors

noncomputable section
namespace Maass.Legs.AutomorphicFormDictionary
open GaussianFoundations Line Adelic NumberField NumberField.mixedEmbedding Matrix Filter Topology
open GaussianFoundations.Ideles (Place Idele Adele arch withArch pnorm inorm)
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] {Q : Quadratic ℓ E} {F : Type} [Field F] [NumberField F] (D : AutomorphicFormDictionary Q F)
open GaussianFoundations.Ideles (primeIdele primeClass)
open scoped Classical
variable {p : Away ℓ} {n : ℕ} {x y : Idele F} {a : (𝔸 ℓ)ˣ} {𝔭 𝔮 : Place F}

structure Supported (p : ℕ) (x : Idele F) : Prop where
  arch : arch x.1 = 1
  off (v : Place F) : (p : 𝓞 F) ∉ v.asIdeal → Ideles.ev v x.1 = 1

structure Spans (p : ℕ) (x : Idele F) : Prop extends Supported p x where
  norm (v : Place F) : (p : 𝓞 F) ∈ v.asIdeal → ‖Ideles.ev v x.1‖ = ‖(p : v.adicCompletion F)‖

structure IsUniformiser (p : Away ℓ) (a : (𝔸 ℓ)ˣ) : Prop where
  fst : a.1.1 = 1
  off : ∀ q ≠ p, ev q a.1.2 = 1
  norm : ‖ev p a.1.2‖ = (p : ℝ)⁻¹

theorem Supported.mul (h : Supported n x) (k : Supported n y) : Supported n (x * y) := ⟨by simp [h.arch, k.arch], fun v m => by simp [h.off v m, k.off v m]⟩

theorem supported_prime (h : (n : 𝓞 F) ∈ 𝔭.asIdeal) : Supported n (primeIdele 𝔭) := ⟨by simp, fun _ k => Ideles.ev_primeIdele_ne fun e => k (e ▸ h)⟩

theorem Spans.div (h : Spans n x) (k : Spans n y) : (x : Cl F) / y ∈ unitsAt F n := by
  have e (v) : Ideles.ev v (x / y).1 = Ideles.ev v x.1 / Ideles.ev v y.1 := by simp only [div_eq_mul_inv, Units.val_mul, map_mul, Ideles.ev_inv]
  have o (v : Place F) (m : (n : 𝓞 F) ∉ v.asIdeal) : Ideles.ev v (x / y).1 = 1 := by rw [e, h.off v m, k.off v m, div_one]
  have u (v) : ‖Ideles.ev v (x / y).1‖ = 1 := by
    by_cases m : (n : 𝓞 F) ∈ v.asIdeal
    · rw [e, norm_div, h.norm v m, ← k.norm v m, div_self (Ideles.norm_ev_pos v y).ne']
    · rw [o v m, norm_one]
  refine ⟨x / y, ⟨⟨fun w => ?_, fun v => ⟨u v, (Ideles.norm_sub_le_max ..).trans ?_⟩⟩, fun v m => Units.ext (o v m)⟩, rfl⟩
  · rw [map_div, Ideles.arch_eq_one_iff.1 h.arch, Ideles.arch_eq_one_iff.1 k.arch, div_one]
  · rw [Ideles.fin_eq_ev, u]; simp

include D in
theorem spans_of_le (h : Supported p x) (l : ∀ v, ‖(p.1 : v.adicCompletion F)‖ ≤ ‖Ideles.ev v x.1‖) (e : inorm x = ((p : ℝ) ^ 2)⁻¹) : Spans p x := by
  let w := Ideles.diag (.mk0 (p.1 : F) (NeZero.ne _)) * x⁻¹
  have k (v) : ‖Ideles.ev v w.1‖ = ‖(p.1 : v.adicCompletion F)‖ / ‖Ideles.ev v x.1‖ := by simp [w, div_eq_mul_inv]
  have a : arch (w * x).1 = p.1 := by simp [w]
  rw [Units.val_mul, map_mul, h.arch, mul_one] at a
  refine ⟨h, fun v _ => le_antisymm ?_ (l v)⟩
  have := Ideles.inorm_le (x := w) (r := p) ⟨Ideles.norm_le_iff_normAtPlace.2 fun w => by
    rw [a, ← map_natCast (mixedEmbedding F), normAtPlace_apply]; simp, fun v => k v ▸ div_le_one_of_le₀ (l v) (_root_.norm_nonneg _)⟩ {v}
  rwa [Finset.prod_singleton, k, D.finrank, map_mul, Ideles.inorm_diag, one_mul, map_inv, e, inv_inv,
    le_mul_iff_one_le_right (pow_pos (mod_cast p.2.1.pos) 2), one_le_div (Ideles.norm_ev_pos v x)] at this

theorem le_norm_prime (h : (n : 𝓞 F) ∈ 𝔭.asIdeal) (v : Place F) : ‖(n : v.adicCompletion F)‖ ≤ ‖Ideles.ev v (primeIdele 𝔭).1‖ := by
  obtain rfl | e := eq_or_ne v 𝔭
  · simpa using Ideles.norm_lt_one_iff.1 (natCast_mem_iff.1 h)
  · simpa [Ideles.ev_primeIdele_ne e] using Ideles.norm_nat_le v n

theorem mem_of_pnorm (h : pnorm 𝔭 = n) : (n : 𝓞 F) ∈ 𝔭.asIdeal := h ▸ Ideal.absNorm_mem _

include D in
theorem spans_inert (h : pnorm 𝔭 = p.1 ^ 2) : Spans p (primeIdele 𝔭) :=
  D.spans_of_le (supported_prime (Frobenius.mem_of_eq h)) (le_norm_prime (Frobenius.mem_of_eq h)) (by simp [h])

include D in
theorem spans_split (ne : 𝔭 ≠ 𝔮) (h : pnorm 𝔭 = p) (k : pnorm 𝔮 = p) : Spans p (primeIdele 𝔭 * primeIdele 𝔮) := by
  refine D.spans_of_le ((supported_prime (mem_of_pnorm h)).mul (supported_prime (mem_of_pnorm k))) (fun v => ?_) (by simp [h, k, sq])
  rw [Units.val_mul, map_mul]
  obtain e | e := ne.ne_or_ne v <;> simp only [Ideles.ev_primeIdele_ne e.symm, one_mul, mul_one] <;> exact le_norm_prime (mem_of_pnorm ‹_›) v

theorem spans_scalar (h : IsUniformiser p a) : Spans p (D.idele (scalar Q a)) := by
  have e (a) : D.proj (D.idele (scalar Q a)).1 = ![a.1, 0] := by
    rw [D.toGL_eq_iff.1 (D.toGL_idele _), coe_scalar, smul_mulVec, one_mulVec]; simp
  refine ⟨⟨?_, fun v m => ?_⟩, fun v m => ?_⟩
  · rw [← map_one arch]
    exact D.real.injective (funext (by simp only [← proj_fst, e, proj_one]; simp [h.fst]))
  · obtain rfl | n := eq_or_ne v D.place
    · simp
    obtain ⟨q, k⟩ := D.exists_away n
    exact (D.ev_proj_eq (y := 1) q).1 (by simp [e, proj_one, h.off q fun e => m (e ▸ k)]) v k
  · have l := D.norm_ev_le (x := (D.idele (scalar Q a⁻¹)).1) (r := (p : ℚ)⁻¹) m (by simp [p.2.1.ne_zero]) (by
      have : ev p a⁻¹.1.2 = (ev p a.1.2)⁻¹ := map_units_inv ((ev p).comp (.snd ℝ (Af ℓ))) a
      rw [e]; simp [this, h.norm])
    rw [map_inv, map_inv, Ideles.ev_inv, Rat.cast_inv, Rat.cast_natCast, norm_inv, norm_inv,
      inv_le_inv₀ (Ideles.norm_ev_pos ..) (norm_pos_iff.2 (NeZero.ne _))] at l
    exact l.antisymm' (by simpa using D.norm_ev_le (x := (D.idele (scalar Q a)).1) (r := p) m (NeZero.ne _) (by simp [e, h.norm]))

theorem map_fst (h : Supported p x) : (D.toGL x).1.1.map (RingHom.fst ℝ (Af ℓ)) = 1 := by
  rw [coe_toGL, map_times, show RingHom.fst ℝ (Af ℓ) ∘ D.proj x.1 = _ from funext (D.proj_fst _), h.arch, ← map_one (algebraMap ℝ (mixedSpace F)),
    real_algebraMap, times_one]

theorem map_ev (h : Supported p x) {q} (n : q ≠ p) : (D.toGL x).1.1.map ((ev q).comp (.snd ℝ (Af ℓ))) = 1 := by
  have := (D.ev_proj_eq (x := x.1) (y := 1) q).2 fun v m => h.off v fun k => n (Subtype.ext (under_unique q.2.1 p.2.1 m k))
  rw [coe_toGL, map_times, ← times_one Q]
  exact congrArg _ (funext (by simpa [proj_one] using this))

theorem isUniformiser_det (h : Supported p x) (e : inorm x = (p : ℝ)⁻¹) : IsUniformiser p (D.toGL x).1.det := by
  have a : (D.toGL x).1.1.det.1 = 1 := ((RingHom.fst ℝ (Af ℓ)).map_det (D.toGL x).1.1).trans (by rw [RingHom.mapMatrix_apply, D.map_fst h, det_one])
  have b (q) (n : q ≠ p) : ev q (D.toGL x).1.1.det.2 = 1 :=
    (((ev q).comp (.snd ℝ _)).map_det (D.toGL x).1.1).trans (by rw [RingHom.mapMatrix_apply, D.map_ev h n, det_one])
  rw [D.inorm_eq, modulus_eq, a, finprod_eq_single _ p fun q n => by rw [b q n, norm_one], h.off _ fun m => D.ne_place m rfl] at e
  exact ⟨a, b, by simpa using e⟩

variable (p) in
def primeUnit : unitGroup ℓ :=
  have h (q : Away ℓ) : ‖(if q = p then 1 else p.1 : ℚ_[q])‖ = 1 := by
    split; exacts [norm_one, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes q.2.1 p.2.1).2 (Subtype.coe_ne_coe.2 ‹_›))]
  ⟨.mkOfMulEqOne (.mk _ (.of_forall fun q => (h q).le)) (.mk (fun q => (if q = p then 1 else p.1)⁻¹) (.of_forall fun q => by rw [norm_inv, h, inv_one]))
    (Af.ext fun q => mul_inv_cancel₀ (norm_ne_zero_iff.1 (ne_zero_of_eq_one (h q)))), h⟩

variable (p) in
def ofPrime : Classes ℓ F := D.ofScalar (expUnit ℓ (Real.log p) * ofUnit ℓ (primeUnit p))

theorem Spans.class_eq (h : Spans p x) : ∃ u ∈ unitsAt F p, toClasses ℓ (x : Cl F) = D.ofPrime p * toClasses ℓ u := by
  let q := Units.map (algebraMap ℚ (𝔸 ℓ)).toMonoidHom (.mk0 p.1 (NeZero.ne _))
  obtain ⟨a, e⟩ := mul_left_surjective (expUnit ℓ (Real.log p) * ofUnit ℓ (primeUnit p)) q
  have k : (Real.exp (Real.log p) * 1 * a.1.1, 1 * (primeUnit p).1.1 * a.1.2) = (((p.1 : ℚ) : ℝ), algebraMap ℚ (Af ℓ) p.1) := congrArg Units.val e
  rw [Prod.mk.injEq, Real.exp_log (mod_cast p.2.1.pos), one_mul] at k
  have l (q : Away ℓ) : (if q = p then 1 else p.1 : ℚ_[q]) * ev q a.1.2 = (p.1 : ℚ) := congrArg (ev q) k.2
  have : IsUniformiser p a := ⟨by simpa [p.2.1.ne_zero] using k.1, fun q n => by simpa [n, p.2.1.ne_zero] using l q, by
    rw [show ev p a.1.2 = p.1 by simpa using l p, Padic.norm_p]⟩
  refine ⟨_, h.div (D.spans_scalar this), ?_⟩
  have z : D.ofScalar q = 1 := D.ofScalar_eq_one.2 ⟨p.1, by
    rw [Rat.cast_natCast, Padic.norm_natCast_eq_one_iff, Nat.coprime_primes Fact.out p.2.1]; exact p.2.2.symm, rfl⟩
  rw [← e, map_mul] at z
  rw [map_div, show D.ofPrime p = toClasses ℓ (D.idele (scalar Q a) : Cl F) from mul_inv_eq_one.1 z, mul_div_cancel]

theorem norm_prime {N : Classes ℓ F →ₜ* Classes ℓ F} (e : ∀ t, N (D.inverseIdeleClass t) = D.ofScalar t.1.det) (h : pnorm 𝔭 = p) :
    ∃ u ∈ unitsAt F p, N (toClasses ℓ (primeClass 𝔭)) = D.ofPrime p * toClasses ℓ u := by
  have s := supported_prime (mem_of_pnorm h)
  have := e (D.toGL (primeIdele 𝔭))
  rw [inverseIdeleClass_apply, D.idele_ext (D.toGL_idele (D.toGL (primeIdele 𝔭))) (by rw [ev_idele, s.off _ fun m => D.ne_place m rfl]), map_inv] at this
  rw [primeClass, inv_injective (this.trans (D.inverseIdeleClass_apply (scalar Q _)))]
  exact (D.spans_scalar (D.isUniformiser_det s (by simp [h]))).class_eq D

theorem eventually_unitsAt {V : Set (Cl F)} (h : V ∈ 𝓝 1) : ∀ᶠ p : ℕ in atTop, p.Prime → unitsAt F p ⊆ V := by
  obtain ⟨M, n, l⟩ := Ideles.exists_U_subset h
  filter_upwards [eventually_gt_atTop M]
  rintro p lt P _ ⟨x, ⟨a, b⟩, rfl⟩
  refine l ⟨x, ⟨a.1, fun v => ⟨(a.2 v).1, ?_⟩⟩, rfl⟩
  by_cases m : (p : 𝓞 F) ∈ v.asIdeal
  · simpa [norm_coprime m (Nat.coprime_of_lt_prime n lt P)] using (a.2 v).2
  · simp [b v m]

theorem exists_isPrimeIdele (g : Generates Q) (h : pnorm 𝔭 = p) {u} (m : u ∈ unitsAt F p) :
    ∃ t m, (D.idele t : Cl F) = primeClass 𝔭 * u ∧ t.1 = finiteAdelicGL m ∧ IsPrimeIdele p m := by
  obtain ⟨u, ⟨a, b⟩, rfl⟩ := m
  have s := (supported_prime (mem_of_pnorm h)).mul (y := u) ⟨(Ideles.mem_level.1 a).1, fun v m => congrArg Units.val (b v m)⟩
  have i : (primeIdele 𝔭 * u).1 ∈ Ideles.integral F := mul_mem (fun v => by
    obtain rfl | n := eq_or_ne v 𝔭
    exacts [Ideles.ev_primeIdele v ▸ Ideles.norm_int_le .., by simp [Ideles.ev_primeIdele_ne n]]) fun v => (a.2 v).1.le
  have d := (D.isUniformiser_det s (by simp [h, Ideles.inorm_of_level a])).norm
  rw [primeClass, ← QuotientGroup.mk_mul]
  generalize primeIdele 𝔭 * u = x at *
  have k (j) : (D.proj x.1 j).2 ∈ Zhat ℓ := ((D.integral_eq g).le (D.mem_integral_iff.1 i).2 j trivial).2
  refine ⟨D.toGL x, GeneralLinearGroup.map (RingHom.snd ℝ (Af ℓ)) (D.toGL x).1,
    congrArg _ (D.idele_ext (D.toGL_idele _) (by rw [ev_idele, s.off _ fun m => D.ne_place m rfl])), Units.ext ?_, fun i j => ?_, fun q n => D.map_ev s n, ?_⟩
  · rw [coe_finiteAdelicGL, ← D.map_fst s]; rfl
  · change ((times Q _).map (RingHom.snd ℝ (Af ℓ))) i j ∈ _
    rw [map_times, show RingHom.snd ℝ (Af ℓ) ∘ D.proj x.1 = (Zhat ℓ).subtype ∘ fun j => ⟨_, k j⟩ from rfl, ← map_times]
    exact Subtype.prop _
  · rw [← d]; exact congrArg (‖ev p ·‖) ((RingHom.snd ℝ (Af ℓ)).map_det _).symm

end Maass.Legs.AutomorphicFormDictionary
