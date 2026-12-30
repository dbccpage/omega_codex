import Gln.Reciprocity.FontaineMazur.Local.Infinity.Irreducible.CharacterProducts
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.Effective
import Gln.Reciprocity.FontaineMazur.Local.Towers.Frobenius

noncomputable section

open Real NumberField FontaineMazurTheory.Local.Lattice FontaineMazurTheory.Local.Infinity
open FontaineMazurTheory.Character (AdicBase IsGoodFrobenius IsTate)

namespace FontaineMazurTheory.Local.Hodge.Twist

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {ℓ w w' r : ℕ} [Fact ℓ.Prime] {B : AdicBase ℓ} {bad : Finset ℕ} {H H' : Subgroup Gal(Ω/ℚ)}
  {N N' : ℕ → Level Ω} {d d' : Gal(Ω/ℚ) → B.Adic} {ψ ψ' : K → ℂ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {s : InfinitePlace B.E}

structure IsSlow (bad : Finset ℕ) (N : ℕ → Level Ω) : Prop where
  antitone : Antitone N
  ramified : ∀ n, Primes.ramified (N n).Fixed ⊆ bad
  index : ∃ c : ℝ, ∀ n : ℕ, log (N n).toSubgroup.index ≤ c * (n + 1)

theorem index_pos (N : Level Ω) : (0 : ℝ) < N.toSubgroup.index := mod_cast N.finrank_eq ▸ Module.finrank_pos

theorem IsSlow.inf (h : IsSlow bad N) (k : IsSlow bad N') : IsSlow bad (N ⊓ N') := by
  obtain ⟨a, ha⟩ := h.index
  obtain ⟨b, hb⟩ := k.index
  refine ⟨h.1.inf k.1, fun n => (Lifting.ramified_inf ..).trans (Finset.union_subset (h.2 n) (k.2 n)), a + b, fun n => ?_⟩
  have := log_le_log (index_pos ((N ⊓ N') n)) (Nat.cast_le.2 (Subgroup.index_inf_le (H := (N n).toSubgroup) (K := (N' n).toSubgroup)))
  rw [Nat.cast_mul, log_mul (index_pos _).ne' (index_pos _).ne'] at this
  linarith [ha n, hb n]

theorem IsSlow.discr (h : IsSlow bad N) : ∃ c : ℝ, ∀ n : ℕ, logRootDiscr (N n).Fixed ≤ c * (n + 1) := by
  obtain ⟨c, le⟩ := h.index
  refine ⟨∑ p ∈ bad, (log p + c), fun n => ?_⟩
  rw [Finset.sum_mul]
  refine (Primes.logRootDiscr_le_sum _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (h.ramified n) fun _ _ _ => by positivity).trans
    (Finset.sum_le_sum fun p _ => ?_))
  rw [Level.finrank_eq]
  linarith [le n, show 0 ≤ log p * n by positivity]

variable (T) in
theorem isSlow_level {R : H →* Matrix (Fin r) (Fin r) B.Adic} (h : IsForm B bad w τ R) : IsSlow bad (h.rep T).level := by
  refine ⟨(h.rep T).antitone, h.ramified_level, H.index * (r ^ 2 * B.unit + log H.index), fun n => (h.log_index_level n).trans ?_⟩
  have : 0 ≤ B.unit := log_natCast_nonneg _
  have : (0 : ℝ) ≤ H.index * (r ^ 2 * B.unit + n * log H.index) := by positivity
  linarith

structure IsChar (bad : Finset ℕ) (H : Subgroup Gal(Ω/ℚ)) (d : Gal(Ω/ℚ) → B.Adic) : Prop where
  map_one : d 1 = 1
  map_mul : ∀ {a b}, a ∈ H → b ∈ H → d (a * b) = d a * d b
  levels : ∃ N, IsSlow bad N ∧ ∀ n, ∀ g ∈ N n, B.gen ^ n ∣ d g - 1

namespace IsChar

theorem one : IsChar bad H (1 : Gal(Ω/ℚ) → B.Adic) :=
  ⟨rfl, by simp, fun _ => default, ⟨antitone_const, fun _ => (Lifting.ramified_subset_iff _).2 le_top, 0, fun _ => by
    change log (⊤ : Subgroup Gal(Ω/ℚ)).index ≤ _; simp⟩, by simp⟩

theorem mul (h : IsChar bad H d) (k : IsChar bad H d') : IsChar bad H (d * d') := by
  obtain ⟨N, a, x⟩ := h.levels
  obtain ⟨N', b, y⟩ := k.levels
  exact ⟨by simp [h.1, k.1], fun p q => by simp only [Pi.mul_apply, h.2 p q, k.2 p q]; ring, _, a.inf b,
    fun n g m => by simpa using dvd_mul_sub_mul (x n g m.1) (y n g m.2)⟩

theorem pow (h : IsChar bad H d) : ∀ n : ℕ, IsChar bad H (d ^ n)
  | 0 => pow_zero d ▸ one
  | n + 1 => pow_succ d n ▸ (h.pow n).mul h

theorem inv (h : IsChar bad H d) : IsChar bad H fun g => d g⁻¹ :=
  ⟨by simpa using h.1, fun a b => by rw [mul_inv_rev, h.2 (inv_mem b) (inv_mem a), mul_comm],
    h.levels.imp fun _ => .imp_right fun k n _ m => k n _ (inv_mem m)⟩

theorem inv_mul (h : IsChar bad H d) {g} (m : g ∈ H) : d g⁻¹ * d g = 1 := by rw [← h.2 (inv_mem m) m, inv_mul_cancel, h.1]

theorem of_isForm (T : Tower K Ω G) {R : H' →* Matrix (Fin 1) (Fin 1) B.Adic} (h : IsForm B bad w τ R) (le : H ≤ H') :
    IsChar bad H fun g => (IsForm.adic R g).trace :=
  ⟨(congrArg Matrix.trace (h.rep T).adic_one).trans (by simp),
    fun a b => (congrArg Matrix.trace ((h.rep T).adic_mul (le a) (le b))).trans (by simp [Matrix.trace, Matrix.mul_apply]),
    _, isSlow_level T h, fun _ _ m => by simpa [Matrix.trace] using ((h.rep T).of_mem m).2 0 0⟩

end IsChar

variable (T) in
structure IsPhase (H : Subgroup Gal(Ω/ℚ)) (ψ : K → ℂ) : Prop where
  map_one : ψ 1 = 1
  map_mul : ∀ {a b}, T.gal a ∈ H → T.gal b ∈ H → ψ (a * b) = ψ a * ψ b
  norm_le : ∀ a, ‖ψ a‖ ≤ 1
  lipschitz : ∃ C, ∀ a, ‖ψ a - 1‖ ≤ C * T.lieDist a 1

theorem norm_mul_sub_le {x y e : ℂ} (hx : ‖x‖ ≤ 1) (he : ‖e‖ ≤ 1) : ‖x * y - e‖ ≤ ‖x - 1‖ + ‖y - e‖ := by
  rw [show x * y - e = e * (x - 1) + x * (y - e) by ring]
  grw [norm_add_le, norm_mul, norm_mul, hx, he, one_mul, one_mul]

theorem IsPhase.one : IsPhase T H 1 := ⟨rfl, by simp, by simp, 0, by simp⟩

theorem IsPhase.mul (h : IsPhase T H ψ) (k : IsPhase T H ψ') : IsPhase T H (ψ * ψ') := by
  obtain ⟨C, x⟩ := h.lipschitz
  obtain ⟨C', y⟩ := k.lipschitz
  exact ⟨by simp [h.1, k.1], fun p q => by simp only [Pi.mul_apply, h.2 p q, k.2 p q]; ring,
    fun a => by simpa using norm_mul_le_of_le (h.3 a) (k.3 a), C + C',
    fun a => (norm_mul_sub_le (h.3 a) norm_one.le).trans (by linarith [x a, y a])⟩

theorem exists_twist (V : Rep T B.toBase (Fin r)) (slow : IsSlow bad V.level) (h : IsChar bad V.sub d) (k : IsPhase T V.sub ψ) (β : ℝ) :
    ∃ W : Rep T B.toBase (Fin r), W.sub = V.sub ∧ (∀ g, W.adic g = d g • V.adic g) ∧ W.β = β ∧ (∀ a, W.real a = ψ a • V.real a) ∧
      IsSlow bad W.level ∧ ∀ n, ∀ g ∈ W.level n, B.gen ^ n ∣ d g - 1 := by
  obtain ⟨N, slow', dvd⟩ := h.levels
  obtain ⟨C, x⟩ := k.lipschitz
  obtain ⟨C', y⟩ := V.lipschitz
  exact ⟨{
    sub := V.sub, β
    adic g := d g • V.adic g
    adic_one := by rw [h.1, V.adic_one, one_smul]
    adic_mul a b := by rw [h.2 a b, V.adic_mul a b, smul_mul_smul_comm]
    span := V.span.imp fun _ m X => Submodule.span_le.2 (Set.range_subset_iff.2 fun g => by
      rw [← one_smul B.Adic (V.adic g), ← h.inv_mul g.2, mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)) (m X)
    level := V.level ⊓ N
    antitone := (slow.inf slow').1
    of_mem m := (V.of_mem m.1).imp_right fun e j l => by simpa using dvd_mul_sub_mul (dvd _ _ m.2) (e j l)
    real a := ψ a • V.real a
    real_one := by rw [k.1, V.real_one, one_smul]
    real_mul a b := by rw [k.2 a b, V.real_mul a b, smul_mul_smul_comm]
    norm_le m j l := (norm_mul_le_of_le (k.3 _) (V.norm_le m j l)).trans (one_mul 1).le
    lipschitz := ⟨C + C', fun a j l => (norm_mul_sub_le (k.3 a) (by rw [Matrix.one_apply]; split_ifs <;> simp)).trans
      ((add_le_add (x a) (y a j l)).trans (add_mul ..).ge)⟩ }, rfl, fun _ => rfl, rfl, fun _ => rfl, slow.inf slow', fun n g m => dvd n g m.2⟩

variable (T s bad) in
def HasValues (C : ℝ) (w : ℕ) (d : Gal(Ω/ℚ) → B.Adic) (ψ : K → ℂ) : Prop :=
  ∀ v, (T.prime v).Prime → T.prime v ∉ bad → ∀ κ : K, ∃ c : 𝓞 B.E, d (T.gal (κ⁻¹ * T.sheet v * κ)) = algebraMap _ _ c ∧
    ‖B.emb c‖ ≤ C * √(T.prime v) ^ w ∧ B.emb c s = (√(T.prime v) : ℝ) ^ w * ψ (κ⁻¹ * T.sheet v * κ)

theorem HasValues.mul {C : ℝ} (h : HasValues T bad s 1 w d ψ) (k : HasValues T bad s C w' d' ψ') :
    HasValues T bad s C (w + w') (d * d') (ψ * ψ') := fun v hp good κ => by
  obtain ⟨c, a, l, e⟩ := h v hp good κ
  obtain ⟨c', a', l', e'⟩ := k v hp good κ
  refine ⟨c * c', by rw [Pi.mul_apply, a, a', map_mul], ?_, by rw [map_mul, Pi.mul_apply, Pi.mul_apply, e, e']; ring⟩
  rw [map_mul]; exact (norm_mul_le_of_le l l').trans (le_of_eq (by ring))

theorem good_conj {v} (hp : (T.prime v).Prime) (good : T.prime v ∉ bad) (κ : K) :
    IsGoodFrobenius bad (T.prime v) (T.gal (κ⁻¹ * T.sheet v * κ)) := by
  simpa using IsGoodFrobenius.conj ⟨hp, good, T.isFrobenius v hp⟩ (T.gal κ)

variable (s bad) in
def Agrees (σ : PadicAlgCl ℓ →+* ℂ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) : Prop :=
  ∀ p φ, IsGoodFrobenius bad p φ → ∀ x, B.j x = τ φ → B.embedding s x = σ (τ φ)

theorem hasValues {σ} {R : H →* Matrix (Fin r) (Fin r) B.Adic} {U : K → Matrix (Fin r) (Fin r) ℂ} (h : IsForm B bad w τ R)
    (hU : T.Realises σ H w τ U) (sub : T.bad ⊆ bad) (agree : Agrees bad s σ τ) :
    HasValues T bad s r w (fun g => (IsForm.adic R g).trace) fun a => (U a).trace := fun v hp good κ => by
  obtain ⟨c, e, le⟩ := h.trace (good_conj hp good κ) 1
  have tr := hU.trace_eq v hp (mt (sub ·) good) κ 1
  simp only [pow_one, one_mul] at e le tr
  refine ⟨c, B.toCl_injective (by rw [h.trace_adic, B.toCl_algebraMap, e]), le, (agree _ _ (good_conj hp good κ) _ e).trans ?_⟩
  beta_reduce
  rw [tr, mul_div_cancel₀ _ (by simp [hp.ne_zero])]

variable (T s bad) in
structure IsFactor (H : Subgroup Gal(Ω/ℚ)) (w : ℕ) (d : Gal(Ω/ℚ) → B.Adic) (ψ : K → ℂ) : Prop where
  char : IsChar bad H d
  phase : IsPhase T H ψ
  values : HasValues T bad s 1 w d ψ

theorem IsFactor.mul (h : IsFactor T bad s H w d ψ) (k : IsFactor T bad s H w' d' ψ') : IsFactor T bad s H (w + w') (d * d') (ψ * ψ') :=
  ⟨h.1.mul k.1, h.2.mul k.2, h.3.mul k.3⟩

theorem IsFactor.pow (h : IsFactor T bad s H 1 d ψ) : ∀ n : ℕ, IsFactor T bad s H n (d ^ n) (ψ ^ n)
  | 0 => by rw [pow_zero, pow_zero]; exact ⟨.one, .one, fun _ _ _ _ => ⟨1, by simp⟩⟩
  | n + 1 => by rw [pow_succ, pow_succ]; exact (h.pow n).mul h

theorem isFactor {σ} {R : H' →* Matrix (Fin 1) (Fin 1) B.Adic} (h : IsForm B bad w τ R) (line : IsLine T σ H' w τ ψ) (le : H ≤ H')
    (sub : T.bad ⊆ bad) (agree : Agrees bad s σ τ) : IsFactor T bad s H w (fun g => (IsForm.adic R g).trace) ψ :=
  have one : ψ 1 = 1 := congrFun₂ (IsForm.realised_one line.realises) 0 0
  ⟨.of_isForm T h le, ⟨one, fun a b => line.map_mul (le a) (le b), line.norm_le, line.lipschitz.imp fun _ k a => one ▸ k a 1⟩,
    by simpa [Matrix.trace] using hasValues h line.realises sub agree⟩

variable {x : Gal(Ω/ℚ) →* B.Adic} (cx : IsChar bad H x) (hx : ∀ p φ, IsGoodFrobenius bad p φ → x φ = p)
  {R : H →* Matrix (Fin r) (Fin r) B.Adic} (form : IsForm B bad (w + 2) τ R)
include cx hx form

theorem exists_isTwist (sub : T.bad ⊆ bad) (complex : ∀ c ∈ H, ∀ e : Ω →+* ℂ, ¬ComplexEmbedding.IsConj e c) :
    ∃ V : Rep T B.toBase (Fin r), V.sub = H ∧ (∀ g, V.adic g = x g⁻¹ • IsForm.adic R g) ∧ Poles.IsTwist V bad := by
  obtain ⟨V, eH, adic, β, -, slow, dvd⟩ := exists_twist (form.rep T) (isSlow_level T form) cx.inv .one (w / 2)
  refine ⟨V, eH, adic, fun c m => complex c (eH.le m), sub, slow.ramified, slow.discr,
    ⟨x, fun n g m => by simpa using dvd n _ (inv_mem m), hx⟩, r, fun p φ i g m => (form.trace g i).imp fun c ⟨e, le⟩ => ⟨?_, le.trans ?_⟩⟩
  · rw [adic, Matrix.trace_smul, smul_eq_mul, mul_right_comm, ← hx p φ g, ← map_pow, cx.inv_mul (eH.le m), one_mul]
    exact B.toCl_injective ((form.trace_adic _).trans (by rw [B.toCl_algebraMap, e]))
  · rw [← IsIntegralForm.exp_half_mul g.1, β]
    exact le_of_eq (congrArg (r * exp ·) (by push_cast; ring))

theorem exists_isWeightZero {σ} {U : K → Matrix (Fin r) (Fin r) ℂ} (hU : T.Realises σ H (w + 2) τ U) (conductor : T.LogConductor)
    (sub : T.bad ⊆ bad) (agree : Agrees bad s σ τ) (f : IsFactor T bad s H w d ψ) :
    ∃ V : Rep T B.toBase (Fin r), V.sub = H ∧ (∀ g, V.adic g = (x g⁻¹ ^ (w + 1) * d g) • IsForm.adic R g) ∧
      (∀ a, V.real a = ψ a • U a) ∧ NoPoles.IsWeightZero V s bad := by
  obtain ⟨V, eH, adic, β, real, slow, -⟩ := exists_twist (form.realRep hU) (isSlow_level T form) ((cx.inv.pow (w + 1)).mul f.char) f.phase 0
  replace adic g : V.adic g = (x g⁻¹ ^ (w + 1) * d g) • IsForm.adic R g := adic g
  replace real a : V.real a = ψ a • U a := real a
  refine ⟨V, eH, adic, real, β, conductor, ⟨w + 1, r, fun v hp good κ m => ?_⟩, sub, slow.ramified, slow.discr⟩
  obtain ⟨c, e, le, value⟩ := f.values.mul (hasValues form hU sub agree) v hp good κ
  have sq : √(T.prime v) ^ (w + (w + 2)) = T.prime v ^ (w + 1) := by
    rw [show w + (w + 2) = 2 * (w + 1) by ring, pow_mul, sq_sqrt (by positivity)]
  refine ⟨c, ?_, ?_, fun _ => ?_⟩
  · rw [← e, adic, Matrix.trace_smul, mul_smul, smul_eq_mul, mul_right_comm, ← hx _ _ (good_conj hp good κ), ← mul_pow,
      cx.inv_mul (eH.le m), one_pow, one_mul]; rfl
  · rwa [β, zero_add, exp_nat_mul, exp_log (mod_cast hp.pos), ← sq]
  · rw [value, ← Complex.ofReal_pow, sq, β, real]; simp [mul_comm]

end FontaineMazurTheory.Local.Hodge.Twist
