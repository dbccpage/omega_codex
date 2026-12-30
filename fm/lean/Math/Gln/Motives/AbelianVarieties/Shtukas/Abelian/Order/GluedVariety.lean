import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CoactionForGluing
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.ActionModulo
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace ShtukaTheory.Abelian.Order
open Filter Matrix Real

theorem exists_block {S : Set ℕ} [DecidablePred (· ∈ S)]
    (many : ∃ᶠ x : ℕ in atTop, √x ≤ ((Nat.primesLE x).filter (· ∈ S)).card) (n : ℕ) :
    ∃ (k : ℕ) (P : Finset ℕ), n < k ∧ exp (k / 4) ≤ P.card ∧ ∀ p ∈ P, p.Prime ∧ p ∈ S ∧ ⌊log p⌋₊ = k := by
  have big : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ exp (n + 1) + 1 < exp (t / 4) ∧ t + 1 ≤ exp (t / 4) := by
    filter_upwards [eventually_ge_atTop 32,
      (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const four_pos)).eventually_gt_atTop (exp (n + 1) + 1)] with t h k
    exact ⟨by linarith, k, by nlinarith [quadratic_le_exp_of_nonneg (x := t / 4) (by linarith)]⟩
  obtain ⟨x, card, one, large, lin⟩ :=
    (many.and_eventually ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually big)).exists
  simp only [Function.comp] at one large lin
  have pos : (0 : ℝ) < x := (Nat.cast_nonneg x).lt_of_ne fun e => by rw [← e] at one; norm_num at one
  obtain ⟨k, hk, le⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := (Nat.primesLE x).filter (· ∈ S))
    (f := fun p : ℕ => ⌊log p⌋₊) (t := .Iic ⌊log x⌋₊) (b := exp (log x / 4))
    (fun p hp => by
      obtain ⟨a, b⟩ := Nat.mem_primesLE.1 (Finset.mem_filter.1 hp).1
      exact Finset.mem_Iic.2 (Nat.floor_mono (log_le_log (by exact_mod_cast b.pos) (by exact_mod_cast a))))
    Finset.nonempty_Iic (le_trans (by
      have : √x = exp (log x / 4) * exp (log x / 4) := by rw [sqrt_eq_rpow, rpow_def_of_pos pos, ← exp_add]; ring_nf
      rw [this, Nat.card_Iic, nsmul_eq_mul]; gcongr
      push_cast; linarith [Nat.floor_le (log_natCast_nonneg x)]) card)
  refine ⟨k, _, not_le.1 fun small => (large.trans_le le).not_ge ?_, le_trans ?_ le, fun p hp => ?_⟩
  · refine (Nat.cast_le.2 (Finset.card_le_card (t := .range ⌈exp (n + 1)⌉₊) fun p hp => ?_)).trans
      (by simpa using (Nat.ceil_lt_add_one (exp_nonneg (n + 1))).le)
    refine Finset.mem_range.2 (Nat.lt_ceil.2 ((le_exp_log _).trans_lt (exp_lt_exp.2 ((Nat.lt_floor_add_one _).trans_le ?_))))
    rw [(Finset.mem_filter.1 hp).2]; gcongr
  · gcongr; exact (Nat.le_floor_iff (log_natCast_nonneg x)).1 (Finset.mem_Iic.1 hk)
  · simp only [Finset.mem_filter, Nat.mem_primesLE] at hp; tauto

theorem exists_index {S : Set ℕ} [DecidablePred (· ∈ S)]
    (many : ∃ᶠ x : ℕ in atTop, √x ≤ ((Nat.primesLE x).filter (· ∈ S)).card) :
    ∃ (I : Index) (P : I → Finset ℕ), Gluing.ManyPrimes I P ∧ (∀ i, (P i).Nonempty) ∧ (∀ i, ∀ p ∈ P i, p ∈ S) ∧
      ∀ p : I → ℕ, (∀ i, p i ∈ P i) → I.HasSize (fun i => p i) 1 := by
  choose k P lt card mem using exists_block many
  have one (i) : (1 : ℝ) ≤ k i := by exact_mod_cast Nat.one_le_of_lt (lt i)
  have top : Tendsto (fun i => (k i : ℝ)) (hyperfilter ℕ) atTop := tendsto_natCast_atTop_atTop.comp <|
    (tendsto_atTop_mono (fun i => (lt i).le) tendsto_id).mono_left Nat.hyperfilter_le_atTop
  have near (i p) (h : p ∈ P i) : k i ≤ log p ∧ log p ≤ k i + 1 :=
    (mem i p h).2.2 ▸ ⟨Nat.floor_le (log_natCast_nonneg p), (Nat.lt_floor_add_one _).le⟩
  refine ⟨⟨ℕ, _, _, one, top⟩, P, ⟨fun i p h => (mem i p h).1, ⟨2, .of_forall fun i p h => ?_⟩,
    4⁻¹, by norm_num, .of_forall fun i => by simpa [inv_mul_eq_div] using card i⟩,
    fun i => Finset.card_pos.1 (by exact_mod_cast (exp_pos _).trans_le (card i)), fun i p h => (mem i p h).2.1,
    fun p h => ⟨.of_forall fun i => by exact_mod_cast (mem i _ (h i)).1.pos, ?_⟩⟩
  · exact (le_exp_log _).trans (exp_le_exp.2 (by linarith [one i, near i p h]))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun i => 1 + (k i : ℝ)⁻¹)
    (by simpa using top.inv_tendsto_atTop.const_add 1) (fun i => ?_) fun i => ?_ <;> have := one_pos.trans_le (one i)
  · exact (one_le_div this).2 (near i _ (h i)).1
  · exact (div_le_iff₀ this).2 ((near i _ (h i)).2.trans_eq (by field_simp))

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem isAction (V : WeightOne ℓ) : Gluing.IsAction V.H V.base.conj := by
  have conj (σ y) : V.base.conj σ y = V.rep σ * y * V.rep σ⁻¹ := rfl
  have inv {σ} (h : σ ∈ V.H) : V.rep σ * V.rep σ⁻¹ = 1 := by rw [← V.rep_mul h (inv_mem h), mul_inv_cancel, V.rep_one]
  refine ⟨V.isOpen, LinearMap.ext fun y => ?_, fun σ h τ k => LinearMap.ext fun y => ?_, fun n => ?_, V.base.S, fun v h σ i => ?_⟩
  · rw [conj]; simp [V.rep_one]
  · simp only [Module.End.mul_apply, conj, _root_.mul_inv_rev, V.rep_mul h k, V.rep_mul (inv_mem k) (inv_mem h), mul_assoc]
  · obtain ⟨N, -, o, sub⟩ := Reference.exists_subgroup (V.base.cont n)
    refine ⟨⟨N, o⟩, fun σ h k y => ?_⟩
    obtain ⟨z, e : (Adic.L ℤ_[ℓ] : ℤ_[ℓ]) ^ n • z = V.rep σ - 1⟩ := (sub k).2
    refine (mem_mults _ _).2 ⟨(z * y - y * z) * V.rep σ⁻¹, ?_⟩
    rw [← smul_mul_assoc, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, e, conj]
    simp [sub_mul, mul_sub, mul_assoc, inv h]
  · obtain ⟨h, e : V.rep σ = 1⟩ := V.base.unram v σ h i
    have := inv h.1
    rw [e, one_mul] at this
    exact ⟨h.1, LinearMap.ext fun y => by rw [conj, e, this]; simp⟩

variable [Chebotarev] {M : Moduli ℓ} {V : WeightOne ℓ} {g : ℕ} {hg : 0 < g}

theorem exists_matches : ∃ C : ℝ, 1 ≤ C ∧ ∀ {s : Option (HomologyBasisIndex g × HomologyBasisIndex g) → _} {n ν c ε} {B δ : ℝ},
    Gluing.Glued (M.rational hg) V.H V.base.conj s n ν → V.traced.Acts n ν c ε →
    (∀ μ, Gluing.entry (s none) μ = c.map μ ∧ ∀ k, Gluing.entry (s (some k)) μ = μ 1 • ε k) →
    ν ≤ B → C * ν ^ 3 ≤ B → B * ((ℓ : ℝ) ^ n)⁻¹ ≤ δ → δ ≤ 1 → ∃ x K S φ, V.Matches (M.family g) x K S B δ φ := by
  obtain ⟨C, C1, key⟩ := V.traced.exists_matches (HomologyBasisIndex g) (HomologyBasisIndex g × HomologyBasisIndex g) (E := V.E) V.order.ι V.order.injective V.order.ι_smul
    V.order_mem_E fun a h => by
      rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq] at h
      exact Submodule.span_mono (by rintro _ ⟨σ, rfl⟩; exact ⟨_, V.order.ι_rep σ⟩) h
  refine ⟨C, C1, fun {s n ν c ε B δ} G acts ent le cube hδ one => ?_⟩
  let c' := G.u.val.map (algebraMap _ V.O) * c * G.u⁻¹.val.map (algebraMap _ V.O)
  have app (a) : V.traced.app c' a = G.u.val * V.traced.app c a * G.u⁻¹.val := by
    ext1
    simp only [c', Traced.app, map_apply, Matrix.mul_apply, Finset.mul_sum, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      smul_mul_assoc, mul_one, one_mul, map_sum, map_smul, smul_eq_mul, mul_comm _ (G.u⁻¹.val _ _)]
  obtain ⟨φ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := key n ν B δ c' (fun k => G.u.val * ε k * G.u⁻¹.val)
    (acts.conj G.u.isUnit (fun a => by rw [app, Units.inv_mul_cancel_right]; simp) fun k => by rw [Units.inv_mul_cancel_right]; simp)
    cube hδ one
  have comm {σ} (h : σ ∈ G.G₁) (k μ) :
      (M.family g).gal σ G.x.1 * (G.u.val * Gluing.entry (s k) (μ ∘ₗ V.base.conj σ) * G.u⁻¹.val) -
        G.u.val * Gluing.entry (s k) μ * G.u⁻¹.val * (M.family g).gal σ G.x.1 ∈ mults ℤ_[ℓ] _ n := by
    have : (PadicInt.toZModPow n).mapMatrix _ = (PadicInt.toZModPow n).mapMatrix _ := G.comm σ k μ h
    rw [ActsAux.mat_mem_iff]
    generalize (PadicInt.toZModPow (p := ℓ) n).mapMatrix (m := HomologyBasisIndex g) = red at *
    simpa only [← map_mul red, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, Moduli.rational_gal]
      using congrArg (red G.u.val * · * red G.u⁻¹.val) this
  have fix : (IntermediateField.fixedField G.G₁).fixingSubgroup = G.G₁ :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨G.G₁, G.G₁.isClosed_of_isOpen G.isOpen⟩
  refine ⟨G.x.1, .fixedField G.G₁, G.S, φ, G.x.2, fun i σ => congrFun (congrArg Subtype.val (G.fixed σ σ.2)) i,
    (InfiniteGalois.isOpen_iff_finite _).1 (by rw [fix]; exact G.isOpen), fix.trans_le G.le, ?_, G.height.trans le,
    G.sum_log.trans le, fun i h out => ?_, fun h out frob => ?_, h₁, h₂, h₃, h₄, fun σ a b h e => ?_,
    fun u t hu hc σ h => h₆ _ (fun k => ?_) u t hu hc⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, fix]; exact G.index.trans le
  · obtain ⟨w, rfl, rfl⟩ := h.exists_algebraicPrime
    exact (G.integral w h.prime out).2 i
  · obtain ⟨w, rfl, rfl⟩ := h.exists_algebraicPrime
    exact fix.ge (G.unramified w out _ (frob.isInertia h.prime))
  · have inv : V.rep σ⁻¹ * V.rep σ = 1 := by rw [← V.rep_mul (inv_mem σ.2) σ.2, inv_mul_cancel, V.rep_one]
    refine h₅ _ (V.rep σ) (V.rep σ⁻¹) (by rw [← V.rep_mul σ.2 (inv_mem σ.2), mul_inv_cancel, V.rep_one]) (fun a => ?_) a b
      (by rwa [V.ι_rep σ.2])
    convert comm (fix.le h) none (V.traced.tr ∘ₗ .mulLeft _ (V.rep σ * a * V.rep σ⁻¹)) using 3 <;> rw [app, (ent _).1]
    · congr 2; ext1
      change V.traced.tr _ = V.traced.tr (_ * (V.rep σ * _ * V.rep σ⁻¹))
      simp only [mul_assoc, V.traced.comm (V.rep σ), inv, mul_one, ← mul_assoc (V.rep σ⁻¹) (V.rep σ), one_mul]
    · rfl
  obtain ⟨μ, hμ⟩ : ∃ μ : V.O →ₗ[ℤ_[ℓ]] ℤ_[ℓ], μ 1 = 1 := by
    let b := Module.finBasis ℤ_[ℓ] V.O
    obtain ⟨k⟩ := b.index_nonempty
    exact ⟨b.coord k ∘ₗ .mulLeft _ (b k), by simp⟩
  have : V.base.conj σ 1 = 1 := by
    change V.rep σ * 1 * V.rep σ⁻¹ = 1
    have h := G.le (fix.le h)
    rw [mul_one, ← V.rep_mul h (inv_mem h), mul_inv_cancel, V.rep_one]
  simpa only [(ent _).2, LinearMap.comp_apply, this, hμ, one_smul] using comm (fix.le h) (some k) μ

theorem glued_of_seeds {e : Qbar →+* ℂ} (D : Reference.Data M V e) (W : HeightedPlaceSystem) [Gluing.Theorem W] [W.HasShtukas] [M.Germs]
    {C : ℕ} (seeds : ∀ (I : Index) (a : I → D.primes), I.HasSize (fun i => (D.v (a i)).p) 1 → D.Seeds W a hg C) :
    V.Glued M := by
  classical
  obtain ⟨I, P, many, ne, sub, size⟩ := exists_index D.many
  have one : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  replace size (p : I → ℕ) (h : ∀ i, p i ∈ P i) : I.HasSize (fun i => (D.v ⟨p i, sub i _ (h i)⟩).p) 1 := by
    simpa [D.v_p] using size p h
  have low := (HeightedPlaceSystem.HasShtukas.zFacts (W := W) (D.along _ (size _ fun i => (ne i).choose_spec).moderate).base.small).low
    (s := 1) fun _ => one_pos
  obtain ⟨t, n, ν, pos, le, hn, hν, good⟩ := Gluing.Theorem.glue (W := W) (M.rational hg) C
    (fun i (s : Gluing.Seed (Option (HomologyBasisIndex g × HomologyBasisIndex g)) V.O _) ν => ∃ c ε, V.traced.Acts (I.digits ℓ 2 i) ν c ε ∧
      ∀ μ, Gluing.entry (s.c none) μ = c.map μ ∧ ∀ k, Gluing.entry (s.c (some k)) μ = μ 1 • ε k)
    (isAction V) low many ne fun p h => by
      obtain ⟨s, ν, hν, small, fits, ok⟩ := seeds I _ (size p h)
      exact ⟨s, ν, hν, small, fits, ok _ (Index.modulus_digits one 2)⟩
  obtain ⟨C, C1, key⟩ := exists_matches (M := M) (V := V) (hg := hg)
  refine ⟨g, hg, fun κ => ?_⟩
  have neg : I.Negligible fun i => max (κ + 2 : ℝ) (max (ν i) (C * ν i ^ 3)) :=
    (Index.SizeLE.const _).max (hν.max ((hν.pow 3).const_mul C))
  obtain ⟨i, ⟨s, -, ⟨b, hb, c, ε, acts, ent⟩, ⟨G⟩⟩, lt, small⟩ := (good.and ((hn.lt (Index.hasSize_digits one zero_le_two)
    (by linarith)).and (hn.gt_of_sizeLE (neg.pow (κ + 1)) pos))).exists
  have B1 : 1 ≤ max (κ + 2 : ℝ) (max (ν i) (C * ν i ^ 3)) := le_max_of_le_left (by linarith [Nat.cast_nonneg (α := ℝ) κ])
  obtain ⟨x, K, S, φ, h⟩ := key (B := max (κ + 2 : ℝ) (max (ν i) (C * ν i ^ 3))) G
    (acts.mono ((pow_lt_pow_iff_right₀ one).1 lt).le hb) ent (by simp) (by simp)
    (by rw [mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity), ← pow_succ]; exact (le_abs_self _).trans small.le)
    (inv_le_one_of_one_le₀ (one_le_pow₀ B1 (n := κ)))
  exact ⟨x, K, S, _, φ, le_max_left .., h⟩

end ShtukaTheory.Abelian.Order
