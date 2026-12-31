import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.KummerCharacter
import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.CentralExtensionCocycle

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {A G : Type} [NormedCommRing A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]
  [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

namespace Trace

theorem finsum_split {H M : Type} [Group H] [AddCommMonoid M] [DistribMulAction H M] {N N' : Subgroup H} [N'.FiniteIndex]
    (le : N ≤ N') (ν : N' →* Multiplicative (ZMod p)) (ker : ∀ n : N', ν n = 1 ↔ (n : H) ∈ N)
    (n : Multiplicative (ZMod p) → N') (sec : ∀ j, ν (n j) = j) {y : M} (fixed : ∀ σ ∈ N, σ • y = y) :
    ∑ᶠ θ : H ⧸ N, θ.out • y = ∑ᶠ θ : H ⧸ N', θ.out • ∑ j, (n j : H) • y := by
  classical
  haveI : Fintype (H ⧸ N') := Fintype.ofFinite _
  have bij : Function.Bijective fun x : (H ⧸ N') × Multiplicative (ZMod p) => ((x.1.out * n x.2 : H) : H ⧸ N) := by
    constructor
    · rintro ⟨θ, j⟩ ⟨θ', j'⟩ e
      have e1 : (θ.out * n j)⁻¹ * (θ'.out * n j') ∈ N := QuotientGroup.eq.1 e
      have e2 : ((θ.out * n j : H) : H ⧸ N') = ((θ'.out * n j' : H) : H ⧸ N') := QuotientGroup.eq.2 (le e1)
      rw [QuotientGroup.mk_mul_of_mem _ (n j).2, QuotientGroup.mk_mul_of_mem _ (n j').2, QuotientGroup.out_eq',
        QuotientGroup.out_eq'] at e2
      subst e2
      have e3 : ν ((n j)⁻¹ * n j') = 1 := (ker _).2 (by simpa [mul_assoc] using e1)
      rw [map_mul, map_inv, sec, sec, inv_mul_eq_one] at e3
      rw [e3]
    · intro θ
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective θ
      have m : (g : H ⧸ N').out⁻¹ * g ∈ N' := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
      refine ⟨⟨g, ν ⟨_, m⟩⟩, QuotientGroup.eq.2 ?_⟩
      have e3 : ν ((n (ν ⟨_, m⟩))⁻¹ * ⟨_, m⟩) = 1 := by rw [map_mul, map_inv, sec, inv_mul_cancel]
      simpa [mul_assoc] using (ker _).1 e3
  rw [← finsum_comp _ bij, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul N (θ.out * n j)
  rw [hm, mul_smul, fixed _ m.2, mul_smul]

theorem zeta_prim : IsPrimitiveRoot (zeta p 1) p := by
  simpa [zeta] using (eps_prim (p := p) 1).map_of_injective toPadicComplex_injective

theorem sum_val {M : Type} [AddCommMonoid M] (F : ℕ → M) :
    ∑ j : Multiplicative (ZMod p), F j.toAdd.val = ∑ j ∈ Finset.range p, F j := by
  refine Finset.sum_nbij' (fun j => j.toAdd.val) (fun j => Multiplicative.ofAdd (j : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · exact fun j _ => by simpa using ZMod.val_lt _
  · exact fun j _ => by simp
  · exact fun j _ => by simp
  · exact fun j hj => by simpa using ZMod.val_cast_of_lt (by simpa using hj)
  · exact fun j _ => rfl

theorem sum_pow {B : Type} [CommRing B] [Algebra ℂ_[p] B] (v : B) :
    ∑ j ∈ Finset.range p, (1 - zeta p 1 ^ j • v) ^ (p - 1) = p := by
  have hp : p.Prime := Fact.out
  have e (j : ℕ) : (1 - zeta p 1 ^ j • v) ^ (p - 1) =
      ∑ i ∈ Finset.range (p - 1 + 1), (zeta p 1 ^ i) ^ j • ((-v) ^ i * ((p - 1).choose i : B)) := by
    rw [sub_eq_neg_add, ← smul_neg, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, smul_pow, pow_right_comm, smul_mul_assoc]
  simp_rw [e]
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp
  · intro i hi ne
    have lt : i < p := by have := Finset.mem_range.1 hi; have := hp.pos; omega
    have co : i.Coprime p := ((Nat.coprime_of_lt_prime ne lt hp)).symm
    rw [← Finset.sum_smul, (zeta_prim.pow_of_coprime i co).geom_sum_eq_zero hp.one_lt, zero_smul]
  · simp

section
variable {B : Type} [SeminormedAddCommGroup B] [IsUltrametricDist B] {x y : B} {η : ℝ}

theorem add_le (hx : ‖x‖ ≤ η) (hy : ‖y‖ ≤ η) : ‖x + y‖ ≤ η :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem sub_le (hx : ‖x‖ ≤ η) (hy : ‖y‖ ≤ η) : ‖x - y‖ ≤ η := by
  rw [sub_eq_add_neg]; exact add_le hx (by rwa [norm_neg])

end

theorem exists_s {c : ℝ} (lt : 1 < c) : ∃ s : ℝ, 1 < s ∧ s ^ (2 * p) ≤ c ∧ ‖piC p‖ * s ^ (2 * p) < 1 := by
  have e1 : ∀ᶠ s : ℝ in nhds 1, s ^ (2 * p) < c :=
    (continuous_pow _).continuousAt.eventually_lt continuousAt_const (by simpa using lt)
  have e2 : ∀ᶠ s : ℝ in nhds 1, ‖piC p‖ * s ^ (2 * p) < 1 :=
    (continuous_const.mul (continuous_pow _)).continuousAt.eventually_lt continuousAt_const (by simpa using norm_padicPi_lt_one)
  obtain ⟨s, h1, h2, h3⟩ := (((e1.and e2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)))).exists.imp fun s h => And.intro h.2 h.1
  exact ⟨s, h1, h2.le, h3⟩

omit [IsDomain A] [NormOneClass A] [IsUltrametricDist A] in
theorem norm_act (σ : 𝒞.H) (f : A) : ‖σ • f‖ = ‖f‖ := 𝒞.norm_smul σ f

theorem act_smul (σ : 𝒞.H) (c : ℂ_[p]) (f : A) : σ • c • f = c • σ • f := 𝒞.smul_smul_of_one σ.2.1 c f

omit [IsDomain A] [NormOneClass A] [IsUltrametricDist A] in
theorem act_intCast (σ : 𝒞.H) (j : ℤ) : σ • (j : A) = j := map_intCast (MulSemiringAction.toRingHom 𝒞.H A σ) j

theorem exists_character {b : 𝒞.H → A} {z : A} {M η : ℝ} (one : 1 ≤ M) (le : ‖piC p‖ * M ^ p ≤ η) (lt : η < 1)
    (hz : ‖z‖ ≤ M) (hb : ∀ σ, ‖b σ‖ ≤ M) (coc : ∀ σ σ', ‖b (σ * σ') - b σ - σ • b σ'‖ ≤ η)
    (cob : ∀ σ : 𝒞.H, ‖σ • wp p z - wp p z - wp p (b σ)‖ ≤ η) :
    ∃ (ψ : 𝒞.H →* Multiplicative (ZMod p)) (j : 𝒞.H → ℤ),
      (∀ σ, (ψ σ).toAdd = j σ) ∧ ∀ σ : 𝒞.H, ‖σ • z - z - b σ - j σ‖ ≤ η := by
  have le' : ‖piC p‖ ≤ η := (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ one)).trans le
  have near (σ : 𝒞.H) : ∃ j : ℤ, ‖σ • z - z - b σ - j‖ ≤ η := by
    refine 𝒞.exists_int_near le' lt ?_
    have h1 : ‖σ • z - z‖ ≤ M := sub_le (by rwa [norm_act]) hz
    have h2 := (norm_wp_add (p := p) one h1 hz).trans le
    have h3 := (norm_wp_add (p := p) one (sub_le h1 (hb σ)) (hb σ)).trans le
    have h4 := cob σ
    have e : σ • wp p z = wp p (σ • z) := 𝒞.smul_wp σ.2.1 z
    rw [e] at h4
    rw [sub_add_cancel] at h2 h3
    refine le_of_eq_of_le (congrArg norm ?_) (sub_le (sub_le h4 h2) h3)
    ring
  choose j hj using near
  refine ⟨MonoidHom.mk' (fun σ => Multiplicative.ofAdd (j σ : ZMod p)) fun σ σ' => ?_, j, fun _ => rfl, hj⟩
  have h1 := hj σ'
  rw [← norm_act 𝒞 σ, smul_sub, smul_sub, smul_sub, act_intCast, ← mul_smul] at h1
  have h2 : ‖((j (σ * σ') - (j σ + j σ') : ℤ) : A)‖ ≤ η := by
    refine le_of_eq_of_le (congrArg norm ?_) (sub_le (sub_le (add_le h1 (hj σ)) (hj (σ * σ'))) (coc σ σ'))
    push_cast
    ring
  have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((norm_intCast_lt (p := p)).1 (h2.trans_lt lt))
  rw [← ofAdd_add, ← h3]
  push_cast
  rfl

theorem act_unit {z : A} {M η : ℝ} (one : 1 ≤ M) (le : ‖piC p‖ * M ≤ η) (lt : η < 1) (hz : ‖z‖ ≤ M) {σ : 𝒞.H}
    (fixed : σ • wp p z = wp p z) {j : ℤ} (near : ‖σ • z - z - j‖ ≤ η) {m : ℕ} (cong : (m : ZMod p) = j) :
    σ • (1 + piC p • z) = zeta p 1 ^ m • (1 + piC p • z) := by
  have pos := norm_padicPi_pos (p := p)
  have ne : piC p ≠ 0 := norm_pos_iff.1 pos
  have le' : ‖piC p‖ ≤ η := (le_mul_of_one_le_right pos.le one).trans le
  have e : (1 + piC p • z) ^ p = 1 + piC p ^ p • wp p z := by
    rw [wp, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ne), one_smul, add_sub_cancel]
  obtain ⟨k, hk⟩ := exists_eq_zeta_pow_smul (p := p) (u := σ • (1 + piC p • z)) (v := 1 + piC p • z)
    (by rw [← smul_pow', e, smul_add, smul_one, act_smul, fixed])
  have h1 := norm_zeta_pow_sub (p := p) k
  have h2 : ‖zeta p 1 ^ k - 1‖ ≤ ‖piC p‖ := by
    have h3 : ‖(k : ℂ_[p]) * piC p‖ ≤ ‖piC p‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left pos.le (IsUltrametricDist.norm_natCast_le_one _ k)
    have h4 : ‖piC p‖ ^ 2 ≤ ‖piC p‖ := by
      rw [sq]; exact mul_le_of_le_one_left pos.le norm_padicPi_lt_one.le
    simpa using add_le (h1.trans h4) h3
  have h5 : piC p • (σ • z - z - k) = (zeta p 1 ^ k - 1 - k * piC p) • (1 : A) + piC p • (zeta p 1 ^ k - 1) • z := by
    rw [smul_add, smul_one, act_smul] at hk
    simp only [Algebra.smul_def (R := ℂ_[p]), map_sub, map_mul, map_one, map_natCast] at hk ⊢
    linear_combination hk
  have h6 : ‖σ • z - z - k‖ ≤ η := by
    refine le_of_mul_le_mul_left ?_ pos
    rw [← norm_smul, h5]
    refine add_le ?_ ?_
    · rw [norm_smul, norm_one, mul_one]
      exact h1.trans (by rw [sq]; gcongr)
    · rw [norm_smul, norm_smul]
      gcongr
      exact le_trans (by gcongr) le
  have h7 : ‖((k - j : ℤ) : A)‖ ≤ η := by
    refine le_of_eq_of_le (congrArg norm ?_) (sub_le near h6)
    push_cast
    ring
  have h8 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((norm_intCast_lt (p := p)).1 (h7.trans_lt lt))
  rw [← cong, Int.cast_natCast, ZMod.natCast_eq_natCast_iff] at h8
  rw [hk, pow_eq_pow_of_modEq h8 zeta_prim.pow_eq_one]

theorem exists_eigen {N N' : Subgroup 𝒞.H} (h : 𝒞.IsLevel N) (h' : 𝒞.IsLevel N') (sub : N ≤ N')
    (ν : N' →* Multiplicative (ZMod p)) (ker : ∀ n : N', ν n = 1 ↔ (n : 𝒞.H) ∈ N)
    (central : ∀ (σ : 𝒞.H) (n n' : N'), (n' : 𝒞.H) = σ * n * σ⁻¹ → ν n' = ν n) {a : A} {s : ℝ} (one : 1 < s)
    (lt : ‖piC p‖ * s ^ (2 * p) < 1) (le : ‖a‖ ≤ s) (fixed : ∀ n ∈ N', n • a = a) (trace : ∑ᶠ θ : 𝒞.H ⧸ N', θ.out • a = 1) :
    ∃ v : A, ‖1 - v‖ ≤ ‖piC p‖ * s ^ 2 ∧ ∀ n : N', (n : 𝒞.H) • v = zeta p 1 ^ (ν n).toAdd.val • v := by
  have hp : p.Prime := Fact.out
  have two := hp.two_le
  have pos := norm_padicPi_pos (p := p)
  have mono {i : ℕ} (hi : i ≤ 2 * p) : ‖piC p‖ * s ^ i ≤ ‖piC p‖ * s ^ (2 * p) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one.le hi) pos.le
  have m1 : ‖piC p‖ * s ≤ ‖piC p‖ * s ^ (2 * p) := by simpa using mono (i := 1) (by omega)
  have m2 := mono (i := 2) (by omega)
  have one2 : 1 < s ^ 2 := one_lt_pow₀ one two_ne_zero
  obtain ⟨b, f, hb, coc, res, hf, fix, cob⟩ := 𝒞.exists_cocycle h' ν central one.le le fixed trace
  obtain ⟨z, ⟨N'', h'', fixz⟩, rfl, hz⟩ := 𝒞.exists_wp_eq (f := f) ⟨N', h', fix⟩ one2.le (m2.trans_lt lt)
    (hf.trans (by rw [← pow_mul]; exact pow_le_pow_right₀ one.le (by omega)))
  obtain ⟨ψ, j, hψ, hj⟩ := exists_character 𝒞 one2.le (by rw [← pow_mul]) lt hz
    (fun σ => (hb σ).trans (le_self_pow₀ one.le two_ne_zero)) (fun σ σ' => (coc σ σ').trans m1)
    fun σ => (cob σ).trans (mono (by omega))
  have near (n : N') : ‖(n : 𝒞.H) • z - z - (((ν n).toAdd.val + j n : ℤ) : A)‖ ≤ ‖piC p‖ * s ^ (2 * p) := by
    refine le_of_eq_of_le (congrArg norm ?_) (add_le (hj n) ((res n).trans m1))
    rw [Int.cast_add, Int.cast_natCast]
    ring
  obtain ⟨w, hw, eig⟩ := 𝒞.exists_eigen ψ (h.inf h'') (η := ‖piC p‖ * s ^ 2) (fun σ hσ => by
    have h1 := near ⟨σ, sub hσ.1⟩
    rw [(ker ⟨σ, sub hσ.1⟩).2 hσ.1] at h1
    have h2 : ‖(j σ : A)‖ < 1 := by simpa [fixz σ hσ.2] using h1.trans_lt lt
    rw [← toAdd_eq_zero, hψ, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (norm_intCast_lt (p := p)).1 h2) (lt_mul_of_one_lt_right pos one2)
  obtain ⟨w', inv, hw'⟩ := 𝒞.exists_inv ((hw.trans m2).trans_lt lt)
  rw [← hw'] at hw
  refine ⟨(1 + piC p • z) * w', ?_, fun n => ?_⟩
  · have h1 : ‖w'‖ ≤ 1 := by simpa using add_le ((hw.trans m2).trans lt.le) (norm_one (α := A)).le
    have h2 : ‖piC p • z * w'‖ ≤ ‖piC p‖ * s ^ 2 := by
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h1).trans ?_)
      rw [norm_smul]
      gcongr
    rw [norm_sub_rev]
    refine le_of_eq_of_le (congrArg norm ?_) (add_le hw h2)
    ring
  · have h1 := act_unit 𝒞 one2.le m2 lt hz (fix n n.2) (near n) (m := (ν n).toAdd.val + (ψ n).toAdd.val) (by
      rw [Nat.cast_add, Int.cast_add, Int.cast_natCast, ← hψ, ZMod.natCast_zmod_val (ψ n).toAdd])
    have h2 : (zeta p 1 ^ (ψ n).toAdd.val • w) * (n : 𝒞.H) • w' = 1 := by rw [← eig, ← smul_mul', inv, smul_one]
    rw [smul_mul', h1, pow_add]
    generalize 1 + piC p • z = u
    simp only [Algebra.smul_def (R := ℂ_[p]), map_mul] at h2 ⊢
    generalize algebraMap ℂ_[p] A (zeta p 1 ^ (ψ n).toAdd.val) = α at h2 ⊢
    generalize algebraMap ℂ_[p] A (zeta p 1 ^ (ν n).toAdd.val) = β
    linear_combination β * u * w' * h2 - β * α * u * ((n : 𝒞.H) • w') * inv

end Trace

namespace Cover

theorem IsLevel.exists_trace {𝒞 : Cover p A G} {N : Subgroup 𝒞.H} (h : 𝒞.IsLevel N) {c : ℝ} (lt : 1 < c) :
    ∃ a : A, ‖a‖ ≤ c ∧ (∀ n ∈ N, n • a = a) ∧ ∑ᶠ θ : 𝒞.H ⧸ N, θ.out • a = 1 := by
  induction hi : N.index using Nat.strong_induction_on generalizing N c with
  | _ i ih =>
  by_cases top : N = ⊤
  · subst top
    haveI : Unique (𝒞.H ⧸ (⊤ : Subgroup 𝒞.H)) := @uniqueOfSubsingleton _ QuotientGroup.subsingleton_quotient_top (1 : 𝒞.H)
    exact ⟨1, by simpa using lt.le, fun n _ => smul_one n, by rw [finsum_unique, smul_one]⟩
  have hp : p.Prime := Fact.out
  obtain ⟨N', ν, normal, sub, ind, surj, ker, central⟩ := h.exists_central top
  have h' := h.mono sub normal
  haveI := h'.finite
  obtain ⟨s, one, sc, slt⟩ := Trace.exists_s (p := p) lt
  obtain ⟨a, le, fixed, trace⟩ := ih _ (hi ▸ ind) h' one rfl
  obtain ⟨v, hv, eig⟩ := Trace.exists_eigen 𝒞 h h' sub ν ker central one slt le fixed trace
  choose n sec using surj
  have act (m : N') : (m : 𝒞.H) • ((p : ℂ_[p])⁻¹ • (a * (1 - v) ^ (p - 1))) =
      (p : ℂ_[p])⁻¹ • (a * (1 - zeta p 1 ^ (ν m).toAdd.val • v) ^ (p - 1)) := by
    rw [Trace.act_smul, smul_mul', smul_pow', smul_sub, smul_one, eig, fixed _ m.2]
  have fix : ∀ σ ∈ N, σ • ((p : ℂ_[p])⁻¹ • (a * (1 - v) ^ (p - 1))) = (p : ℂ_[p])⁻¹ • (a * (1 - v) ^ (p - 1)) := fun σ hσ => by
    have := act ⟨σ, sub hσ⟩
    rwa [(ker ⟨σ, sub hσ⟩).2 hσ, toAdd_one, ZMod.val_zero, pow_zero, one_smul] at this
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine ⟨_, ?_, fix, ?_⟩
  · have np : ‖(p : ℂ_[p])‖ = 𝐪 := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
    have q0 : (0 : ℝ) < 𝐪 := inv_pos.2 (Nat.cast_pos.2 hp.pos)
    have s0 : 0 ≤ s := zero_le_one.trans one.le
    rw [_root_.norm_smul, norm_inv, np, inv_mul_le_iff₀ q0]
    calc ‖a * (1 - v) ^ (p - 1)‖ ≤ ‖a‖ * ‖1 - v‖ ^ (p - 1) := by rw [← 𝒞.norm_pow]; exact norm_mul_le _ _
      _ ≤ s * (‖piC p‖ * s ^ 2) ^ (p - 1) := by gcongr
      _ = 𝐪 * s ^ (2 * (p - 1) + 1) := by rw [mul_pow, norm_padicPi_pow]; ring
      _ ≤ 𝐪 * c := by
        gcongr
        exact (pow_le_pow_right₀ one.le (by have := hp.pos; omega)).trans sc
  · rw [Trace.finsum_split sub ν ker n sec fix]
    refine Eq.trans (finsum_congr fun θ => ?_) trace
    refine congrArg (θ.out • ·) ?_
    rw [Finset.sum_congr rfl fun j _ => act (n j)]
    simp only [sec]
    rw [← Finset.smul_sum, ← Finset.mul_sum, Trace.sum_val fun j => (1 - zeta p 1 ^ j • v) ^ (p - 1), Trace.sum_pow,
      mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ_[p], inv_smul_smul₀ p0]

end Cover

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
