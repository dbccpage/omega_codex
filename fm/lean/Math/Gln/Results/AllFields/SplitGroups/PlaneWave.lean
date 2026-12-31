import Gln.Results.AllFields.SplitGroups.LocalStructure

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace SectionsAndComplements.Close.SplitReductiveGroups
open ArthurParameters ArthurParameters.Ramified.Tempered ArthurParameters.Spectrum.Induce NumberField IsDedekindDomain Matrix Filter
open ArthurParameters.Chevalley (char char_zpow Disc)
open ArthurParameters.Spectrum (disc valued_disc absNorm_ne_zero)
variable {ι κ n m E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Field E] [NumberField E] {C : Cartan ι} {D : Datum C κ} (G : Split D n) (F : Chevalley C m) (v : HeightOneSpectrum (𝓞 E))

local notation "K" => HeightOneSpectrum.adicCompletion E v
local notation "O" => HeightOneSpectrum.adicCompletionIntegers E v

section
variable {R : Type} [CommRing R] (d : n → ℤ) {X Y : Matrix n n R}

def Up (X : Matrix n n R) : Prop := ∀ a b, d a ≤ d b → X a b = (1 : Matrix n n R) a b

variable {d}

theorem Up.diag (p : Up d X) (a) : X a a = 1 := (p a a le_rfl).trans (one_apply_eq a)

theorem Up.zero (p : Up d X) {a b} (l : d a < d b) : X a b = 0 := (p a b l.le).trans (one_apply_ne (by rintro rfl; exact l.false))

theorem Up.mul (p : Up d X) (q : Up d Y) : Up d (X * Y) := fun a b l => by
  rw [mul_apply, Finset.sum_eq_single a (fun c _ ne => ?_) (by simp), p.diag, one_mul, q a b l]
  obtain h | h := le_or_gt (d a) (d c)
  · rw [p a c h, one_apply_ne ne.symm, zero_mul]
  · rw [q.zero (h.trans_le l), mul_zero]

theorem Up.diag_inv {w : GL n R} (p : Up d w.1) (a) : w⁻¹.1 a a = 1 := by
  let _ := w.invertible
  have t : BlockTriangular w.1 (-d ·) := fun a b l => p.zero (neg_lt_neg_iff.1 l)
  have t' := blockTriangular_inv_of_blockTriangular t
  rw [← coe_units_inv] at t'
  have e := congr($(w.mul_inv) a a)
  rwa [mul_apply, Finset.sum_eq_single a (fun c _ ne => ?_) (by simp), p.diag, one_mul, one_apply_eq] at e
  obtain h | h := le_or_gt (d a) (d c)
  · rw [p a c h, one_apply_ne ne.symm, zero_mul]
  · rw [t' (neg_lt_neg h), mul_zero]

end

variable (D) in
def deep : κ → ℤ := ∑ i, C.reg i • D.coroot i

variable (D) in
theorem deep_pos (i) : 0 < D.root i ⬝ᵥ deep D := by
  rw [deep, Split.dot_coroots, show (D.root i ⬝ᵥ D.coroot ·) = C.A i from funext (D.pairing i)]
  exact C.A_reg_pos i

variable {G} in
theorem up_of_isUnipotent {R : Type} [CommRing R] {u : GL n R} (h : G.IsUnipotent u) : Up (G.wt · ⬝ᵥ deep D) u.1 := fun a b l => by
  have pos {χ} (h : χ ∈ AddSubsemigroup.closure (Set.range D.root)) : 0 < χ ⬝ᵥ deep D := by
    induction h using AddSubsemigroup.closure_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact deep_pos D i
    | add _ _ _ _ p q => rw [add_dotProduct]; exact add_pos p q
  by_contra ne
  have := pos (h.2 a b (sub_ne_zero.2 ne))
  rw [sub_dotProduct, sub_pos] at this
  exact this.not_ge l

theorem tr_entry (μ ν : κ → ℤ) (w : G.points K) (a b) :
    (tr G v μ * w * tr G v ν).1.1 a b = ((disc v).τ ^ (G.wt a ⬝ᵥ μ + G.wt b ⬝ᵥ ν)).1 * w.1.1 a b := by
  simp only [tr, Subgroup.coe_mul, Units.val_mul, G.coe_tor, G.coe_torus, diagonal_mul, mul_diagonal, char_zpow, _root_.zpow_add]
  ring

theorem mem_pow_zero {c : K} : c ∈ (disc v).pow 0 ↔ c ∈ O := by
  rw [Change.KatoIdentity.mem_pow_iff' _ (valued_disc v), neg_zero, WithZero.exp_zero, HeightOneSpectrum.mem_adicCompletionIntegers]

theorem eq_of_conj {μ ν : κ → ℤ} {w : G.points K} (p : Up (G.wt · ⬝ᵥ deep D) w.1.1) (h : tr G v (-ν) * w * tr G v μ ∈ G.integral v) : μ = ν := by
  have key {μ ν : κ → ℤ} {w : G.points K} (p : ∀ a, w.1.1 a a = 1) (h : tr G v (-ν) * w * tr G v μ ∈ G.integral v) (a) :
      G.wt a ⬝ᵥ ν ≤ G.wt a ⬝ᵥ μ := by
    have := ((mem_integral_iff G v).1 h).1 a a
    rw [tr_entry, p, mul_one, ← mem_pow_zero, Disc.zpow_mem_iff, dotProduct_neg] at this
    omega
  have h' : tr G v (-μ) * w⁻¹ * tr G v ν ∈ G.integral v := by
    have := inv_mem h
    rwa [_root_.mul_inv_rev, _root_.mul_inv_rev, tr_neg, inv_inv, ← tr_neg, ← mul_assoc] at this
  have zero := G.mem_of_wt (LinearMap.ker ((dotProductBilin ℤ ℤ).flip (μ - ν))) fun a => by
    change G.wt a ⬝ᵥ (μ - ν) = 0
    rw [dotProduct_sub, sub_eq_zero]
    exact le_antisymm (key p.diag_inv h' a) (key p.diag h a)
  ext k
  have : Pi.single k 1 ⬝ᵥ (μ - ν) = 0 := zero _
  simpa [sub_eq_zero] using this

theorem exists_iwasawa_decomposition₄ (x : G.points K) : ∃ μ, ∃ u ∈ borelUnipotentImage G F v, ∃ k ∈ G.integral v, u * tr G v μ * k = x := by
  obtain ⟨z, u, k, p, q, rfl⟩ := iwasawa F G (disc v) x
  replace q := (G.proj_mem_integral F v).2 (((G.cover F).mem_integral_hyper v).2 q)
  choose b y e using fun k => Disc.IsField.exists_unit (D := disc v) _ (z k).ne_zero
  have e : G.tor z = tr G v b * G.tor fun k => Units.map (algebraMap O K) (y k) :=
    (congrArg G.tor (funext fun k => Units.ext (e k))).trans (map_mul G.tor _ _)
  refine ⟨b, _, unip_tor G F v z _ ⟨u, p, rfl⟩, _, mul_mem (show G.tor (fun k => Units.map (algebraMap O K) (y k)) ∈ G.integral v from
    ⟨_, (G.tor y).2, G.map_torus y _⟩) q, ?_⟩
  rw [mul_assoc, ← mul_assoc (tr G v b), ← e, ← mul_assoc, inv_mul_cancel_right]

def iwasawaCocharacter (x : G.points K) : κ → ℤ := (exists_iwasawa_decomposition₄ G F v x).choose

theorem iwasawaCocharacter_spec (x : G.points K) : ∃ u ∈ borelUnipotentImage G F v, ∃ k ∈ G.integral v, u * tr G v (iwasawaCocharacter G F v x) * k = x := (exists_iwasawa_decomposition₄ G F v x).choose_spec

theorem iwasawaCocharacter_eq {u k : G.points K} (hu : G.IsUnipotent u.1) (hk : k ∈ G.integral v) (μ) : iwasawaCocharacter G F v (u * tr G v μ * k) = μ := by
  obtain ⟨u', p, k', q, e⟩ := iwasawaCocharacter_spec G F v (u * tr G v μ * k)
  generalize iwasawaCocharacter G F v _ = ν at e ⊢
  refine (eq_of_conj G v (w := u'⁻¹ * u) ((up_of_isUnipotent (isUnipotent_of_mem G F v (inv_mem p))).mul (up_of_isUnipotent hu)) ?_).symm
  have : tr G v (-ν) * (u'⁻¹ * u) * tr G v μ = k' * k⁻¹ := by
    rw [tr_neg, eq_mul_inv_iff_mul_eq]
    simp only [mul_assoc] at e ⊢
    rw [← e, inv_mul_cancel_left, inv_mul_cancel_left]
  exact this ▸ mul_mem q (inv_mem hk)

theorem iwasawaCocharacter_mul {u k : G.points K} (hu : u ∈ borelUnipotentImage G F v) (hk : k ∈ G.integral v) (μ x) : iwasawaCocharacter G F v (u * tr G v μ * x * k) = μ + iwasawaCocharacter G F v x := by
  obtain ⟨u', p, k', q, e⟩ := iwasawaCocharacter_spec G F v x
  generalize iwasawaCocharacter G F v x = ν at e ⊢
  rw [← iwasawaCocharacter_eq G F v (isUnipotent_of_mem G F v (mul_mem hu (unip_conj G F v μ u' p))) (mul_mem q hk) (μ + ν), ← e, tr_add]
  simp only [mul_assoc, inv_mul_cancel_left]

theorem tor_eq {ϖ : Kˣ} (val : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) (μ : κ → ℤ) : ∃ k ∈ G.integral v, G.tor (ϖ ^ μ ·) = tr G v μ * k := by
  have one : Valued.v ((disc v).τ⁻¹ * ϖ).1 = 1 := by
    rw [Units.val_mul, map_mul, map_units_inv, valued_disc, val, inv_mul_cancel₀ WithZero.exp_ne_zero]
  have mem : (disc v).τ⁻¹ * ϖ ∈ (O).toSubring.toSubmonoid.units :=
    ⟨one.le, show Valued.v ((disc v).τ⁻¹ * ϖ)⁻¹.1 ≤ 1 by rw [map_units_inv, one, inv_one]⟩
  refine ⟨_, tor_mem_integral G v fun k => zpow_mem mem (μ k), Eq.trans (congrArg G.tor (funext fun k => ?_)) (map_mul G.tor _ _)⟩
  rw [Pi.mul_apply, ← mul_zpow, mul_inv_cancel_left]

variable (C) in
theorem exists_rho : ∃ ρ : ι → ℝ, ∀ j, ∑ i, ρ i * C.A i j = 1 := by
  obtain ⟨c, -, e⟩ : 2 ∈ C.cone := C.sum_pos_roots ▸ sum_mem fun α m => Cartan.Root.Pos.mem_cone (by simpa using m)
  refine ⟨fun i => 2⁻¹ * c i, fun j => ?_⟩
  have : (2 : ℤ) = ∑ i, c i * C.A i j := congr_fun e j
  have : (2 : ℝ) = ∑ i, (c i * C.A i j : ℝ) := by exact_mod_cast this
  simp only [mul_assoc, ← Finset.mul_sum, ← this]
  norm_num

theorem exists_planeWave (g : κ → ℂˣ) : ∃ ρ : ι → ℝ, (∀ j, ∑ i, ρ i * C.A i j = 1) ∧ ∃ iw f,
    IsIwasawaMultiplicative (G.integral v) (borelUnipotentImage G F v) (tr G v) iw f ∧ G.IsPlaneWave v g f ∧ (∀ u ∈ borelUnipotentImage G F v, ∀ x, f (u * x) = f x) ∧
    ∀ μ, f (tr G v μ) = (∏ k, (g k : ℂ) ^ μ k) / ((v.asIdeal.absNorm : ℝ) ^ ∑ i, ρ i * (D.root i ⬝ᵥ μ : ℤ) : ℝ) := by
  obtain ⟨ρ, one⟩ := exists_rho C
  let φ (μ : κ → ℤ) : ℂ := (∏ k, (g k : ℂ) ^ μ k) / ((v.asIdeal.absNorm : ℝ) ^ ∑ i, ρ i * (D.root i ⬝ᵥ μ : ℤ) : ℝ)
  have add (μ ν) : φ (μ + ν) = φ μ * φ ν := by
    have pos : (0 : ℝ) < v.asIdeal.absNorm := Nat.cast_pos.2 (Nat.pos_of_ne_zero (absNorm_ne_zero v))
    simp only [φ, Pi.add_apply, zpow_add₀ (g _).ne_zero, Finset.prod_mul_distrib, dotProduct_add, Int.cast_add, mul_add, Finset.sum_add_distrib,
      Real.rpow_add pos, Complex.ofReal_mul, div_mul_div_comm]
  have mul {u : G.points K} (hu : u ∈ borelUnipotentImage G F v) (μ x) : iwasawaCocharacter G F v (u * tr G v μ * x) = μ + iwasawaCocharacter G F v x := by
    simpa only [mul_one] using iwasawaCocharacter_mul G F v hu (one_mem _) μ x
  refine ⟨ρ, one, iwasawaCocharacter G F v, fun x => φ (iwasawaCocharacter G F v x), ⟨tr_add G v, unip_conj G F v, fun x k q => congrArg φ ?_, fun x => ?_⟩,
    ⟨ρ, one, fun x u μ ϖ k q p val e => congrArg φ ?_⟩, fun u p x => congrArg φ ?_, fun μ => congrArg φ ?_⟩
  · simpa only [tr_zero, one_mul, zero_add] using iwasawaCocharacter_mul G F v (one_mem _) q 0 x
  · obtain ⟨u, p, k, q, e⟩ := iwasawaCocharacter_spec G F v x
    exact ⟨u, p, k, q, e, fun y => ⟨mul p _ y, (congrArg φ (mul p _ y)).trans (add _ _)⟩⟩
  · obtain ⟨j, r, f⟩ := tor_eq G v val μ
    obtain rfl : x = ⟨u, p.1⟩ * G.tor (ϖ ^ μ ·) * k := Subtype.ext e
    rw [f, ← mul_assoc, mul_assoc _ j]
    exact iwasawaCocharacter_eq G F v p (mul_mem r q) μ
  · simpa only [tr_zero, mul_one, zero_add] using mul p 0 x
  · simpa only [one_mul, mul_one] using iwasawaCocharacter_eq G F v (isUnipotent_of_mem G F v (one_mem _)) (one_mem _) μ

theorem eventually_entries {u : G.points K} (h : u ∈ borelUnipotentImage G F v) :
    ∀ᶠ N : ℤ in atTop, ∀ a b, (tr G v (N • deep D) * u * (tr G v (N • deep D))⁻¹).1.1 a b ∈ O := by
  have p := up_of_isUnipotent (isUnipotent_of_mem G F v h)
  refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
  obtain ⟨k, q⟩ := (disc v).exists_mem_pow (u.1.1 a b)
  filter_upwards [eventually_ge_atTop (-k), eventually_ge_atTop 0] with N l pos
  rw [← tr_neg, tr_entry, ← mem_pow_zero, dotProduct_neg, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  obtain le | lt := le_or_gt (G.wt a ⬝ᵥ deep D) (G.wt b ⬝ᵥ deep D)
  · rw [p a b le]
    obtain rfl | ne := eq_or_ne a b
    · rw [one_apply_eq, add_neg_cancel, mul_one]
      exact (disc v).zpow_mem 0
    · rw [one_apply_ne ne, mul_zero]
      exact zero_mem _
  · exact (disc v).mul_mem ((disc v).zpow_mem _) q (by nlinarith)

theorem exists_deep (s : Finset (G.points K)) (h : ∀ u ∈ s, u ∈ borelUnipotentImage G F v) (μ : κ → ℤ) :
    ∃ κ' : κ → ℤ, (∀ i, 0 ≤ D.root i ⬝ᵥ κ') ∧ (∀ i, 0 ≤ D.root i ⬝ᵥ (κ' + μ)) ∧ ∀ u ∈ s, tr G v κ' * u * (tr G v κ')⁻¹ ∈ G.integral v := by
  have a : ∀ᶠ N : ℤ in atTop, ∀ u ∈ s, tr G v (N • deep D) * u * (tr G v (N • deep D))⁻¹ ∈ G.integral v :=
    (eventually_all_finset s).2 fun u m => by
      filter_upwards [eventually_entries G F v (h u m), eventually_entries G F v (inv_mem (h u m))] with N p q
      exact (mem_integral_iff G v).2 ⟨p, by rwa [conj_inv]⟩
  have b (μ : κ → ℤ) : ∀ᶠ N : ℤ in atTop, ∀ i, 0 ≤ D.root i ⬝ᵥ (N • deep D + μ) := eventually_all.2 fun i => by
    filter_upwards [eventually_ge_atTop (-(D.root i ⬝ᵥ μ)), eventually_ge_atTop 0] with N l pos
    have := deep_pos D i
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith
  obtain ⟨N, p, q, r⟩ := ((b 0).and ((b μ).and a)).exists
  exact ⟨_, by simpa only [add_zero] using p, q, r⟩

end SectionsAndComplements.Close.SplitReductiveGroups
