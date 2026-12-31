import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.ParallelTransport
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.FrobeniusFixedRing

noncomputable section

open DeRhamLocal Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {A G : Type} [NormedCommRing A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]
  [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

namespace Cover

def Pairs (Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)) (x y : A →ₐ[ℂ_[p]] ℂ_[p]) : Type :=
  {h : G × G // 𝒞.gal h.1 ∈ Γ ∧ 𝒞.gal h.2 = 𝒞.gal h.1 ∧ 𝒞.Moves h.1 x x ∧ 𝒞.Moves h.2 y y}

end Cover

namespace LocalAux

section
variable {d : ℕ} {B B' : Type} [NormedCommRing B] [IsUltrametricDist B] [NormedAlgebra ℚ_[p] B] [NormedCommRing B'] [IsUltrametricDist B']
  [NormedAlgebra ℚ_[p] B'] {φ : B →ₐ[ℚ_[p]] B'}

theorem norm_map_le (le : ∀ b, ‖φ b‖ ≤ ‖b‖) (M : Matrix (Fin d) (Fin d) B) : ‖M.map φ‖ ≤ ‖M‖ :=
  (mat_norm_le_iff (norm_nonneg _)).2 fun i j => (le _).trans (mat_norm_entry_le M i j)

theorem summable_of_le [CompleteSpace B] {f : ℕ → Matrix (Fin d) (Fin d) B} {g : ℕ → ℝ} (hg : Summable g) (le : ∀ n, ‖f n‖ ≤ g n) :
    Summable f :=
  Summable.of_norm_bounded (E := Fin d → Fin d → B) hg le

theorem hasSum_map (le : ∀ b, ‖φ b‖ ≤ ‖b‖) {f : ℕ → Matrix (Fin d) (Fin d) B} {a : Matrix (Fin d) (Fin d) B} (h : HasSum f a) :
    HasSum (fun n => (f n).map φ) (a.map φ) :=
  h.map (φ.mapMatrix (m := Fin d)) (AddMonoidHomClass.continuous_of_bound (φ.mapMatrix (m := Fin d)) 1 fun M => by
    rw [one_mul]; exact norm_map_le le M)

end

variable {d : ℕ}

theorem exists_lift {L : ℕ → Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p)} {M C δ : ℝ} (pos : 0 < C) (lt : C * δ < 1) (le : ∀ n, ‖L n‖ ≤ M * C ^ n)
    {k : ℕ} (pole : ∀ n, ∃ N : Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p), tI p ^ k • L n = tI p ^ n • N) {l : ExtendedRobbaInterval p} {s : ExtendedRobbaField p} (hs : ‖s‖ ≤ δ)
    (hr : s * res p (tI p) = res p l) (hf : s * frob p (tI p) = frob p l) : ∃ b : Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p),
      b.map (res p) = res p (tI p) ^ k • ∑' n, s ^ n • (L n).map (res p) ∧
      b.map (frob p) = frob p (tI p) ^ k • ∑' n, s ^ n • (L n).map (frob p) := by
  choose N hN using pole
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans hs
  have geo : Summable fun n : ℕ => M * (C * δ) ^ n := (summable_geometric_of_lt_one (by positivity) lt).mul_left M
  have term : ∀ φ : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p, s * φ (tI p) = φ l → ∀ n,
      (l ^ n • N n).map φ = φ (tI p) ^ k • s ^ n • (L n).map φ := by
    intro φ h n
    ext i j
    have e := congrArg φ (congrFun (congrFun (hN n) i) j)
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_pow] at e
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, ← h, mul_pow]
    linear_combination (-s ^ n) * e
  have bound : ∀ φ : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p, (∀ b, ‖φ b‖ ≤ ‖b‖) → ∀ n, ‖s ^ n • (L n).map φ‖ ≤ M * (C * δ) ^ n := by
    intro φ h n
    calc ‖s ^ n • (L n).map φ‖ ≤ ‖s ^ n‖ * ‖(L n).map φ‖ := norm_smul_le _ _
      _ ≤ δ ^ n * (M * C ^ n) := by
        rw [norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs n) ((norm_map_le h _).trans (le n)) (norm_nonneg _) (by positivity)
      _ = M * (C * δ) ^ n := by ring
  have bound' : ∀ φ : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p, (∀ b, ‖φ b‖ ≤ ‖b‖) → s * φ (tI p) = φ l → ∀ n,
      ‖(l ^ n • N n).map φ‖ ≤ ‖tI p‖ ^ k * (M * (C * δ) ^ n) := by
    intro φ h e n
    rw [term φ e]
    refine (norm_smul_le _ _).trans ?_
    rw [norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h _) k) (bound φ h n) (norm_nonneg _) (by positivity)
  have lr := (isHom_res (p := p)).norm_le
  have lf := (isHom_frob (p := p)).norm_le
  have sum : Summable fun n => l ^ n • N n := by
    refine summable_of_le (geo.mul_left (‖tI p‖ ^ k)) fun n => ?_
    refine (mat_norm_le_iff ((norm_nonneg _).trans (bound' _ lr hr n))).2 fun i j => ?_
    rw [norm_robbaInterval_eq_max, max_le_iff]
    exact ⟨(mat_norm_entry_le ((l ^ n • N n).map (res p)) i j).trans (bound' _ lr hr n),
      (mat_norm_entry_le ((l ^ n • N n).map (frob p)) i j).trans (bound' _ lf hf n)⟩
  have key : ∀ φ : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p, (∀ b, ‖φ b‖ ≤ ‖b‖) → s * φ (tI p) = φ l →
      (∑' n, l ^ n • N n).map φ = φ (tI p) ^ k • ∑' n, s ^ n • (L n).map φ := by
    intro φ h e
    have h₁ := hasSum_map h sum.hasSum
    have h₂ : Summable fun n => s ^ n • (L n).map φ := summable_of_le geo (bound φ h)
    simp only [term φ e] at h₁
    exact h₁.unique (h₂.hasSum.const_smul _)
  exact ⟨_, key _ lr hr, key _ lf hf⟩

open Cover

variable {𝒞} {Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)} {ρ : G → Matrix (Fin d) (Fin d) ℚ_[p]} {η δ : ℝ} {n : ℕ} {x y : A →ₐ[ℂ_[p]] ℂ_[p]}
  {U U' : Matrix (Fin d) (Fin d) (𝒞.Lam (periodsI p))} {L L' : ℕ → Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p)} {s : ExtendedRobbaField p}

variable (𝒞) in
def Over (φ : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p) (Φ : 𝒞.Lam (periodsI p) →ₐ[ℚ_[p]] 𝒞.Lam (periodsB p)) : Prop :=
  (∀ m, ‖Φ m‖ ≤ ‖m‖) ∧ (∀ (g : G) m, Φ (g • m) = g • Φ m) ∧
    (∀ x m, (𝒞.eval (periodsB p)).ev x (Φ m) = φ ((𝒞.eval (periodsI p)).ev x m)) ∧
    ∀ m ∈ 𝒞.Lzero (periodsI p), Φ m ∈ 𝒞.Lzero (periodsB p)

variable {φ : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p} {Φ : 𝒞.Lam (periodsI p) →ₐ[ℚ_[p]] 𝒞.Lam (periodsB p)}

theorem Over.ev (o : Over 𝒞 φ Φ) (x : A →ₐ[ℂ_[p]] ℂ_[p]) (U : Matrix (Fin d) (Fin d) (𝒞.Lam (periodsI p))) :
    (U.map Φ).map ((𝒞.eval (periodsB p)).ev x) = (U.map ((𝒞.eval (periodsI p)).ev x)).map φ := by
  ext i j
  exact o.2.2.1 x _

theorem Over.basis (o : Over 𝒞 φ Φ) (b : IsBasis Γ ρ η U U') : IsBasis Γ ρ η (U.map Φ) (U'.map Φ) := b.map o.1 o.2.1 o.2.2.2

theorem Over.series (o : Over 𝒞 φ Φ) (le : ∀ b, ‖φ b‖ ≤ ‖b‖) (h : IsSeries ρ x U L δ) :
    IsSeries ρ x (U.map Φ) (fun n => (L n).map φ) δ := by
  obtain ⟨M, C, pos, lt, bd⟩ := h.bound
  refine ⟨h.pos, ⟨M, C, pos, lt, fun n => (norm_map_le le _).trans (bd n)⟩, fun σ one near => ?_⟩
  have e : Cover.star ρ σ (U.map Φ) = (Cover.star ρ σ U).map Φ := by
    ext i j
    simp only [Cover.star, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, AlgHom.commutes, o.2.1]
  have := hasSum_map le (h.sum σ one near)
  rw [e, o.ev]
  convert this using 2 with n
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, map_smul]

theorem parallelTransport_mem_frobeniusFixedRing [Γ.FiniteIndex] (sys : 𝒞.IsSystem Γ n ρ) (b : IsBasis Γ ρ η U U') (h : IsSeries ρ x U L δ) (N : 𝒞.IsNear δ x y s)
    (o : Over 𝒞 (res p) Φ) (cmp : ∀ U U' V V' : Matrix (Fin d) (Fin d) (𝒞.Lam (periodsB p)), IsBasis Γ ρ η U U' → IsBasis Γ ρ η V V' →
      ∀ i j, (U' * V) i j ∈ 𝒞.Lzero (periodsB p)) (i j : Fin d) :
    ((∑' n, s ^ n • (L n).map (res p)) * (U'.map Φ).map ((𝒞.eval (periodsB p)).ev y)) i j ∈ FrobeniusFixedRing p := by
  obtain ⟨Ψ, o'⟩ : ∃ Ψ, Over 𝒞 (frob p) Ψ := 𝒞.exists_hom isHom_frob
  obtain ⟨k, pole⟩ := h.exists_pole sys b N.base
  obtain ⟨M, C, pos, lt, bd⟩ := h.bound
  have ft : frob p (tI p) = p * res p (tI p) := frob_logTeichmuller tiltNorm_epsFlat_sub_one_le
  obtain ⟨c, cr, cf⟩ := exists_lift pos lt bd pole N.le N.eq (by rw [ft, frob_logTeichmuller N.flat, ← N.eq]; ring)
  have br := o.basis b
  have bf := o'.basis b
  have sf := o'.series isHom_frob.norm_le h
  rw [← one_mul (U.map Ψ), ← br.inv, mul_assoc] at sf
  have ch := N.change (o.series isHom_res.norm_le h) (cmp _ _ _ _ br bf) sf
  have eq : (∑' n, s ^ n • (L n).map (frob p)) * (U'.map Ψ).map ((𝒞.eval (periodsB p)).ev y) =
      (∑' n, s ^ n • (L n).map (res p)) * (U'.map Φ).map ((𝒞.eval (periodsB p)).ev y) := by
    rw [ch, mul_assoc, ← Matrix.map_mul, mul_assoc, bf.inv, mul_one]
  have er : (c * U'.map ((𝒞.eval (periodsI p)).ev y)).map (res p) = res p (tI p) ^ k •
      ((∑' n, s ^ n • (L n).map (res p)) * (U'.map Φ).map ((𝒞.eval (periodsB p)).ev y)) := by
    rw [Matrix.map_mul, cr, ← o.ev, smul_mul_assoc]
  have ef : (c * U'.map ((𝒞.eval (periodsI p)).ev y)).map (frob p) = frob p (tI p) ^ k •
      ((∑' n, s ^ n • (L n).map (res p)) * (U'.map Φ).map ((𝒞.eval (periodsB p)).ev y)) := by
    rw [Matrix.map_mul, cf, ← o'.ev, smul_mul_assoc, eq]
  have er' := congrFun (congrFun er i) j
  have ef' := congrFun (congrFun ef i) j
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at er' ef'
  exact ⟨k, _, by rw [er', ef', ft, mul_pow, mul_assoc], er'.symm⟩

theorem sim_of_near [Γ.FiniteIndex] (sys : 𝒞.IsSystem Γ n ρ) (b : IsBasis Γ ρ η U U') (h : IsSeries ρ x U L δ)
    (h' : IsSeries (fun g => (ρ g⁻¹)ᵀ) x U'ᵀ L' δ) (N : 𝒞.IsNear δ x y s)
    (cmp : ∀ (ρ : G → Matrix (Fin d) (Fin d) ℚ_[p]) (U U' V V' : Matrix (Fin d) (Fin d) (𝒞.Lam (periodsB p))),
      IsBasis Γ ρ η U U' → IsBasis Γ ρ η V V' → ∀ i j, (U' * V) i j ∈ 𝒞.Lzero (periodsB p)) :
    Sim (fun h : 𝒞.Pairs Γ x y => 𝒞.gal h.1.1) (fun h => ρ h.1.1) fun h => ρ h.1.2 := by
  obtain ⟨Φ, o⟩ : ∃ Φ, Over 𝒞 (res p) Φ := 𝒞.exists_hom isHom_res
  have br := o.basis b
  have sr := o.series isHom_res.norm_le h
  have one := N.dual sr sys br.inv (o.series isHom_res.norm_le h')
  refine ⟨(∑' n, s ^ n • (L n).map (res p)) * (U'.map Φ).map ((𝒞.eval (periodsB p)).ev y),
    ((∑' n, s ^ n • (L' n).map (res p)) * (Uᵀ.map Φ).map ((𝒞.eval (periodsB p)).ev y))ᵀ,
    fun i j => ⟨parallelTransport_mem_frobeniusFixedRing sys b h N o (cmp _) i j, parallelTransport_mem_frobeniusFixedRing sys.dual (b.dual sys) h' N o (cmp _) j i⟩, ?_,
    fun a => N.equivariant sr sys br a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2⟩
  have e : ((Uᵀ.map Φ).map ((𝒞.eval (periodsB p)).ev y))ᵀ = (U.map Φ).map ((𝒞.eval (periodsB p)).ev y) := rfl
  have e' : (U'.map Φ).map ((𝒞.eval (periodsB p)).ev y) * (U.map Φ).map ((𝒞.eval (periodsB p)).ev y) = 1 := by
    rw [← Matrix.map_mul, mul_eq_one_comm.1 br.inv, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Matrix.transpose_mul, e, mul_assoc, ← mul_assoc ((U'.map Φ).map _), e', one_mul, one]

theorem exists_near (base : ∀ n, x (𝒞.T n) = 1) (pos : 0 < δ) (small : p * ‖res p (tI p)‖ * δ < 1) :
    ∃ ε > 0, ∀ c : ℂ_[p], ‖c - 1‖ ≤ ε → ∃ y s, y (𝒞.T 0) = c ∧ 𝒞.IsNear δ x y s := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have q0 : 0 < 𝐪 := inv_pos.2 (zero_lt_one.trans_le p1)
  have t0 : 0 < ‖res p (tI p)‖ := norm_pos_iff.2 res_period_ne_zero
  have r0 : 0 ≤ (periodsB p).r := q0.le.trans (periodsB p).le_r
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (lt_min (pow_pos q0 2) (mul_pos pos t0)) (periodsB p).r_lt
  refine ⟨𝐪 ^ (m + 2), pow_pos q0 _, fun c hc => ?_⟩
  obtain ⟨z, rfl, hz⟩ := exists_flat_near m hc
  obtain ⟨y, rfl⟩ := 𝒞.exists_tiltEval_coordFlat_eq z
  have fl : nrm (𝒞.evT y 𝒞.TiltCoordinate - 1) ≤ 𝐪 :=
    hz.trans (pow_le_of_le_one q0.le (inv_le_one_of_one_le₀ p1) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have nr := (((periodsB p).norm_sub_one_le hz).trans (pow_le_pow_of_le_one r0 (periodsB p).r_lt.le (Nat.le_succ m))).trans hm.le
  rw [le_min_iff] at nr
  refine ⟨y, res p (lg (𝒞.evT y 𝒞.TiltCoordinate)) / res p (tI p), ?_, base, small, fl, nr.1, div_mul_cancel₀ _ res_period_ne_zero, ?_⟩
  · rw [← 𝒞.sharp_root_tiltEval_coordFlat y 0]
    congr 1
    simpa using root_pow₂ 0 (𝒞.evT y 𝒞.TiltCoordinate)
  · rw [norm_div, div_le_iff₀ t0, ← periodLog_eq_res_log fl, Periods.lg, norm_padicBanachLog nr.1]
    exact nr.2

theorem sim_of_eq {x₀ y₀ : A →ₐ[ℂ_[p]] ℂ_[p]} (sys : 𝒞.IsSystem Γ n ρ) (hx : x₀ (𝒞.T 0) = x (𝒞.T 0)) (hy : y₀ (𝒞.T 0) = y (𝒞.T 0))
    (h : Sim (fun h : 𝒞.Pairs Γ x₀ y₀ => 𝒞.gal h.1.1) (fun h => ρ h.1.1) fun h => ρ h.1.2) :
    Sim (fun h : 𝒞.Pairs Γ x y => 𝒞.gal h.1.1) (fun h => ρ h.1.1) fun h => ρ h.1.2 := by
  obtain ⟨a, a1, ma⟩ := 𝒞.conj 1 x x₀ (by rw [padicComplexGalois_one, hx])
  obtain ⟨b, b1, mb⟩ := 𝒞.conj 1 y y₀ (by rw [padicComplexGalois_one, hy])
  have ma' : 𝒞.Moves a x x₀ := fun f => by rw [a1]; exact ma f
  have mb' : 𝒞.Moves b y y₀ := fun f => by rw [b1]; exact mb f
  have inv : ∀ c : G, 𝒞.gal c = 1 → 𝒞.gal c⁻¹ = 1 := fun c e => by rw [map_inv, e, inv_one]
  have mem : ∀ c : G, 𝒞.gal c = 1 → 𝒞.gal c ∈ Γ := fun c e => e ▸ Γ.one_mem
  have cj : ∀ c g : G, 𝒞.gal c = 1 → 𝒞.gal (c * (g * c⁻¹)) = 𝒞.gal g := fun c g e => by
    rw [map_mul, map_mul, inv c e, e, one_mul, mul_one]
  have unit : ∀ c : G, 𝒞.gal c = 1 → IsUnit (ρ c) := fun c e =>
    IsUnit.of_mul_eq_one (ρ c⁻¹) (by rw [← sys.mul _ _ (mem c e) (mem _ (inv c e)), mul_inv_cancel, sys.one])
  let f : 𝒞.Pairs Γ x y → 𝒞.Pairs Γ x₀ y₀ := fun h => ⟨(a * (h.1.1 * a⁻¹), b * (h.1.2 * b⁻¹)), (cj a _ a1).symm ▸ h.2.1,
    ((cj b _ b1).trans h.2.2.1).trans (cj a _ a1).symm, ma'.mul (h.2.2.2.1.mul ma'.inv), mb'.mul (h.2.2.2.2.mul mb'.inv)⟩
  have h₂ := h.comp f
  have e : ((fun h : 𝒞.Pairs Γ x₀ y₀ => 𝒞.gal h.1.1) ∘ f) = fun h : 𝒞.Pairs Γ x y => 𝒞.gal h.1.1 := funext fun h => cj a _ a1
  rw [e] at h₂
  refine ((sim_of_conj (unit _ (inv a a1)) fun h => ?_).trans h₂).trans (sim_of_conj (unit _ b1) fun h => ?_)
  · change ρ h.1.1 * ρ a⁻¹ = ρ a⁻¹ * ρ (a * (h.1.1 * a⁻¹))
    rw [← sys.mul _ _ h.2.1 (mem _ (inv a a1)), ← sys.mul _ _ (mem _ (inv a a1)) ((cj a _ a1).symm ▸ h.2.1), inv_mul_cancel_left]
  · change ρ (b * (h.1.2 * b⁻¹)) * ρ b = ρ b * ρ h.1.2
    have m : 𝒞.gal h.1.2 ∈ Γ := h.2.2.1.symm ▸ h.2.1
    rw [← sys.mul _ _ ((cj b _ b1).symm ▸ m) (mem b b1), ← sys.mul _ _ (mem b b1) m, mul_assoc, inv_mul_cancel_right]

end LocalAux

namespace Cover

theorem exists_sim : ∃ n, ∀ (d : ℕ) (Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)) [Γ.FiniteIndex] (ρ : G → Matrix (Fin d) (Fin d) ℚ_[p]), 𝒞.IsSystem Γ n ρ →
    ∃ δ > 0, ∀ x y : A →ₐ[ℂ_[p]] ℂ_[p], x (𝒞.T 0) = 1 → ‖y (𝒞.T 0) - 1‖ ≤ δ →
      Sim (fun h : 𝒞.Pairs Γ x y => 𝒞.gal h.1.1) (fun h => ρ h.1.1) fun h => ρ h.1.2 := by
  obtain ⟨η, η0, η1, cmp⟩ := 𝒞.exists_compare (periodsB p)
  obtain ⟨n, hn⟩ := 𝒞.exists_basis (periodsI p) η0
  refine ⟨n, fun d Γ _ ρ sys => ?_⟩
  obtain ⟨U, U', b⟩ := hn d Γ ρ sys
  obtain ⟨x₀, base⟩ := 𝒞.point (fun _ => 1) norm_one.le fun _ => one_pow _
  obtain ⟨L, δ, h⟩ := b.exists_series x₀ sys η1
  obtain ⟨L', δ', h'⟩ := (b.dual sys).exists_series x₀ sys.dual η1
  have c0 : 0 ≤ p * ‖res p (tI p)‖ := by positivity
  have pos : 0 < min (min δ δ') (p * ‖res p (tI p)‖ + 1)⁻¹ := lt_min (lt_min h.pos h'.pos) (by positivity)
  obtain ⟨ε, ε0, hε⟩ := LocalAux.exists_near base pos ((mul_le_mul_of_nonneg_left (min_le_right _ _) c0).trans_lt
    (by rw [← div_eq_mul_inv, div_lt_one (by positivity)]; exact lt_add_one _))
  refine ⟨ε, ε0, fun x y hx hy => ?_⟩
  obtain ⟨y₀, s, e, N⟩ := hε _ hy
  exact LocalAux.sim_of_eq sys ((base 0).trans hx.symm) e (LocalAux.sim_of_near sys b
    (h.mono pos ((min_le_left _ _).trans (min_le_left _ _))) (h'.mono pos ((min_le_left _ _).trans (min_le_right _ _))) N (cmp d Γ))

end Cover

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
