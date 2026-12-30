import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.DimensionCountsHiddenNumberProblem
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.NilpotentPartInBox
import Gln.Reciprocity.FontaineMazur.Local.Transport.LogarithmicConductor

noncomputable section

open NumberField Real Filter MeasureTheory Function FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Transport

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {q : ℕ} {B : Base} {r w : ℕ}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)]
  {𝔔 : Ideal (𝓞 Ω)} {s : Situation T.toSites q} {j : ℕ → ℕ} {ε : ℝ} {D : Radii B}
  [∀ k, Module B.Adic (C k)] [∀ s : Situation T.toSites q, s.scale.Moderate C] {Φ : ∀ k, Module.End B.Adic (C k)}
  {y : ∀ k, Pt K → G.points.Point (C k × AdicReg B r k)} {h : ℝ} {Y : ∀ k, Pt K → G.points.Point (AdicReg B r k × RealReg r h k)}
  {ι : InfinitePlace B.E} {U : K → Matrix (Fin r) (Fin r) ℂ} {φ : ℕ → Pt K} {a : 𝓞 B.E} {n : ℕ}

open scoped Matrix ComplexOrder Polynomial

theorem HasMargin.fits_of_margin₂ {α : B.Adic} {Δ H : Radii B} {Q : ℝ} (σ : Shrinking α Δ H) (margin : HasMargin (Q * ε) D) (pos : 0 < ε)
    (q₁ : |degree Δ| ≤ Q) (q₂ : degree H ≤ Q) (q₃ : σ.room * B.unit ≤ Q) :
    Fits D ∧ Fits (D - ε • H) ∧ Fits (D + ε • Δ) ∧ Fits (D - ε • H + (σ.room * ε) • logs B.ϖ) ∧ σ.room * ε * B.unit + degree D ≤ B.unit := by
  have unit := B.unit_pos
  have a₀ : 0 < ε * degree H := mul_pos pos σ.degree_pos
  have a₁ : ε * degree H ≤ Q * ε := by rw [mul_comm Q]; exact mul_le_mul_of_nonneg_left q₂ pos.le
  have b₀ : 0 ≤ σ.room * ε * B.unit := by positivity
  have b₁ : σ.room * ε * B.unit ≤ Q * ε := by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right q₃ pos.le
  have m₁ := margin.1
  have m₂ := margin.2
  refine ⟨margin.fits (by linarith), ⟨?_, ?_⟩, margin.fits_add pos q₁, ⟨?_, ?_⟩, by linarith⟩ <;>
    simp only [map_add, map_sub, map_smul, smul_eq_mul, degree_logs_ϖ] <;> linarith

theorem exists_middle_shape_and_ladder {H : Radii B} (deg : 0 < degree H) {Q : ℝ} (q₀ : B.unit < Q) (t : ℝ) :
    ∃ (ε ε' : ℝ) (b : ℕ) (I : Type) (_ : Finite I) (η : I → ℝ) (𝒟 : I → Radii B),
      (∀ i, 0 < η i) ∧ (∀ i, η i < 1) ∧ (∀ i, HasMargin (Q * η i) (𝒟 i)) ∧ (∃ i, η i = ε ∧ 𝒟 i = (1 / 2 : ℝ) • logs B.ϖ) ∧
      (∀ i ≤ b, ∃ i', η i' = ε' ∧ 𝒟 i' = (1 / 2 : ℝ) • logs B.ϖ + (i * ε') • H) ∧
      t * (B.unit - degree ((1 / 2 : ℝ) • logs B.ϖ + (b * ε') • H)) < ε * degree H / B.unit * log 2 := by
  have unit := B.unit_pos
  have Q0 := unit.trans q₀
  obtain ⟨ε, ε0, hε⟩ : ∃ ε, 0 < ε ∧ ε * (4 * Q) = B.unit := ⟨_, by positivity, div_mul_cancel₀ B.unit (by positivity)⟩
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ, 0 < δ ∧ ε * degree H / B.unit * log 2 = δ := ⟨_, mul_pos (by positivity) (log_pos one_lt_two), rfl⟩
  obtain ⟨b, hb⟩ := exists_lt_nsmul (mul_pos δ0 deg) (t * Q * B.unit)
  rw [nsmul_eq_mul] at hb
  have M0 : 0 < b * degree H + 2 * Q := by positivity
  obtain ⟨ε', ε'0, hε'⟩ : ∃ ε', 0 < ε' ∧ ε' * (b * degree H + 2 * Q) = B.unit / 2 :=
    ⟨_, by positivity, div_mul_cancel₀ (B.unit / 2) M0.ne'⟩
  have b0 : 0 ≤ b * ε' * degree H := by positivity
  have Qε := mul_pos Q0 ε0
  have Qε' := mul_pos Q0 ε'0
  refine ⟨ε, ε', b, Option (Fin (b + 1)), inferInstance, fun i => i.elim ε fun _ => ε',
    fun i => i.elim ((1 / 2 : ℝ) • logs B.ϖ) fun i => (1 / 2 : ℝ) • logs B.ϖ + ((i : ℕ) * ε') • H, ?_, ?_, ?_, ⟨none, rfl, rfl⟩,
    fun i hi => ⟨some ⟨i, Nat.lt_succ_of_le hi⟩, rfl, rfl⟩, ?_⟩
  · rintro (_ | i)
    exacts [ε0, ε'0]
  · rintro (_ | i)
    · exact lt_of_mul_lt_mul_left (a := Q) (show Q * ε < Q * 1 by linarith) Q0.le
    · exact lt_of_mul_lt_mul_left (a := Q) (show Q * ε' < Q * 1 by linarith) Q0.le
  · rintro (_ | i)
    · constructor <;> simp only [Option.elim, map_smul, smul_eq_mul, degree_logs_ϖ] <;> linarith
    · have i0 : 0 ≤ (i : ℕ) * ε' * degree H := by positivity
      have ib : (i : ℕ) * ε' * degree H ≤ b * ε' * degree H := by gcongr; exact Nat.le_of_lt_succ i.2
      constructor <;> simp only [Option.elim, map_add, map_smul, smul_eq_mul, degree_logs_ϖ] <;> linarith
  · have gap : B.unit - degree ((1 / 2 : ℝ) • logs B.ϖ + (b * ε') • H) = 2 * Q * ε' := by
      simp only [map_add, map_smul, smul_eq_mul, degree_logs_ϖ]; linarith
    rw [gap, hδ]
    refine lt_of_mul_lt_mul_right ?_ M0.le
    have : t * (2 * Q * ε') * (b * degree H + 2 * Q) = t * Q * B.unit := by
      rw [show B.unit = 2 * (ε' * (b * degree H + 2 * Q)) by linarith]; ring
    rw [this]
    linarith [mul_pos δ0 Q0]

namespace FarBoxes

variable (Z : FarBoxes T q w R)

theorem ae_lt_finrank [IsAlgClosed Ω] (hq : q.Prime) (conductor : T.LogConductor) (digits : Z.HasRealDigits ι U)
    (unitary : ∀ k, U k ∈ Matrix.unitaryGroup (Fin r) ℂ) (period : HasPeriod T q R Φ) {μ c : ℕ}
    (J : JordanBlock Φ (algebraMap _ B.Adic a) (μ * r) n c) {ω : ℂ} (value : B.emb a ι = exp (w / 2 * log q) * ω) (one_le : 1 ≤ ‖ω‖) :
    ∀ᵐ v, T.prime v = q → ∀ W : Submodule ℂ (Fin r → ℂ),
      (∀ x, (∀ g ∈ localSet (T.kernel v), g.u = log q → U g.sheet *ᵥ x = ω • x) → x ∈ W) → μ < Module.finrank ℂ W := by
  obtain ⟨N, P₀, mild, generic, period⟩ := period
  obtain ⟨h, h0, thin⟩ := exists_pos_mul_lt (log_pos (Nat.one_lt_cast.2 hq.one_lt)) ((T.rank : ℝ) ^ 2)
  have large : exp (growth q B w ι) ≤ ι a := by
    rw [← B.norm_emb_apply, value, norm_mul, Complex.norm_of_nonneg (exp_pos _).le]
    exact le_mul_of_one_le_right (exp_pos _).le one_le
  have ne : a ≠ 0 := by rintro rfl; exact (exp_pos _).not_ge (by simpa using large)
  obtain ⟨σ⟩ := shrinking_of_le (a := a) (ι := ι) (Δ := growth q B w - Pi.single ι h) h0 (by simpa using large)
  obtain ⟨Q, q₀, q₁, q₂, q₃, q₄, q₅⟩ := ((eventually_gt_atTop B.unit).and <|
    (eventually_ge_atTop |degree (growth q B w - Pi.single ι h)|).and <| (eventually_ge_atTop (degree (B := B) (Pi.single ι h))).and <|
    (eventually_ge_atTop (σ.room * B.unit)).and <| (eventually_ge_atTop (4 * h)).and (eventually_ge_atTop |degree (growth q B w)|)).exists
  obtain ⟨ε, ε', b, I, _, η, 𝒟, η0, lt, margin, middle, rungs, gap⟩ := exists_middle_shape_and_ladder σ.degree_pos q₀ ((r : ℝ) ^ 2)
  have fit (i : I) := (margin i).fits_of_margin₂ σ (η0 i) q₁ q₂ q₃
  have ηh (i : I) := mul_pos (η0 i) h0
  have rate (i : I) (S : Scale ℕ) := hasRate_ceil (S := S) (η0 i).le
  have deep (i : I) : ∀ᶠ k : ℕ in atTop, T.rank ^ 2 * log (precision (η i * h) k) ≤ ⌈η i * k⌉₊ * log q := by
    have := η0 i
    filter_upwards with k
    grw [log_precision_le, ← Nat.le_ceil, abs_of_pos (ηh i), ← thin]; linarith
  choose Y regular' fine using fun i : I => digits (D := 𝒟 i) (ηh i) (η0 i) (rate i)
    (by linarith [(margin i).1, mul_le_mul_of_nonneg_right q₄ (η0 i).le]) ((margin i).fits_add (η0 i) q₅).2
  have task (i : I) : ∀ᶠ s in T.generic q, ∀ far (E : s.Model G), (Z.system far E).IsShrinkingHypothesis σ (η i) (𝒟 i) := by
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := fit i
    filter_upwards [Z.eventually_good f₁, Z.eventually_good f₂, Z.eventually_good f₄] with s g₁ g₂ g₄ far E
    exact ⟨η0 i, f₁, f₂, f₃, f₄, f₅, g₁ far E, g₂ far E, g₄ far E⟩
  let P (s : Situation T.toSites q) := P₀ s ∧ (∀ k, Z.start k ≤ s.u k) ∧
    ∀ i, (∀ far (E : s.Model G), (Z.system far E).IsShrinkingHypothesis σ (η i) (𝒟 i)) ∧ Z.IsFineBox s (fun k => ⌈η i * k⌉₊) (η i) (𝒟 i) ι U (Y i)
  filter_upwards [T.ae_exists_isCentre hq, T.ae_frequently_stable (P := P) hq (mild.inf Z.mild)
    (generic.and <| (T.generic_le q Z.start).and <| eventually_all.2 fun i => (task i).and (fine i))
    (.of_forall fun _ => trivial)] with v centre stable hv W hW
  obtain ⟨𝔔, centre⟩ := centre hv
  obtain ⟨y, regular, period⟩ := period 𝔔 centre.isMaximal centre.mem
  replace regular := regular.mono (N' := fun k => N k ⊓ Z.level k) (fun _ => inf_le_left) fun _ => le_rfl
  choose φ mem deg using fun (i : I) (k : ℕ) => centre.isPrimeKernel.exists_mem ⌈η i * k⌉₊
  obtain ⟨X, t, sub, finite, some, rank, span⟩ := exists_projection (W := W) (H := {g ∈ localSet (T.kernel v) | g.u = log q})
    (fun g => (exp (w / 2 * g.u) : ℂ) • U g.sheet - B.emb a ι • 1) (fun g => by
      have : Commute (U g.sheet)ᴴ (U g.sheet) := (unitary _).1.trans (unitary _).2.symm
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      exact Commute.sub_left (.smul_left (.sub_right (this.smul_right _) (.smul_right (.one_right _) _)) _) (.smul_left (.one_left _) _))
    ((centre.isPrimeKernel.exists_mem 1).imp fun _ h => by simpa using h) (n + 1) fun x zero => hW x fun g mem one => by
      have := zero g ⟨mem, one⟩
      simp only [one, value, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, mul_smul, sub_eq_zero] at this
      exact smul_right_injective _ (by simp) this
  obtain ⟨s, -, hs, moves⟩ := ((stable hv).and_eventually <| (T.stable_self ..).and <| eventually_all.2 fun i : I =>
    (Z.stable_moves (P := P) centre (.inr conductor) regular (fun _ => inf_le_right) (fun s h => period s h.1) (fun s h => h.2.1)
      (fun _ => hasRate_const 1) one_pos (fit i).1 (by simpa using (fit i).1)).and <|
    finite.eventually_all.2 fun g hg => Z.stable_coordinates (P := P) centre conductor unitary regular (regular' i) (fun _ => inf_le_right)
      (fun s h => period s h.1) (fun s h => h.2.1) (fun s h => (h.2.2 i).2) (fit i).1
      (eventually_le_of_hasRate (fun S => (rate i S).succ) (lt i)) (deep i) (mem i) (deg i) (sub hg).1 (sub hg).2).exists
  obtain ⟨E, pos⟩ := exists_model_pos s
  have shape (D : Radii B) (e : ℝ) : D + e • (growth q B w - Pi.single ι h) = D + e • growth q B w - Pi.single ι (e * h) := by
    rw [smul_sub, add_sub, ← Pi.single_smul', smul_eq_mul]
  have nonneg (g) (hg : g ∈ t) : 0 ≤ g.u := by rw [(sub hg).2]; positivity
  have keeps (i : I) : ∀ x, periodMap (period s hs.1) E x ∈ (Z.system hs.2.1 E).box (𝒟 i) →
      periodMap (period s hs.1) E (E.map (fun k => (Φ k).toAddMonoidHom) x) ∈ (Z.system hs.2.1 E).box (𝒟 i) := by
    simpa only [pow_one, zero_smul, add_zero] using (moves i).1 hs E
  by_contra! small
  have rank' : (r : ℝ) * X.rank ≤ (μ * r : ℕ) := by
    rw [mul_comm μ]; exact_mod_cast Nat.mul_le_mul_left r (rank.trans small)
  have step (e : ℝ) (D : Radii B) (hD : ∃ i, η i = e ∧ 𝒟 i = D) : (Z.system hs.2.1 E).IsShrinkingHypothesis σ e D ∧
      ∃ L, E.IsDef L ∧ L ≤ (periodMap (period s hs.1) E).range ⊓ (Z.system hs.2.1 E).box D ∧
        (∀ x ∈ L, (fun k : ℕ => algebraMap _ B.Adic a ^ ⌈e * k⌉₊) • x ∈
          (Z.system hs.2.1 E).box (D + e • (growth q B w - Pi.single ι h))) ∧
        E.dim ((periodMap (period s hs.1) E).range ⊓ (Z.system hs.2.1 E).box D) ≤
          E.dim L + len E ((μ * r : ℕ) * (e * degree (B := B) (Pi.single ι h))) := by
    obtain ⟨i, rfl, rfl⟩ := hD
    refine ⟨(hs.2.2 i).1 _ E, ?_⟩
    obtain ⟨L, hL, le, moved, dim⟩ := Z.exists_moved (n := n + 1) (period s hs.1) (hs.2.2 i).2 hs.2.1 E (fit i).1
      (shape (𝒟 i) (η i) ▸ (fit i).2.2.1) ((hs.2.2 i).1 _ E).good ne (rate i _) (deg i) J.nil (keeps i) some nonneg span
      fun g hg => (moves i).2 g hg hs E
    refine ⟨L, hL, le, by rw [shape]; exact moved, dim.trans (add_le_add le_rfl (len_mono E ?_))⟩
    rw [degree_single, mul_left_comm (η i)]
    exact mul_le_mul_of_nonneg_right rank' (by linarith [ηh i])
  have last := (step _ _ (rungs b le_rfl)).1
  have lower := (le_dim_range (period s hs.1) E J.big).trans <|
    BoxSystem.dim_le_dim_inf_box_add_len (hasRate_ceil last.pos.le) _ (smul_mem_range (period s hs.1) E) last.fits
      (fun i _ hi => (step _ _ (rungs i hi)).1) fun i _ hi => (step _ _ (rungs i hi)).2
  obtain ⟨i, rfl, e⟩ := middle
  have upper := BoxSystem.dim_le_of_jordanBlock J (step _ _ ⟨i, rfl, e⟩).1 (rate i _) (periodMap (period s hs.1) E)
    (injective_periodMap _ E) (periodMap_smul _ E)
    (by rw [← e]; exact Z.pow_mem_box (period s hs.1) hs.2.1 E (fit i).1 (keeps i) (n + 1))
    (by
      rw [← e, shape]
      exact Z.smul_pow_mem_box (period s hs.1) (hs.2.2 i).2 hs.2.1 E (fit i).1 (deg i) J.nil (keeps i) (nonneg _ some.some_mem) (unitary _)
        ((moves i).2 _ some.some_mem hs E))
  have short : b * ε' * degree (B := B) (Pi.single ι h) ≤ B.unit / 2 := by
    have := last.fits.2
    simp only [map_add, map_smul, smul_eq_mul, degree_logs_ϖ] at this
    linarith
  have := len_lt E pos (x := (μ * r : ℕ) * B.unit / 2 + ((μ * r : ℕ) * (b * ε' * degree (B := B) (Pi.single ι h)) +
      (r : ℝ) ^ 2 * (B.unit - degree ((1 / 2 : ℝ) • logs B.ϖ + (b * ε') • (Pi.single ι h : Radii B)))))
    (y := (μ * r : ℕ) * B.unit + η i * degree (B := B) (Pi.single ι h) / B.unit * log 2)
    (by linarith [mul_le_mul_of_nonneg_left short (Nat.cast_nonneg (α := ℝ) (μ * r))])
  rw [len_add E _ (_ + _), len_add E (_ * B.unit)] at this
  linarith

end FarBoxes

end FontaineMazurTheory.Local.Transport

namespace FontaineMazurTheory.Local.IsIntegralForm

open Transport

theorem ae_lt_finrank {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {w r q n μ c : ℕ}
    {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {σ : PadicAlgCl ℓ →+* ℂ}
    {U : K → Matrix (Fin r) (Fin r) ℂ} {ω : ℂ} [NeZero r] {B : Character.AdicBase ℓ} {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic}
    (h : IsIntegralForm B bad w R) (hU : T.Realises σ ⊤ w (fun g => B.toCl (R g).trace) U) (conductor : T.LogConductor) {τ}
    (emb : B.embedding τ = σ.comp B.j) (hq : q.Prime) {a : 𝓞 B.E} (value : σ (B.j a) = (√q : ℝ) ^ w * ω) (one_le : 1 ≤ ‖ω‖)
    {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)] [∀ k, Module B.Adic (C k)]
    [∀ s : Situation T.toSites q, s.scale.Moderate C] {Φ : ∀ k, Module.End B.Adic (C k)} (period : HasPeriod T q R Φ)
    (J : JordanBlock Φ (algebraMap _ B.Adic a) (μ * r) n c) :
    ∀ᵐ v, T.prime v = q → μ < Module.finrank ℂ (localEigenspace (T.kernel v) q U ω) := by
  obtain ⟨F⟩ := h.nonempty_far_real hU conductor emb
  filter_upwards [FarBoxes.ae_lt_finrank _ hq conductor (F.hasRealDigits (R := R) (w := w) q rfl rfl rfl trivial)
    (fun _ => hU.unitary trivial) period J
    (by rw [exp_half_mul hq, Complex.ofReal_pow, ← value, B.emb_apply, emb]; rfl) one_le] with v lt hv
  exact lt hv (localEigenspace (T.kernel v) q U ω) fun _ => id

end FontaineMazurTheory.Local.IsIntegralForm
