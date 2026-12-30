import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Defs
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.StrictInequality

noncomputable section

section

open PeriodRingTheory Filter Topology Matrix

namespace FontaineMazurTheory.Local.Parameters.AtEll.PeriodBasis

variable {Ω : Type} [Field Ω] [CharZero Ω] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p} {n : Type} [Fintype n] [DecidableEq n] {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

open Average in
theorem _root_.ReciprocityAllWeights.FrobeniusSemisimplicity₂.exists_isCrystalline_of_matrix [IsGalois ℚ Ω] [IsAlgClosed Ω] {ρ : GalK ℚ_[ℓ] →* Matrix n n 𝕜} (B : PeriodBasis ρ)
    (E : Embedding ℓ 𝔓) {φ : 𝔓.group} (deg : HasDegree 1 φ) {d : ℕ} {X : Matrix n (Fin d) 𝕜} {X' : Matrix (Fin d) n 𝕜}
    {Φ : Matrix (Fin d) (Fin d) 𝕜} (one : X' * X = 1) (flat : (B.weilDeligne E).N * X = 0)
    (inertia : ∀ ι, HasDegree 0 ι → (B.weilDeligne E).act 0 ι * X = X) (semi : (B.weilDeligne E).act 1 φ * X = X * Φ) :
    ∃ Z : Matrix n (Fin d) 𝔹, IsCrystalline ρ Z Φ := by
  simp only [weilDeligne_act, weilDeligne_N] at flat inertia semi
  obtain ⟨f, pos, period⟩ : ∃ f > 0, E.lift φ ^ f ∈ B.H :=
    ⟨_, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, B.H.toSubgroup.pow_index_mem _⟩
  obtain ⟨η, const, val, split⟩ := exists_splitting (ℓ := ℓ) pos
  have power (i : ℕ) : IsWeil i (E.lift φ ^ i) := by simpa using E.isWeil (deg.pow i)
  have base g (m : g ∈ B.H) : Fixes ρ g (B.A * up X) := by rw [fixes_iff, move_mul_up, (fixes_iff ..).1 (B.left g m)]
  have both {g} (a : act g η = η) (b : Fixes ρ g (B.A * up X)) : Fixes ρ g (η • (B.A * up X)) := by
    rw [fixes_iff] at b ⊢; rw [move_smul, weil_zero, a, b]
  have fixes g := fixes_sum g E deg ((Eventually.and const B.H.mem_nhds_one).mono fun g k => both k.1 (base g k.2))
    (fun ι hι => both ((split 0 _ (E.isWeil hι)).1 (dvd_zero f)) (by rw [fixes_iff, move_apply, B.weil_mul_up (E.isWeil hι), inertia ι hι]))
    (both ((split f _ (power f)).1 dvd_rfl) (base _ period))
  refine ⟨_, fixes, ?_, ?_, fun Y zero => ?_⟩
  · have : (η • (B.A * up X)).map (der ℓ) = η • (B.A * up X).map (der ℓ) := by ext; simp [der_mul, der_constant const]
    rw [← LinearMap.mapMatrix_apply, map_sum]
    simp only [LinearMap.mapMatrix_apply, der_move, this, B.der_mul_up, flat, map_zero, Matrix.mul_zero, smul_zero, Finset.sum_const_zero]
  · have : η • (B.A * up X) * up Φ = move ρ 1 (E.lift φ) (η • (B.A * up X)) := by
      rw [move_smul, (E.isWeil deg).constant const, move_apply, B.weil_mul_up (E.isWeil deg), semi, up_mul, Matrix.smul_mul, Matrix.mul_assoc]
    conv_lhs => rw [← move_frob ρ, ← (fixes_iff ..).1 (fixes (E.lift φ))]
    simp only [map_sum, Matrix.sum_mul, ← move_mul_up, this, move_move, one_mul, ← pow_succ, ← pow_succ', add_zero, zero_add]
  have term g : B.coords (move ρ 0 g (η • (B.A * up X))) = value ℓ (act g η) • B.coords (move ρ 0 g (B.A * up X)) := by
    rw [move_smul, weil_zero, coords, Matrix.mul_smul]
    exact Matrix.ext fun a b => value_mul (act_mem const g) <| fixed_le B.H.mem_nhds_one fun k m =>
      (B.right k m).act_mul ((base _ (B.H.isNormal'.conj_mem' k m g)).weil 0) a b
  have sum (Z : ℕ → Matrix n (Fin d) 𝔹) : B.coords (∑ i ∈ .range f, Z i) = ∑ i ∈ .range f, B.coords (Z i) := by
    rw [coords, Matrix.mul_sum]; exact map_sum (value ℓ).mapMatrix ..
  have mul (Z : Matrix n (Fin d) 𝔹) : B.coords (Z * up Y) = B.coords Z * Y := by
    rw [coords, coords, ← Matrix.mul_assoc]
    generalize B.A' * Z = Z'
    ext; simp only [map_apply, mul_apply, map_sum, up_apply, mul_comm (Z' _ _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (Y _ _)]
  have := congrArg (X' * B.coords ·) zero
  simp only [mul, sum, term] at this
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 pos) fun i m ne => by
    rw [(split i _ (power i)).2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ne) (Finset.mem_range.1 m)), zero_smul],
    pow_zero, act_one, AlgHom.one_apply, val, one_smul, move_one, coords_mul, ← Matrix.mul_assoc, one] at this
  simpa [coords] using this

end FontaineMazurTheory.Local.Parameters.AtEll.PeriodBasis

end

section

open PeriodRingTheory Filter Topology Matrix MeasureTheory NumberField FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Parameters.AtEll

open scoped FontaineMazurTheory.Local.Periods

variable {ℓ r d w : ℕ} [hℓ : Fact ℓ.Prime]

local notation "𝕜" => PadicAlgCl ℓ

namespace IsCrystalline

open Crystal

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {e : Ω →+* PadicAlgCl ℓ}
  [IsAlgClosed Ω] {ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {Z : Matrix (Fin r) (Fin d) (PeriodRing ℓ)}
  {Φ : Matrix (Fin d) (Fin d) (PadicAlgCl ℓ)} {α : PadicAlgCl ℓ} {bad : Finset ℕ}

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {X : Window.Models}
  {σ : PadicAlgCl ℓ →+* ℂ} {U : K → Matrix (Fin r) (Fin r) ℂ} {ω : ℂ} (adm : IsAdmissible ρ)
  (span : Submodule.span (PadicAlgCl ℓ) (Set.range ρ) = ⊤) (ar : IsArithmetic bad ⊤ w fun g => (ρ g).trace)
  (windows : Window.HasWindows G T.places X) (conductor : T.LogConductor) (hU : T.Realises σ ⊤ w (fun g => (ρ g).trace) U)
  (val : σ α = (√ℓ : ℝ) ^ w * ω) (one_le : 1 ≤ ‖ω‖) (nil : IsNilpotent (Φ - α • 1)) (nz : Φ - α • 1 ≠ 0)
include adm span ar windows conductor hU val one_le nil nz

theorem _root_.ReciprocityAllWeights.FrobeniusSemisimplicity₂.ae_lt_of_integral [NeZero r] (h : IsCrystalline (ρ.comp (Periods.restrict e)) (tt ℓ • Z) Φ) (mem : ∀ a i, Z a i ∈ entire ℓ)
    (small : ∀ i j, ‖Φ i j‖ ≤ 1) (integral : IsIntegral ℤ α) :
    ∀ᵐ v, T.prime v = ℓ → d < Module.finrank ℂ (localEigenspace (T.kernel v) ℓ U ω) := by
  obtain ⟨P, forms⟩ := exists_isIntegralForm ρ (Monodromy.continuous_of_trace span ar.continuous) span ar
  obtain ⟨B, ⟨⟨m, step⟩, τ, emb⟩, ⟨R, form, eq⟩, ⟨a, rfl⟩, lifts, field⟩ := ((Periods.frequently_hasStep σ).and_eventually <| forms.and <|
    (eventually_mem_range integral.tower_top).and <| (eventually_all.2 fun i => eventually_all.2 fun j => eventually_integer (small i j)).and <|
      eventually_all.2 fun a => eventually_all.2 fun i => eventually_isOver (tt_mul_mem (up_mul_mem mem P.val a i))).exists
  obtain ⟨a, rfl⟩ : ∃ b : 𝓞 B.E, (b : B.E) = a := ⟨⟨a, (isIntegral_algHom_iff B.j.toIntAlgHom B.j.injective).1 integral⟩, rfl⟩
  obtain ⟨Φ, rfl⟩ : ∃ Ψ : Matrix _ _ B.Adic, Ψ.map B.toCl = Φ := ⟨.of fun i j => (lifts i j).choose, Matrix.ext fun i j => (lifts i j).choose_spec⟩
  obtain ⟨D, system⟩ := exists_isSystem (e := e) (R := R) (Φ := Φ) (Z := up P.val * Z)
    (by simpa only [eq, Matrix.mul_smul, MonoidHom.comp_apply] using h.conj P) (up_mul_mem mem _) field
  have dR i j : (fun g => B.toCl (R g i j)) ∈ Periods.deRhamAlgClosure ℓ Ω := by
    convert mem_deRhamAlgClosure (adm.form (entryLinearMap 𝕜 𝕜 i j ∘ₗ .mulRight _ P⁻¹.val ∘ₗ .mulLeft _ P.val)) with g
    exact congrFun₂ (eq g) i j
  have key : B.toCl.mapMatrix (Φ - algebraMap _ B.Adic a • 1) = Φ.map B.toCl - B.j a • 1 := by
    rw [map_sub]
    simp only [smul_one_eq_diagonal, RingHom.mapMatrix_apply, diagonal_map (map_zero _), B.toCl_algebraMap]
  have nil' : IsNilpotent (Φ - algebraMap _ B.Adic a • 1) := by
    rw [← IsNilpotent.map_iff (f := B.toCl.mapMatrix) (Matrix.map_injective B.toCl_injective), key]
    exact nil
  have nz' : Φ - algebraMap _ B.Adic a • 1 ≠ 0 := fun zero => nz (key.symm.trans (by rw [zero, map_zero]))
  obtain ⟨s, c, J⟩ := Transport.exists_jordanBlock_level (r := r) nil' nz'
  exact form.ae_lt_finrank (by simpa only [AddMonoidHom.map_trace B.toCl, eq, trace_units_conj] using hU) conductor emb hℓ.out val
    one_le (system.hasPeriod form step dR T windows) J

theorem _root_.ReciprocityAllWeights.FrobeniusSemisimplicity₂.ae_lt_of_isCrystalline (h : IsCrystalline (ρ.comp (Periods.restrict e)) Z Φ) :
    ∀ᵐ v, T.prime v = ℓ → d < Module.finrank ℂ (localEigenspace (T.kernel v) ℓ U ω) := by
  obtain rfl | _ := eq_zero_or_neZero d
  · exact absurd (Subsingleton.elim ..) nz
  have : NeZero r := ⟨by rintro rfl; exact one_ne_zero (h.independent (l := Fin d) 1 (Subsingleton.elim ..))⟩
  have small i j : ∀ᶠ N : ℕ in atTop, ‖(ℓ : 𝕜) ^ N * Φ i j‖ ≤ 1 :=
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Adic.norm_prime_lt ℓ)).mul_const (Φ i j)).norm.eventually_le_const (by simp)
  obtain ⟨N, mem, small, integral⟩ := ((eventually_all.2 fun a => eventually_all.2 fun i =>
    eventually_mem_entire (z := Z a i) (congrFun₂ h.flat a i)).and <| (tendsto_add_atTop_nat 1).eventually <|
      (eventually_all.2 fun i => eventually_all.2 (small i)).and (h.eventually_isIntegral nil adm ar)).exists
  let T' : Tower K Ω G := { T with
    bad := insert ℓ T.bad
    jointCover L :=
      have ⟨K', a, b, law, f, V, Q, c, sub, ker⟩ := T.jointCover L
      ⟨K', a, b, law, f, V, Q, c, sub.trans (Finset.union_subset_union_left (Finset.subset_insert ..)), ker⟩ }
  have tr g : (AtEll.twist ρ (N + 1) g).trace = inverseCyclotomic Ω ℓ g ^ (N + 1) * (ρ g).trace := trace_smul ..
  refine ReciprocityAllWeights.FrobeniusSemisimplicity₂.ae_lt_of_integral (T := T') (e := e) (σ := σ) (bad := bad) (w := w + 2 * (N + 1)) (Z := tt ℓ ^ N • Z) (Φ := (ℓ : 𝕜) ^ (N + 1) • Φ)
    (adm.twist (N + 1)) ?_ (by simpa only [tr] using Periods.isArithmetic_twist ar (N + 1)) windows conductor
    ⟨hU.map_mul, hU.unitary, hU.zero, by simp, hU.lipschitz, fun v hp good κ i => ?_⟩ ?_ one_le
    (by rw [mul_smul, ← smul_sub]; exact nil.smul _)
    (by rw [mul_smul, ← smul_sub]; exact smul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hℓ.out.ne_zero)) nz)
    (by rw [smul_smul, ← pow_succ']; exact h.twist _) mem small integral
  · refine top_unique (span.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_)))
    exact (Submodule.smul_mem_iff _ (((Group.isUnit g).map (inverseCyclotomic Ω ℓ)).pow (N + 1)).ne_zero).1 (Submodule.subset_span ⟨g, rfl⟩)
  · obtain ⟨ne, good⟩ := not_or.1 (Finset.mem_insert.not.1 good)
    have value : inverseCyclotomic Ω ℓ (T.gal (κ⁻¹ * T.sheet v ^ i * κ)) = T.prime v ^ i := by
      rw [← (isTate_inverseCyclotomic (Ω := Ω) (ℓ := ℓ)).apply ⟨hp, Finset.notMem_singleton.2 ne, T.isFrobenius v hp⟩, ← map_pow, ← map_pow,
        map_mul, map_mul, mul_comm, ← map_mul, ← map_mul, mul_inv_cancel_left]
    refine (hU.trace_eq v hp good κ i).trans ?_
    change _ = σ (AtEll.twist ρ (N + 1) (T.gal (κ⁻¹ * T.sheet v ^ i * κ))).trace / (√(T.prime v) : ℝ) ^ _
    rw [tr, value, map_mul σ, ← pow_mul, map_pow σ, map_natCast, show i * (w + 2 * (N + 1)) = 2 * (i * (N + 1)) + i * w by ring, pow_add,
      sqrt_pow_two_mul, mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))]
  · rw [map_mul, map_pow, map_natCast, val, pow_add _ w, sqrt_pow_two_mul]; ring

end IsCrystalline

end FontaineMazurTheory.Local.Parameters.AtEll

end

open Filter Topology Matrix MeasureTheory FontaineMazurTheory FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ r w : ℕ} [hℓ : Fact ℓ.Prime] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {σ : PadicAlgCl ℓ →+* ℂ}

local notation "𝕜" => PadicAlgCl ℓ

theorem IsBlock.exists_isCrystalline {E : Embedding ℓ 𝔓} {B : PeriodBasis (R.comp (Periods.restrict E.e))} {φ α d} {X : Matrix (Fin r) (Fin d) 𝕜} {Φ}
    (h : IsBlock (B.weilDeligne E) φ α X Φ) (deg : HasDegree 1 φ) :
    ∃ Z : Matrix (Fin r) (Fin d) (PeriodRing ℓ), IsCrystalline (R.comp (Periods.restrict E.e)) Z Φ := by
  obtain ⟨X', one⟩ := h.split
  exact exists_isCrystalline_of_matrix B E deg one h.flat h.inertia h.semi

theorem isStrict_above (h : IsSimple w R) (a : IsAdmissible R) (E : Embedding ℓ 𝔓) (B : PeriodBasis (R.comp (Periods.restrict E.e))) :
    IsStrict w R σ (B.weilDeligne E) := by
  intro K _ _ Λ G _ T M U windows conductor hU φ α ω d X Φ deg val one block
  obtain ⟨Z, crystal⟩ := block.exists_isCrystalline deg
  obtain ⟨bad, ar⟩ := h.arithmetic
  rw [E.eq] at val ⊢
  exact ae_lt_of_isCrystalline a h.span ar windows conductor hU val one.ge block.nil block.ne crystal

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
