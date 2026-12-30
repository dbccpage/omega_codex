import Gln.Reciprocity.FontaineMazur.Local.Periods.RegisterElementCoordinates
import Gln.Reciprocity.FontaineMazur.WittVectors.CrystallinePeriods

noncomputable section

open PeriodRingTheory Module Finset FontaineMazurTheory.Character FontaineMazurTheory.Fine FontaineMazurTheory.Local.Transport

namespace FontaineMazurTheory.Local.Periods

variable {K Ω : Type} [Group K] [TowerGroup K] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] (T : Tower K Ω G) {ℓ : ℕ} [Fact ℓ.Prime] {B : AdicBase ℓ} {bad : Finset ℕ} {m r w : ℕ}
  {κ n : Type} [Fintype κ] [Fintype n] [DecidableEq n] (step : HasStep B m) (R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic)
  (b : Basis n ℤ_[ℓ] (Matrix (Fin r) (Fin r) B.Adic))

instance {q : ℕ} {T : Sites K Λ} (s : Situation T q) : s.scale.Moderate fun k => ZMod (ℓ ^ (m * k)) :=
  s.moderate (m * Real.log ℓ) fun k => by
    rw [Nat.card_zmod, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
    have : 0 ≤ m * Real.log ℓ := by positivity
    linarith

section

variable {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)] (eC : ∀ k, C k ≃+ (κ → ZMod (ℓ ^ (m * k))))

structure Solves {s : Situation T.toSites ℓ} {E : s.Model G} (O : Operators ℓ E fun k => m * k) (γ : ℕ → Gal(Ω/ℚ)) (N : ℕ)
    (Ψ : ℕ → κ → n → Bmax ℓ) (y : ∀ k, Pt K → G.points.Point (C k × AdicReg B.toBase r k)) : Prop where
  mem : ∀ k i a, Ψ k i a ∈ O.ring k
  isCrudePointMul : ∀ {j : ℕ → ℕ} {φ : ℕ → Pt K}, (∀ k, (φ k).u = j k * Real.log ℓ) → s.scale.IsCrudeSubgroup₂ fun k => y k (s.point k * φ k)
  dim_eq : ∀ {j : ℕ → ℕ} {φ : ℕ → Pt K}, (∀ k, (φ k).u = j k * Real.log ℓ) →
    E.dim (E.group fun k => y k (s.point k * φ k)) = E.entropy C
  obeys : ∀ {j : ℕ → ℕ} {φ : ℕ → Pt K}, (∀ k, (φ k).u = j k * Real.log ℓ) → ∀ {c x},
    (E.pair c x ∈ E.group fun k => y k (s.point k * φ k)) → O.Obeys N Ψ j (coord E eC · c)
      (coord E (step.regCoords b) · (move E R γ (move E R (fun k => T.gal (φ k).sheet) x)))

variable {R} in
theorem exists_solves {M : Window.Models} (windows : Window.HasWindows G T.places M) (form : IsIntegralForm B bad w R)
    (e : Ω →+* PadicAlgCl ℓ) (N : ℕ) {ι : Type} [Finite ι] (Ψ : ι → ℕ → κ → n → Bmax ℓ)
    (period : ∀ i k c, IsPeriod (leftRep R b ∘ restrict e) N (Ψ i k c)) (small : ∀ i k c a, IsSmall (Ψ i k c a))
    (S : ℕ → Set (Bmax ℓ)) (finite : ∀ k, (S k).Finite) (hS : ∀ k, ∀ x ∈ S k, IsSmall x) :
    ∃ (L : ℕ → Level Ω) (y : ι → ∀ k, Pt K → G.points.Point (C k × AdicReg B.toBase r k)), T.IsMild ℓ L ∧
      (∀ i, T.IsRegularFamily L 1 (y i)) ∧ ∀ᶠ s in T.generic ℓ, (∀ i 𝔔, T.IsPeriod s (fun k => acts k R) 𝔔 (y i)) ∧
        ∀ E : s.Model G, ∃ (O : Operators ℓ E fun k => m * k) (γ : ℕ → Gal(Ω/ℚ)), (∀ k, S k ⊆ O.ring k) ∧
          ∀ i, Solves T step R b eC O γ N (Ψ i) (y i) := by
  obtain ⟨L, y, mild, regular, generic⟩ := Witt.exists_periods T windows e (continuous_leftRep step R b form) N period small
    finite hS step.pos eC (step.regCoords b) fun k => step.regCoords_acts b k R
  refine ⟨L, y, mild, regular, generic.mono fun s ⟨period, γ, models⟩ => ⟨period, fun E => ?_⟩⟩
  obtain ⟨O, sub, mem, h⟩ := models E
  refine ⟨O, γ, sub, fun i => ⟨mem i, fun deg => (period i ⊤).isCrudePeriod _ fun k => le_add_of_nonneg_right ?_,
    fun deg => (h i _ _ deg).1, fun deg c x hx => ?_⟩⟩
  · rw [deg]; positivity
  · rw [move_move]; exact (h i _ _ deg).2 c x hx

end

variable {C : Type} [AddCommGroup C] [Module B.Adic C] [Module ℤ_[ℓ] C] [IsScalarTower ℤ_[ℓ] B.Adic C] [DecidableEq κ]
  (c : Basis κ ℤ_[ℓ] C)

structure IsCrystal (e : Ω →+* PadicAlgCl ℓ) (Φ : End B.Adic C) (Ψ : C →ₗ[ℤ_[ℓ]] n → Bmax ℓ) : Prop where
  period : ∀ x, IsPeriod (leftRep R b ∘ restrict e) 0 (Ψ x)
  small : ∀ i a, IsSmall (Ψ (c i) a)
  frobenius : ∀ x a, Ψ (Φ x) a = fr (Ψ x a)
  linear : ∀ (α : B.Adic) x a, Ψ (α • x) a = ∑ a', b.repr (α • b a') a • Ψ x a'
  inverse : ∃ (N : ℕ) (Ψ' : κ → n → Bmax ℓ), ∀ i i', ∑ a, Ψ' i a * Ψ (c i') a = if i = i' then twoPiI ℓ ^ N else 0

variable {R b c} {e : Ω →+* PadicAlgCl ℓ} {Φ : End B.Adic C} {Ψ : C →ₗ[ℤ_[ℓ]] n → Bmax ℓ}

theorem IsCrystal.exists_small_inverse (h : IsCrystal R b c e Φ Ψ) : ∃ (N : ℕ) (Ψ' : κ → n → Bmax ℓ), (∀ i a, IsSmall (Ψ' i a)) ∧
    ∀ i i', ∑ a, Ψ' i a * Ψ (c i') a = if i = i' then twoPiI ℓ ^ N else 0 := by
  obtain ⟨N, Ψ', inv⟩ := h.inverse
  have each (i a) : ∀ᶠ d : ℕ in .atTop, ‖twoPiI ℓ ^ d * Ψ' i a‖ ≤ 1 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      ((norm_twoPiI_le (ℓ := ℓ)).trans_lt (norm_ell_lt (ℓ := ℓ)))).mul_const ‖Ψ' i a‖
    simpa only [norm_mul, norm_pow] using this.eventually_le_const (u := 1) (by simp)
  obtain ⟨d, hd⟩ := (Filter.eventually_all.2 fun i => Filter.eventually_all.2 (each i)).exists
  refine ⟨1 + d + N, _, fun i a => isSmall_twoPiI_mul (hd i a), fun i i' => ?_⟩
  simp only [mul_assoc, ← mul_sum, inv, pow_add, pow_one, mul_ite, mul_zero]

theorem Operators.op_sum {S : Scale ℕ} {P : ℕ → Traces.Points} {β : ∀ k, (P k).Pairing} {E : Elements S β} {L : ℕ → ℕ}
    (O : Operators ℓ E L) (f : κ → ∀ k, O.ring k) (x) : ∑ i, O.op (f i) x = O.op (∑ i, f i) x := by
  rw [map_sum]; exact (AddMonoidHom.finsetSum_apply ..).symm

theorem Operators.sum_op_sum {S : Scale ℕ} {P : ℕ → Traces.Points} {β : ∀ k, (P k).Pairing} {E : Elements S β} {L : ℕ → ℕ}
    (O : Operators ℓ E L) {f : n → ∀ k, O.ring k} {g : n → κ → ∀ k, O.ring k} (u : κ → ∀ k, O.ring k)
    (h : ∀ i k, ∑ a, (f a k : Bmax ℓ) * g a i k = u i k) (x : κ → _) :
    ∑ a, O.op (f a) (∑ i, O.op (g a i) (x i)) = ∑ i, O.op (u i) (x i) := by
  simp only [map_sum, ← O.op_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (O.op_sum ..).trans (O.op_congr (by simp [h]) _)

variable [Module.Finite B.Adic C]

include step in
theorem IsCrystal.exists_isFrobeniusPeriod (h : IsCrystal R b c e Φ Ψ) {M : Window.Models}
    (windows : Window.HasWindows G T.places M) (form : IsIntegralForm B bad w R) :
    ∃ (L : ℕ → Level Ω) (y : ∀ k, Pt K → G.points.Point (B.Level C k × AdicReg B.toBase r k)), T.IsMild ℓ L ∧
      T.IsRegularFamily L 1 y ∧ ∀ᶠ s in T.generic ℓ, ∀ 𝔔,
        T.IsFrobeniusPeriod s (fun k => acts k R) 𝔔 (fun k => QuotSMulTop.map (B.gen ^ k) Φ) y := by
  obtain ⟨N, Ψ', small, inv⟩ := h.exists_small_inverse
  obtain ⟨L, y, mild, regular, generic⟩ := exists_solves T step b (step.coords c) windows form e 0
    (fun (_ : Unit) _ i => Ψ (c i)) (fun _ _ _ => h.period _) (fun _ _ => h.small)
    (fun _ => .range fun p : κ × n => Ψ' p.1 p.2) (fun _ => Set.finite_range _) (by rintro _ _ ⟨p, rfl⟩; exact small ..)
  refine ⟨L, y (), mild, regular _, generic.mono fun s ⟨period, models⟩ 𝔔 => ⟨period _ _, fun E => ?_⟩⟩
  obtain ⟨O, γ, sub, sol⟩ := models E
  specialize sol ()
  have : s.scale.Moderate (B.Level C) := ⟨inferInstance, by
    simpa only [Nat.card_congr (step.coords c _).toEquiv] using
      (inferInstance : s.scale.Moderate fun k => κ → ZMod (ℓ ^ (m * k))).bounded⟩
  have expand (x a) : Ψ x a = ∑ i, c.repr x i • Ψ (c i) a := by
    conv_lhs => rw [← c.sum_repr x]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (ℕ → C) → n → ∀ k, O.ring k, ∀ x a k, ψ x a k = Ψ (x k) a :=
    ⟨fun x a k => ⟨_, by rw [expand (x k) a]; exact sum_mem fun i _ => Subalgebra.smul_mem _ (sol.mem k i a) _⟩, fun _ _ _ => rfl⟩
  have iter (j x a) : Ψ ((Φ ^ j) x) a = fr^[j] (Ψ x a) := by
    rw [End.pow_apply]; exact Function.Semiconj.iterate_right (f := (Ψ · a)) (h.frobenius · a) j x
  have ext {x x'} (h : ∀ a, coord E (step.regCoords b) a (move E R γ x) = coord E (step.regCoords b) a (move E R γ x')) : x = x' :=
    move_injective E R γ (coord_ext E _ h)
  have graph {j : ℕ → ℕ} {φ : ℕ → Pt K} (deg : ∀ k, (φ k).u = j k * Real.log ℓ) : ∃ ω, E.IsDefHom ω ∧
      (E.group fun k => y () k (s.point k * φ k)) = E.graph ω ∧ ∀ z a,
      coord E (step.regCoords b) a (move E R γ (move E R (fun k => T.gal (φ k).sheet) (ω z))) =
        ∑ i, O.op (ψ (fun k => (Φ ^ j k) (c i)) a) (coord E (step.coords c) i z) := by
    have eq {z x} (mem) (a) := (sol.obeys deg (c := z) (x := x) mem).eq a (fun i => ψ (fun _ => c i) a) fun _ _ => hψ ..
    simp only [zero_mul, O.op_pow_zero, pow_zero, map_one, AddMonoid.End.one_apply] at eq
    have := sol.isCrudePointMul deg
    obtain ⟨ω, isDef, on⟩ := E.exists_eq_graph _ (sol.dim_eq deg).ge <| (E.dim_nonpos_iff _).2 <|
      (AddSubgroup.eq_bot_iff_forall _).2 <| E.forall_pair.2 fun z x ⟨mem, zero⟩ => by
        obtain rfl : z = 0 := by simpa using zero
        exact E.pair_eq_zero.2 ⟨rfl, move_injective E R (fun k => T.gal (φ k).sheet) <| ext fun a => by
          simp only [eq mem, map_zero, sum_const_zero]⟩
    refine ⟨ω, isDef, on, fun z a => (eq (z := z) (by simp [on]) a).trans ?_⟩
    exact sum_congr rfl fun i _ => O.op_congr (by simp [hψ, iter]) _
  obtain ⟨ω, isDef, -, eq⟩ := graph (j := 0) (φ := 1) (by simp)
  have one : (fun k : ℕ => T.gal ((1 : ℕ → Pt K) k).sheet) = 1 := funext fun _ => T.gal.map_one
  simp only [one, move_one, Pi.zero_apply, pow_zero, End.one_apply] at eq
  have comp (f : ℕ → End B.Adic C) (F : ∀ k, B.Level C k →+ B.Level C k)
      (hF : ∀ k x, F k (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f k x)) (z a) :
      coord E (step.regCoords b) a (move E R γ (ω (E.map F z))) =
        ∑ i, O.op (ψ (fun k => f k (c i)) a) (coord E (step.coords c) i z) := by
    have := coord_map (step.coords c) O F (fun k => LinearMap.toMatrix c c ((f k).restrictScalars ℤ_[ℓ])) fun k x a => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← step.coords_map, hF]; rfl
    simp only [eq, this]
    refine O.sum_op_sum _ (fun i k => ?_) _
    rw [hψ, expand]
    exact sum_congr rfl fun _ _ => by rw [hψ, LinearMap.toMatrix_apply, mul_comm]; rfl
  refine ⟨ω, isDef, fun z z' same => coord_ext E (step.coords c) fun i => O.injective_t_pow N ?_, fun α z => ext fun a => ?_,
    fun j φ _ deg _ z x => ?_⟩
  · have back (z) : ∑ a, O.op (fun k => ⟨Ψ' i a, sub k ⟨(i, a), rfl⟩⟩) (coord E (step.regCoords b) a (move E R γ (ω z))) =
        O.op (O.t ^ N) (coord E (step.coords c) i z) := by
      simp only [eq]
      rw [O.sum_op_sum (fun i' => if i = i' then O.t ^ N else 0) fun i' k => by simp only [hψ, inv]; split_ifs <;> rfl,
        Fintype.sum_eq_single i fun i' ne => O.op_deep (by simp [ne.symm]) _, if_pos rfl]
    rw [← back, ← back, same]
  · rw [comp (fun k => α k • 1) _ fun _ _ => rfl]
    change _ = coord E _ a (move E R γ (α • ω z))
    rw [move_smul, ← times_apply, times, coord_map (step.regCoords b) O _
      (fun k => LinearMap.toMatrix b b ((α k • 1 : End B.Adic _).restrictScalars ℤ_[ℓ])) fun k x a => by
        simp only [step.regCoords_apply, ← step.coords_map]; simp [End.one_eq_id]]
    simp only [eq]
    refine (O.sum_op_sum _ (fun i k => ?_) _).symm
    simp only [hψ, LinearMap.toMatrix_apply]
    exact (h.linear ..).symm
  · obtain ⟨ω', -, on, eq'⟩ := graph deg
    have := ext fun a => (comp (fun k => Φ ^ j k) (fun k => (QuotSMulTop.map (B.gen ^ k) Φ ^ j k).toAddMonoidHom) (fun k x => by
      simp only [LinearMap.toAddMonoidHom_coe, End.pow_apply]
      exact (Function.Semiconj.iterate_right (f := Submodule.Quotient.mk) (fun _ => rfl) _ x).symm) z a).trans (eq' z a).symm
    rw [this, on]
    exact Iff.trans (by simp [eq_comm]) (move_injective E R _).eq_iff.symm

end FontaineMazurTheory.Local.Periods
