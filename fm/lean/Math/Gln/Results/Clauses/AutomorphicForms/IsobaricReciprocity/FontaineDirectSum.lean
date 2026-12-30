import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Steps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.PeriodFrame
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedDescent
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.PeriodMatrixBasisChange
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Geometric

set_option autoImplicit false

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above
  FontaineMazurTheory.Automorphy.CMFields.Summand

namespace MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums

namespace SemiAbove

section Cut

variable {E : Type} [Field E] {r m : ℕ} {X : Matrix (Fin r) (Fin m) E} {Y : Matrix (Fin m) (Fin r) E} (one : Y * X = 1)
  {T : Matrix (Fin r) (Fin r) E} (comm : X * Y * T = T * (X * Y))
include one comm

theorem left : Y * T = Y * T * X * Y := by
  rw [Matrix.mul_assoc (Y * T), Matrix.mul_assoc Y, ← comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, one, Matrix.one_mul]

theorem right : T * X = X * (Y * T * X) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, comm, Matrix.mul_assoc, Matrix.mul_assoc, one, Matrix.mul_one]

theorem cut_mul (S : Matrix (Fin r) (Fin r) E) : Y * S * X * (Y * T * X) = Y * (S * T) * X := by
  rw [Matrix.mul_assoc (Y * S), ← right one comm]; simp only [Matrix.mul_assoc]

theorem cut_pow (j : ℕ) : (Y * T * X) ^ j = Y * T ^ j * X := by
  induction j with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, one]
  | succ j ih => rw [pow_succ, ih, cut_mul one comm, pow_succ]

omit comm in
def cut {x : WeilDeligneTheory.Pt} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E r) (hN : X * Y * V.N = V.N * (X * Y)) (hρ : ∀ w, X * Y * V.ρ w = V.ρ w * (X * Y)) :
    WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E m where
  ρ :=
    { toFun w := Y * V.ρ w * X
      map_one' := by rw [map_one, Matrix.mul_one, one]
      map_mul' a b := by rw [map_mul]; exact (cut_mul one (hρ b) _).symm }
  N := Y * V.N * X
  smooth := V.smooth.imp fun _ h => ⟨h.1, fun w a b => show Y * V.ρ w * X = 1 by rw [h.2 w a b, Matrix.mul_one, one]⟩
  nil := V.nil.imp fun j zero => by rw [cut_pow one hN, zero, Matrix.mul_zero, Matrix.zero_mul]
  rel w := by
    change Y * V.ρ w * X * (Y * V.N * X) = _ • (Y * V.N * X * (Y * V.ρ w * X))
    rw [cut_mul one hN, cut_mul one (hρ w), V.rel w, Matrix.mul_smul, Matrix.smul_mul]

end Cut

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

section Trace

variable {n : Type} [Fintype n] [DecidableEq n] {ρ : GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ)}

omit [Fintype n] [DecidableEq n] in
theorem map_conj {a b : Type} (Z : Matrix a b 𝔹) (c g : GalK ℚ_[ℓ]) :
    (Z.map (act c)).map (act g) = (Z.map (act (c⁻¹ * g * c))).map (act c) := Matrix.ext fun i j => by
  simp only [map_apply, act_act, mul_assoc, mul_inv_cancel_left]

omit [DecidableEq n] in
theorem fixes_conj {m : Type} {Z : Matrix n m 𝔹} (h : ∀ᶠ g in 𝓝 1, Fixes ρ g Z) (c : GalK ℚ_[ℓ]) :
    ∀ᶠ g in 𝓝 1, Fixes (fun g => ρ (c⁻¹ * g * c)) g (Z.map (act c)) := ((tendsto_conj c).eventually h).mono fun g k => by
  have := congrArg (·.map (act c)) k
  simp only [map_mul_alg, map_up] at this
  rw [Fixes, map_conj]
  exact this

def conj (F : Frame ρ) (c : GalK ℚ_[ℓ]) : Frame fun g => ρ (c⁻¹ * g * c) where
  ι := F.ι
  U := F.U.map (act c)
  V := F.V.map (act c)
  mul_eq := by rw [← map_mul_alg, F.mul_eq, Matrix.map_one _ (map_zero _) (map_one _)]
  left := fixes_conj F.left c
  right := ((tendsto_conj c).eventually F.right).mono fun g k => by
    have := congrArg (·.map (act c)) k
    simp only [map_mul_alg, map_up] at this
    rw [FixesRows, map_conj]
    exact this

theorem value_pow {ε : 𝔹} (mem : ε ∈ constants ℓ) (val : value ℓ ε = 1) (j : ℕ) : value ℓ (ε ^ j) = 1 := by
  induction j with
  | zero => rw [pow_zero, value_one]
  | succ j ih => rw [pow_succ, value_mul (pow_mem mem j) mem, ih, val, one_mul]

omit [DecidableEq n] in
theorem trace_up (S : Matrix n n 𝕜) : (up S).trace = algebraMap 𝕜 𝔹 S.trace := by
  simp only [trace, diag, up_apply, map_sum]

theorem trace_eq (F : Frame ρ) {H : OpenSubgroup (GalK ℚ_[ℓ])} {ι : 𝔹 → 𝕜} {b : (n → 𝕜) →ₗ[𝕜] n → 𝔹} (inj : Function.Injective b)
    (mem : ∀ y, b y ∈ weilDeligne ρ H.toSubgroup ι) {S T : Matrix n n 𝕜} (h : ∀ y, push S (b y) = b (T *ᵥ y)) : T.trace = S.trace := by
  obtain ⟨c, free⟩ := exists_free H ι ρ
  let A : Matrix n n 𝔹 := .of fun a j => b (Pi.single j 1) a
  have col {m : Type} (Z : Matrix n m 𝕜) (a j) : (A * up Z) a j = b (fun i => Z i j) a := by
    rw [pi_eq_sum_univ' fun i => Z i j, map_sum, Finset.sum_apply, mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Pi.smul_apply, Algebra.smul_def, mul_comm]; rfl
  have smooth : ∀ᶠ g in 𝓝 1, Fixes ρ g A := eventually_of_mem H.mem_nhds_one fun g m => Matrix.ext fun a j =>
    congrFun₂ (ReciprocityAllWeights.LocalGlobalCompatibility.fixes_iff.1 (weilAction_of_mem (mem (Pi.single j 1)) m)) a ()
  have comm : up S * A = A * up T := Matrix.ext fun a j => by
    rw [col]
    exact (congrFun (h (Pi.single j 1)) a).trans (by rw [mulVec_single_one]; rfl)
  obtain ⟨ε, const, val, B, inv⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.Descent.exists_right_inverse (conj F c) (fixes_conj smooth c) fun η const val y zero =>
    inj ((free _ (mem y) η const val fun a => by
      have := congrFun₂ zero a ()
      rw [← map_up _ (act c), ← map_mul_alg, Matrix.smul_apply, map_apply, col] at this
      exact this).trans b.map_zero.symm)
  have comm' := congrArg (·.map (act c)) comm
  simp only [map_mul_alg, map_up] at comm'
  generalize A.map (act c) = C at inv comm'
  have tr : (up S * C * C.adjugate).trace = (C * up T * C.adjugate).trace := by rw [comm']
  rw [Matrix.mul_assoc, mul_adjugate, trace_mul_cycle, adjugate_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    trace_smul, trace_smul, trace_up, trace_up] at tr
  have det := congrArg Matrix.det inv
  rw [det_mul, det_smul, det_one, mul_one] at det
  have key : S.trace • ε ^ Fintype.card n = T.trace • ε ^ Fintype.card n := by
    rw [← det, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← mul_assoc, mul_comm _ C.det, mul_comm _ C.det]
    exact congrArg (· * B.det) tr
  have := congrArg (value ℓ) key
  rw [map_smul, map_smul, value_pow const val, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at this
  exact this.symm

end Trace

theorem push_push {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (X : Matrix a b 𝕜) (Y : Matrix b c 𝕜) (d : c → 𝔹) : push X (push Y d) = push (X * Y) d := by
  simp only [push_apply, mulVec_mulVec, up_mul]

variable {r k : ℕ} {n : Fin k → ℕ} (D : Split (PadicAlgCl ℓ) r n)

theorem exists_split {x : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) 𝕜} {Ms : ∀ j, CharactersWithLocalConditions.G → Matrix (Fin (n j)) (Fin (n j)) 𝕜}
    (on : ∀ g, D.IsMatrixDirectSum (M g) fun j => Ms j g) {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P 𝕜 r} {e H ι b} (h : IsFontaineWith M V e H ι b)
    (F : Frame fun g => M (Periods.restrict e g)) :
    ∃ (D' : Split 𝕜 r n) (Vs : _), D'.WD V Vs ∧ ∀ j, IsFontaine x (Ms j) (Vs j) := by
  have mem (y) : b y ∈ weilDeligne (fun g => M (Periods.restrict e g)) H.toSubgroup ι := h.range_eq ▸ LinearMap.mem_range_self b y
  have comm (j g) : D.s j * D.p j * M g = M g * (D.s j * D.p j) := by
    rw [Matrix.mul_assoc, (on g j).1, ← Matrix.mul_assoc, ← (on g j).2, Matrix.mul_assoc]
  have ext {S T : Matrix (Fin r) (Fin r) 𝕜} (eq : ∀ y, b (S *ᵥ y) = b (T *ᵥ y)) : S = T :=
    Matrix.ext_iff_mulVec.2 fun y => h.injective (eq y)
  have proj (j) : ∃ T : Matrix (Fin r) (Fin r) 𝕜, ∀ y, push (D.s j * D.p j) (b y) = b (T *ᵥ y) := by
    have keeps (y) : (push (D.s j * D.p j) ∘ₗ b) y ∈ LinearMap.range b := by
      rw [h.range_eq]
      exact push_mem (fun g _ => comm j _) ι (mem y)
    refine ⟨LinearMap.toMatrix' ((LinearEquiv.ofInjective b h.injective).symm.toLinearMap ∘ₗ LinearMap.codRestrict _ _ keeps), fun y => ?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    exact (LinearEquiv.ofInjective_symm_apply b (h := h.injective) ⟨_, keeps y⟩).symm
  choose T hT using proj
  have mul (i j y) : b ((T i * T j) *ᵥ y) = push (D.s i * (D.p i * D.s j) * D.p j) (b y) := by
    rw [← mulVec_mulVec, ← hT, ← hT, push_push]; simp only [Matrix.mul_assoc]
  have idem (j) : T j * T j = T j := ext fun y => by rw [mul, D.one, Matrix.mul_one, hT]
  have orth (i j) (ne : i ≠ j) : T i * T j = 0 := ext fun y => by
    rw [mul, D.zero i j ne, Matrix.mul_zero, Matrix.zero_mul, zero_mulVec, map_zero, push_apply, map_zero, zero_mulVec]
  have sum : ∑ j, T j = 1 := ext fun y => by
    rw [sum_mulVec, map_sum, one_mulVec]
    simp only [← hT, push_apply]
    rw [← sum_mulVec, ← map_sum, D.sum, up_one, one_mulVec]
  have tr (j) : (T j).trace = Fintype.card (Fin (n j)) := by
    rw [trace_eq F h.injective mem (hT j), trace_mul_comm, D.one, trace_one]
  have hN (j) : T j * V.N = V.N * T j := ext fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hT, ← h.monodromy_eq, ← h.monodromy_eq, ← hT, monodromy_push]
  have hρ (j φ) : T j * V.ρ φ = V.ρ φ * T j := by
    obtain ⟨ψ, g, a, or, lifts, degree⟩ := ReciprocityAllWeights.EtaleCohomologyOfVarieties.exists_lift_or h.mem_iff φ
    have : T j * V.ρ ψ = V.ρ ψ * T j := ext fun y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← hT, ← h.action_eq ψ g a lifts degree, ← h.action_eq ψ g a lifts degree, ← hT]
      exact (weilAction_push (comm j _) a _).symm
    rcases or with rfl | rfl
    · exact this
    · exact (Commute.units_inv_right_iff (u := V.ρ.toHomUnits φ)).1 this
  choose X Y XY YX using fun j => exists_factor (idem j) (tr j)
  have TX (j) : T j * X j = X j := by rw [← XY, Matrix.mul_assoc, YX, Matrix.mul_one]
  have YT (j) : Y j * T j = Y j := by rw [← XY, ← Matrix.mul_assoc, YX, Matrix.one_mul]
  have hN' (j) : X j * Y j * V.N = V.N * (X j * Y j) := by rw [XY, hN]
  have hρ' (j φ) : X j * Y j * V.ρ φ = V.ρ φ * (X j * Y j) := by rw [XY, hρ]
  refine ⟨⟨Y, X, YX, fun i j ne => ?_, by simp only [XY, sum]⟩, fun j => cut (YX j) V (hN' j) (hρ' j),
    ⟨fun j => ⟨left (YX j) (hN' j), right (YX j) (hN' j)⟩, fun φ j => ⟨left (YX j) (hρ' j φ), right (YX j) (hρ' j φ)⟩⟩,
    fun j => ⟨e, H, ι, push (D.p j) ∘ₗ b ∘ₗ (X j).mulVecLin, h.mem_iff, h.le, fun y z eq => ?_, le_antisymm ?_ fun d m => ?_, fun y => ?_,
      fun φ g a lifts degree y => ?_⟩⟩
  · rw [← YT i, ← TX j, Matrix.mul_assoc, ← Matrix.mul_assoc (T i), orth i j ne, Matrix.zero_mul, Matrix.mul_zero]
  · have : push (D.s j) (push (D.p j) (b (X j *ᵥ y))) = push (D.s j) (push (D.p j) (b (X j *ᵥ z))) := congrArg _ eq
    rw [push_push, push_push, hT, hT] at this
    have := congrArg (Y j *ᵥ ·) (h.injective this)
    simpa only [mulVec_mulVec, TX, YX, one_mulVec] using this
  · rintro _ ⟨y, rfl⟩
    exact push_mem (fun g _ => (on _ j).1) ι (mem _)
  · obtain ⟨z, eq⟩ : push (D.s j) d ∈ LinearMap.range b := by
      rw [h.range_eq]
      exact push_mem (fun g _ => (on _ j).2.symm) ι m
    refine ⟨Y j *ᵥ z, ?_⟩
    change push (D.p j) (b (X j *ᵥ Y j *ᵥ z)) = d
    rw [mulVec_mulVec, XY, ← hT, eq, push_push, push_push, ← Matrix.mul_assoc, D.one, Matrix.one_mul, D.one, push_apply, up_one, one_mulVec]
  · change monodromy ℓ _ (push (D.p j) (b (X j *ᵥ y))) = push (D.p j) (b (X j *ᵥ (Y j * V.N * X j) *ᵥ y))
    rw [monodromy_push, h.monodromy_eq, mulVec_mulVec, mulVec_mulVec, right (YX j) (hN' j)]
  · change weilAction _ a g (push (D.p j) (b (X j *ᵥ y))) = push (D.p j) (b (X j *ᵥ (Y j * V.ρ φ * X j) *ᵥ y))
    rw [weilAction_push (ρ := fun g => M (Periods.restrict e g)) (on _ j).1, h.action_eq φ g a lifts degree, mulVec_mulVec, mulVec_mulVec,
      right (YX j) (hρ' j φ)]

theorem on_matrixOf {F : CharactersWithLocalConditions.Fld} [NumberField F] {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) 𝕜} {Rs : ∀ j, Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin (n j)) 𝕜}
    (rep : D.Rep R Rs) (g : CharactersWithLocalConditions.G) : D.IsMatrixDirectSum (matrixOf R g) fun j => matrixOf (Rs j) g := by
  by_cases m : g ∈ CharactersWithLocalConditions.Gal F
  · rw [← ReciprocityAllWeights.LocalGlobalCompatibility.range_inclusion] at m
    obtain ⟨a, rfl⟩ := m
    simp only [ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_apply]
    exact rep a
  · intro j
    simp only [(ReciprocityAllWeights.LocalGlobalCompatibility.isExtended_matrixOf _).zero g m, Matrix.mul_zero, Matrix.zero_mul, and_self]

end SemiAbove

theorem st_above : St_above := by
  rintro F _ ℓ _ r k n D i ρ ρs rep g - - v V ⟨e, H, ι, b, h⟩
  have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  have cont : Continuous (ρ.comp i.autCongr.toMonoidHom) := g.continuous.comp (Character.Euler.continuous_autCongr i)
  have dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ (ρ.comp i.autCongr.toMonoidHom) := fun e φ v => by
    obtain ⟨f, mem, eq⟩ := g.deRham.coefficientsIn (e.comp i.symm.toRingEquiv.toRingHom) φ v
    exact ⟨f, mem, fun g s k => eq g _ fun x => by simpa using k (i.symm x)⟩
  obtain ⟨A⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.nonempty_frame cont dR e
  exact SemiAbove.exists_split D (SemiAbove.on_matrixOf D fun g => rep _) h A

end MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums
