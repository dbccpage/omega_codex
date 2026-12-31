import Gln.Reciprocity.FontaineMazur.WittVectors.WindowsAtOneFrequency
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.WittVectors.Teichmuller
import Gln.Reciprocity.FontaineMazur.Windows.DigitProfiles
import Gln.ForMathlib.Probability.SmallCarry

noncomputable section

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile Filter Topology
  Module LatticeBox FiltrationCone LocalFrame ResiduePoint
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Witt

open FontaineMazurTheory.Window
open scoped Matrix

variable {F O : Type} [Field F] [NumberField F] [CommRing O] {X : FiltrationCone F} {σ : O →+* 𝓞 F} {p k N : ℕ} {u : ℝ}
  {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] {M : Matrix m n (Fin k → O)}

def expFrequency (u : ℝ) : ℝ≥0 := (Real.exp u).toNNReal

@[simp] theorem coe_freq_eq_exp (u : ℝ) : (expFrequency u : ℝ) = Real.exp u := Real.coe_toNNReal _ (Real.exp_pos u).le

theorem expFrequency_pos (u : ℝ) : 0 < expFrequency u := Real.toNNReal_pos.2 (Real.exp_pos u)

variable (p k m) in
def periods (u : ℝ) (q : m × Fin k) : DigitProfile := win p (expFrequency u) q.2

omit [Fintype m] in
theorem dilate_periods (u v : ℝ) : (fun q => dilate v (periods p k m u q)) = periods p k m (u + v) := by
  funext q
  simp [periods, win, dilate_window, Real.exp_add, mul_assoc]

omit [Fintype m] in
theorem periods_le_one : periods p k m u ≤ (1 : ℝ≥0) • 1 := by
  rw [one_smul]
  exact fun _ => window_le_one _ _ _

variable (σ M) in
@[simps!] def values : (n → ℤ) →+ m × Fin k → 𝓞 F :=
  .mk' (fun z q => ∑ a, σ (M q.1 a q.2) * z a) fun _ _ => by ext1; simp [mul_add, Finset.sum_add_distrib]

variable (σ M) in
def forms (v : n → ZMod N) : m × Fin k → 𝓞 F := values σ M fun a => (v a).val

theorem FreeRows.exists_square [IsDomain O] [DecidableEq n] (h : FreeRows M) (j : Fin k) :
    ∃ (T : Matrix n n O) (e : m → n), Injective e ∧ T.det ≠ 0 ∧ ∀ i a, T (e i) a = M i a j := by
  have free : LinearIndependent O fun i a => M i a j := Fintype.linearIndependent_iff.2 fun c zero i => by
    simpa using congrFun₂ (h (fun i => Pi.single j (c i)) (by
      ext a j'
      obtain rfl | ne := eq_or_ne j' j
      · simpa [Matrix.vecMul, dotProduct] using congrFun zero a
      · simp [Matrix.vecMul, dotProduct, ne])) i j
  obtain ⟨t, sub, card, basis⟩ := exists_linearIndepOn_of_lt_rank free.linearIndepOn_id
  obtain ⟨e⟩ : Nonempty (t ≃ n) := Cardinal.eq.1 (by simpa using card)
  refine ⟨.of fun a => e.symm a, fun i => e ⟨_, sub ⟨i, rfl⟩⟩, fun _ _ eq => free.injective (by simpa using eq), fun zero => ?_, by simp⟩
  obtain ⟨c, ne, eq⟩ := Matrix.exists_vecMul_eq_zero_iff.2 zero
  exact ne (funext (Fintype.linearIndependent_iff.1 (LinearIndependent.comp basis _ e.symm.injective) c
    ((Matrix.vecMul_eq_sum ..).symm.trans eq)))

variable [hp : Fact p.Prime]

theorem profileMass_periods : profileMass (periods p k m u) = Fintype.card m * Real.log (p ^ k : ℕ) := by
  obtain ⟨P, rfl⟩ := ResiduePoint.exists_p_eq (F := ℚ) hp.out
  simp [profileMass, periods, logMass_win P (expFrequency_pos u), mul_assoc]

theorem profileInner_periods : profileInner (periods p k m u) (periods p k m u) = Fintype.card m * Real.log (p ^ k : ℕ) :=
  (Finset.sum_congr rfl fun _ _ => logInner_win_self ..).trans (profileMass_periods (u := u))

omit [Fintype m] in
theorem oneDigit_periods (q) : OneDigit (periods p k m u q) :=
  oneDigit_window (mul_pos (pow_pos (Nat.cast_pos.2 hp.out.pos) _) (expFrequency_pos u)) _

variable (X) in
theorem FreeRows.hasFullNorm (h : FreeRows M) (inj : Injective σ) {E : SampleSpace → n → ZMod (p ^ k)} (hE : Uniform E) :
    X.HasFullNorm (periods p k m u) (forms σ M ∘ E) := by
  classical
  have : IsDomain O := inj.isDomain σ
  choose T e he det rows using h.exists_square
  let U (o) (q : n × Fin k) := ((T q.2).map σ).toLin' (fun a => (E o a).val) q.1
  have hU : IsLocal U := hE.isLocal.of_factorsThrough fun _ _ eq => by simp only [U, eq]
  suffices full : X.HasFullNorm (periods p k n u) U by
    convert full.comp_of_injective (e := fun q : m × Fin k => (e q.2 q.1, q.2)) (by grind [Function.Injective]) using 1
    · rfl
    funext o q
    simp [U, forms, Matrix.mulVec, dotProduct, rows]
  have compact (q) := (oneDigit_periods (p := p) (k := k) (m := n) (u := u) q).isCompactlySupported
  obtain ⟨P, rfl⟩ := ResiduePoint.exists_p_eq (F := F) hp.out
  have sum := isWindowSum P k (expFrequency_pos u)
  have full : X.HasFullNorm (fun _ : n => wins P.p (expFrequency u) k) fun o a => (E o a).val := by
    simpa [HeightUpperBound.leastResidue] using sum.hasWindowModulus.hasFullNorm_intCast (X := X)
      (HeightUpperBound.uniformMod_leastResidue dvd_rfl hE)
  have norm : ‖X.digitPoint (fun _ : n => wins P.p (expFrequency u) k) fun o a => (E o a).val‖ ^ 2 =
      profileInner (periods P.p k n u) (periods P.p k n u) := by
    rw [full.norm_sq_eq, sum.isIndicator.profileInner_self, profileInner_periods]
    simp [profileMass, sum.logMass_eq]
  have le : profileInner (periods P.p k n u) (periods P.p k n u) ≤
      ⟪X.digitPoint (periods P.p k n u) U, X.digitPoint (fun _ : n => wins P.p (expFrequency u) k) fun o a => (E o a).val⟫ := by
    have eq : (fun _ : n => wins P.p (expFrequency u) k) = ∑ j : Fin k, fun _ => win P.p (expFrequency u) j := by ext1; simp [wins]
    have full' := full
    rw [eq] at full' ⊢
    rw [full'.digitPoint_sum, profileInner, Fintype.sum_prod_type_right]
    refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_inner_le_inner_coneSum ..)
    have ne : ((T j).map σ).toLin'.det ≠ 0 := by
      rw [LinearMap.det_toLin', ← RingHom.mapMatrix_apply, ← σ.map_det]
      exact (map_ne_zero_iff σ inj).2 (det j)
    rw [← X.digitPoint_linearMap full.isLocal ne fun _ _ _ => le_rfl]
    exact profileInner_le_inner_digitPoint compact hU (·, j) rfl rfl
      ((full.of_le fun _ => win_le_wins P.p j).linearMap ne).norm_sq_eq.ge
  refine (hasFullNorm_and_reduce_eq compact hU ?_).1
  linarith [(sq_nonneg _).trans_eq (dist_sq_eq (X.digitPoint (periods P.p k n u) U)
    (X.digitPoint (fun _ : n => wins P.p (expFrequency u) k) fun o a => (E o a).val))]

variable (X u) in
theorem FreeRows.alwaysFull (h : FreeRows M) (inj : Injective σ) {E : SampleSpace → n → ZMod (p ^ k)} (hE : Uniform E) :
    AlwaysFull X (periods p k m u) (forms σ M ∘ E) :=
  ⟨oneDigit_periods, fun v => dilate_periods u v ▸ h.hasFullNorm X inj hE⟩

theorem entropy_carry_le [NeZero N] {α : Type} (T : Matrix n' n ℤ) (f : (n' → ℤ) → α) {E E'} (hE : Uniform (pair E E')) :
    entropy (fun o => f ((fun i => (((E' o - onResidues N T (E o)) i).val : ℤ)) - ((fun i => ((E' o i).val : ℤ)) -
      T *ᵥ fun j => (E o j).val))) ≤ ∑ i, (2 * ∑ j, |(T i j : ℝ)| + 4) := by
  classical
  let g (v : (n → ZMod N) × (n' → ZMod N)) : n' → ℤ :=
    (fun i => (((v.2 - onResidues N T v.1) i).val : ℤ)) - ((fun i => ((v.2 i).val : ℤ)) - T *ᵥ fun j => (v.1 j).val)
  let s := Fintype.piFinset fun i => Finset.Icc (-(∑ j, |T i j| + 1)) (∑ j, |T i j| + 1)
  have mem (v) : f (g v) ∈ s.image fun c => f fun i => N * c i := by
    choose c hc using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (g v i) N).1 (by simp [g, Matrix.mulVec, dotProduct])
    refine Finset.mem_image.2 ⟨c, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_), congrArg f (funext hc).symm⟩
    have bound : |∑ j, T i j * (v.1 j).val| ≤ (∑ j, |T i j|) * N := by
      grw [Finset.abs_sum_le_sum_abs, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => by grw [abs_mul, Nat.abs_cast, ZMod.val_le]
    have : |g v i| ≤ |∑ j, T i j * (v.1 j).val| + N := by
      have := ((v.2 - onResidues N T v.1) i).val_lt
      have := (v.2 i).val_lt
      show |(((v.2 - onResidues N T v.1) i).val - ((v.2 i).val - ∑ j, T i j * (v.1 j).val) : ℤ)| ≤ _
      grind
    rw [hc, abs_mul, Nat.abs_cast] at this
    exact le_of_mul_le_mul_left (a := (N : ℤ)) (by linarith) (Nat.cast_pos.2 (NeZero.pos N))
  refine (hE.entropy_comp (f ∘ g)).trans_le ((Finset.entropy_le_log_card Finset.univ_nonempty fun v _ => mem v).trans ?_)
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, mem 0⟩)), Real.exp_sum]
  grw [Finset.card_image_le, Fintype.card_piFinset, Nat.cast_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => le_trans ?_ (Real.add_one_le_exp _)
  have : 0 ≤ ∑ j, |T i j| := by positivity
  have : ((Finset.Icc (-(∑ j, |T i j| + 1)) (∑ j, |T i j| + 1)).card : ℤ) ≤ 2 * ∑ j, |T i j| + 4 + 1 := by
    rw [Int.card_Icc]; omega
  exact_mod_cast this

theorem dist_shear_le {M' : Matrix m' n' (Fin k → O)} {T : Matrix n' n ℤ} {C : Matrix m' m (Fin k → O)} (h : FreeRows M)
    (h' : FreeRows M') (inj : Injective σ) (eq : M' * T.map (Int.cast : ℤ → Fin k → O) = C * M) {E E'} (hE : Uniform (pair E E')) :
    dist (X.digitPoint (periods p k m u) (forms σ M ∘ E) ∔
        X.digitPoint (periods p k m' u) (forms σ M' ∘ fun o => E' o - onResidues (p ^ k) T (E o)))
      (X.digitPoint (periods p k m u) (forms σ M ∘ E) ∔ X.digitPoint (periods p k m' u) (forms σ M' ∘ E')) ≤
      4 * √(∑ i, (2 * ∑ j, |(T i j : ℝ)| + 4)) := by
  classical
  have full := h.hasFullNorm (u := u) X inj hE.fst
  have full' := h'.hasFullNorm (u := u) X inj hE.snd
  let H (v : n → ZMod (p ^ k)) := -values σ M' (T *ᵥ fun j => (v j).val)
  have absorbs := (full.absorbsTranslation.comp (d := periods p k m' u)
    (Matrix.toLin' (.of fun q' q => if q'.2 = q.2 then -σ (C q'.1 q.1 q.2) else 0))
    (by simp +contextual [periods])).congr (V' := H ∘ E) fun q _ o => by
      have := congrArg (fun A : Matrix m' n (Fin k → O) => σ ((A *ᵥ fun j => (E o j).val) q.1 q.2)) eq
      simp only [← Matrix.mulVec_mulVec] at this
      simpa [H, forms, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, -ZMod.natCast_val] using this
  simp only [coneAdd_comm (X.digitPoint (periods p k m u) _)]
  rw [← full'.digitPoint_add_coneAdd_of_absorbsTranslation absorbs (hE.fst.isLocal.comp H)
    ((hE.independent.symm.comp _ _).inner_eq_zero FiltrationCone.dependsOnVar_digitPoint FiltrationCone.dependsOnVar_digitPoint).le]
  refine (dist_coneAdd_right_le ..).trans ((X.dist_digitPoint_le_mul_sqrt_entropy
    (hE.isLocal.comp fun v => forms σ M' (v.2 - onResidues (p ^ k) T v.1)) (full'.isLocal.add (hE.fst.isLocal.comp H))
    periods_le_one).trans ?_)
  rw [NNReal.coe_one, mul_one]
  gcongr 4 * √?_
  refine le_of_eq_of_le (congrArg entropy ?_) (entropy_carry_le T (values σ M') hE)
  funext o
  simp only [map_sub]
  rw [sub_eq_add_neg (values σ M' fun i => (E' o i).val)]
  rfl

end FontaineMazurTheory.Witt
