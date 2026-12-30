import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Matrices
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Moduli
import Mathlib.Data.Matrix.Composition

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations Maass Planes Filter Topology Matrix Polynomial Orbits
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

def hadamard (l : Qbar[X] →ₗ[Qbar] Qbar) (p : Qbar[X]) : Qbar[X] := ∑ u ∈ p.support, monomial u (l (X ^ u) * p.coeff u)

@[simp] theorem coeff_hadamard (l p u) : (hadamard l p).coeff u = l (X ^ u) * p.coeff u := by simp +contextual [hadamard, coeff_monomial]

theorem dvd_hadamard (a b : Qbar) (p : Qbar[X]) {n e d : ℕ} (le : e + d ≤ n) {l : Qbar[X] →ₗ[Qbar] Qbar} (h : ∀ p, l ((X - C b) ^ e * p) = 0) :
    (X - C a) ^ d ∣ hadamard l ((X - C (b * a)) ^ n * p) := by
  induction n generalizing e d l with
  | zero => simp [show d = 0 by omega]
  | succ n k =>
    obtain _ | d := d; · simp
    obtain _ | e := e; · exact ⟨0, by ext; simp_all⟩
    have this (p : Qbar[X]) : hadamard l ((X - C (b * a)) * p) = X * hadamard (l ∘ₗ .mulLeft _ (X - C b)) p + C b * ((X - C a) * hadamard l p) := by
      ext (_ | u) <;> simp [sub_mul, -map_mul, C_mul', pow_succ'] <;> ring
    rw [pow_succ' _ n, mul_assoc, this]
    exact dvd_add ((k (e := e) (by omega) fun p => by simpa [pow_succ', mul_assoc] using h p).mul_left _)
      (.mul_left (pow_succ' (X - C a) d ▸ mul_dvd_mul_left _ (k (by omega) h)) _)

def mulMod {f : Qbar[X]} (h : f.Monic) (r : ℕ) : Qbar[X] →ₐ[Qbar] Matrix (Fin r × Fin f.natDegree) (Fin r × Fin f.natDegree) Qbar :=
  (compAlgEquiv ..).toAlgHom.comp <| (scalarAlgHom ..).comp <| (Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' h)).comp (AdjoinRoot.mkₐ f)

theorem mulMod_apply {f : Qbar[X]} (h : f.Monic) (r g u v) : mulMod h r g u v = if u.1 = v.1 then (g * X ^ v.2.1 %ₘ f).coeff u.2 else 0 := by
  have : AdjoinRoot.powerBasisAux' h v.2 = .mk f (X ^ v.2.1) := ((AdjoinRoot.powerBasis' h).basis_eq_pow v.2).trans (by simp)
  change diagonal (fun _ => Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' h) (AdjoinRoot.mk f g)) u.1 v.1 u.2 v.2 = _
  rw [diagonal_apply]; split
  exacts [by rw [Algebra.leftMulMatrix_eq_repr_mul, this, ← _root_.map_mul]; rfl, rfl]

theorem mulMod_congr {f g g' : Qbar[X]} (h : f.Monic) (r) (d : f ∣ g - g') : mulMod h r g = mulMod h r g' := by
  simp only [mulMod, AlgHom.comp_apply, AdjoinRoot.coe_mkₐ, AdjoinRoot.mk_eq_mk.2 d]

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} {L : Lin} {κ : Type} [Finite κ] {f g g' : τ → Qbar[X]} {t : ℝ}
  {𝒜 : Acts Q R L} {ℬ : Acts Q' R L} {𝒥 : Acts (Q.mul Q') R L} (m : IsMonic R Q f t)

variable (Q' f) in
def place (i) (p : Fin (Q' i / (f i).natDegree) × Fin (f i).natDegree) : Fin (Q' i) := (finProdFinEquiv p).castLE (Nat.div_mul_le_self ..)

theorem injective_place (i) : (place Q' f i).Injective := (Fin.castLE_injective _).comp (Equiv.injective _)

variable (Q' f) in
abbrev blocks := (Space.block Q').comap (place Q' f) (.of_forall injective_place)

variable (ℬ) in
def onBlocks (g : τ → Qbar[X]) : L.Map Unit Unit := ℬ.op (blocks Q' f) (blocks Q' f) fun i => mulMod (m.monic i) _ (g i)

variable [PolyClosed R]

theorem entry_mulMod (h : IsPoly R g) {u v : τ → ℕ} (l : ∀ᶠ i in τ.𝒰, v i ≤ (f i).natDegree) (m : IsMonic R Q f t) :
    R fun i => (g i * X ^ v i %ₘ f i).coeff (u i) := (m.rem.poly (h.mul (.X_pow (m.poly.short.mono l)))).coeffs u

theorem entries_mulMod (h : IsPoly R g) {r : τ → ℕ} : Entries R fun i => mulMod (m.monic i) (r i) (g i) :=
  ((m.rem.comp (.mul h)).entries (k := fun i => (f i).natDegree) m.poly.short).of_entries <| .of_forall fun i u v => by
    rw [mulMod_apply]; split; exacts [.inr ⟨_, _, rfl⟩, .inl rfl]

theorem onBlocks_mul (h : IsPoly R g) (h' : IsPoly R g') : onBlocks ℬ m g * onBlocks ℬ m g' = onBlocks ℬ m fun i => g i * g' i := by
  simp only [onBlocks, _root_.map_mul]; exact ℬ.op_comp _ _ _ (entries_mulMod m h) (entries_mulMod m h')

theorem onBlocks_sum {α : Type} {s : Finset α} {g : α → τ → Qbar[X]} (h : ∀ k, IsPoly R (g k)) :
    ∑ k ∈ s, onBlocks ℬ m (g k) = onBlocks ℬ m fun i => ∑ k ∈ s, g k i := by
  simp only [onBlocks, map_sum, ℬ.op_sum _ _ fun k _ => entries_mulMod m (h k)]

theorem onBlocks_congr (h : IsPoly R g) (d : ∀ᶠ i in τ.𝒰, f i ∣ g i - g' i) : onBlocks ℬ m g = onBlocks ℬ m g' :=
  ℬ.op_congr _ _ (entries_mulMod m h) (d.mono fun _ => mulMod_congr _ _)

omit [PolyClosed R] in
theorem ratio_blocks (m : IsMonic R Q f t) (r : Q'.Ratio Q 0) (p : 0 < t) {k s} (h : Q.Ratio k s) :
    Q'.Ratio (fun i => Q' i / (f i).natDegree * k i) (s / t) := by
  have n (i) : (Q i : ℝ) ≠ 0 := mod_cast (Q.pos i).ne'
  exact ratio_periods (by simpa [div_mul_div_cancel₀ (n _)] using m.ratio.mul r) ((m.ratio.eventually_ne p.ne').mono fun i h => by contrapose! h; simp [Nat.le_zero.1 h])
    ((h.div m.ratio p.ne').congr fun i => div_div_div_cancel_right₀ (n i) ..) 0

variable [Ranked L]

theorem onBlocks_one (r : Q'.Ratio Q 0) (p : 0 < t) : onBlocks ℬ m (fun _ => 1) = 1 := by
  refine eq_one_of_rk (by simp [onBlocks_mul m .one .one]) ?_
  simp only [onBlocks, _root_.map_one]
  rw [← Acts.sub_eq, ℬ.rk_sub _ (by simpa using ratio_blocks m r p m.ratio), div_self p.ne']; simp

variable [Q.Linear]

def shearMod {f : Qbar[X]} (h : f.Monic) (n r : ℕ) := comp _ _ _ _ _ (diagonal fun u : Fin n => mulMod h r (X ^ u.1))

theorem shearMod_apply {f : Qbar[X]} (h : f.Monic) (n r u v) :
    shearMod h n r u v = if u.1 = v.1 ∧ u.2.1 = v.2.1 then (X ^ v.1.1 * X ^ v.2.2.1 %ₘ f).coeff u.2.2 else 0 := by
  by_cases e : u.1 = v.1 <;> simp [shearMod, e, mulMod_apply, -map_pow]

theorem rem_shearMod {f g : Qbar[X]} (m : f.Monic) (N r : ℕ) {a b : Qbar} {n e d : ℕ} (le : e + d ≤ n) (h : f ∣ (X - C a) ^ d * g) :
    (Matrix.of fun u v : Fin N => (X ^ v.1 %ₘ (X - C b) ^ e).coeff u) ⊗ₖ mulMod m r 1 * shearMod m N r *
      (Matrix.of fun u v : Fin N => (X ^ v.1 - X ^ v.1 %ₘ (X - C (b * a)) ^ n).coeff u) ⊗ₖ mulMod m r g = 0 := by
  have z (p) (d : f ∣ p) : mulMod m r p = 0 := (mulMod_congr m r (dvd_sub d (dvd_zero _))).trans (map_zero _)
  have k {α β : Type} (a : Matrix α α Qbar) (b : Matrix β β Qbar) : a ⊗ₖ b = comp _ _ _ _ _ (a.map (· • b)) := rfl
  rw [shearMod]; generalize mulMod m r = μ at z
  rw [k, k]; simp only [← compRingEquiv_apply]; rw [← RingEquiv.map_mul, ← RingEquiv.map_mul, RingEquiv.map_eq_zero_iff]
  refine Matrix.ext fun x y => ?_
  obtain ⟨c, o⟩ : _ ∣ (X ^ y.1 - X ^ y.1 %ₘ (X - C (b * a)) ^ n : Qbar[X]) := dvd_sub_comm.1 (dvd_modByMonic_sub ..)
  have := z _ <| h.trans <| mul_dvd_mul_right (dvd_hadamard a b c le (l := lcoeff _ x ∘ₗ modByMonicHom ((X - C b) ^ e))
    fun p => by simp [self_mul_modByMonic ((monic_X_sub_C b).pow e)]) g
  rw [← o, (hadamard ..).as_sum_range' N (y.2.trans_le' (natDegree_le_iff_coeff_eq_zero.2 fun k l => by
    rw [coeff_hadamard, coeff_sub, coeff_eq_zero_of_natDegree_lt (natDegree_modByMonic_le_left.trans_lt (by simpa))]; simp [l.ne'])),
    Finset.sum_range, Finset.sum_mul, map_sum] at this
  refine (Finset.sum_congr rfl fun u _ => ?_).trans this
  simp only [mul_diagonal, map_apply, of_apply, ← smul_X_eq_monomial, ← map_smul μ, ← _root_.map_mul μ]
  exact congrArg μ (by simp [smul_smul, mul_comm (G := Qbar)])

theorem entries_shearMod {c : ℕ} {r : τ → ℕ} : Entries R fun i => shearMod (m.monic i) (c * Q i) (r i) := by
  have : Entries R fun i => Matrix.of fun (u : ℕ) (v : Fin (c * Q i) × Fin (f i).natDegree) => (X ^ v.1.1 * X ^ v.2.1 %ₘ f i).coeff u :=
    .of_fun (fun i (k : ℕ × ℕ × ℕ) => (X ^ k.1 * X ^ k.2.1 %ₘ f i).coeff k.2.2) (fun i k => k.1 ≤ c * Q i ∧ k.2.1 ≤ (f i).natDegree)
      (.of_forall fun i u v => ⟨(v.1, v.2, u), ⟨v.1.2.le, v.2.2.le⟩, rfl⟩) fun k h =>
        entry_mulMod (.X_pow ((Width.Linear.short.mul c).mono (h.mono fun _ h => h.1))) (h.mono fun _ h => h.2) m
  exact this.of_entries <| .of_forall fun i u v => by rw [shearMod_apply]; split; exacts [.inr ⟨_, (_, _), rfl⟩, .inl rfl]

variable (κ 𝒥) in
def blockShear : L.Map κ κ := 𝒥.op (product (.monomials Q κ) (blocks Q' f)) (product (.monomials Q κ) (blocks Q' f)) fun i => shearMod (m.monic i) _ _

theorem corank_ker_shear_sub_blockShear_le (j : IsJoint 𝒜 ℬ 𝒥) (l : Nat.card κ < t) :
    exc ⊤ (shear κ 𝒥 - blockShear κ 𝒥 m).ker ≤ Nat.card κ * (Nat.card κ / t) := by
  have p := l.trans_le' (Nat.cast_nonneg _)
  let low i (v : Fin (Q' i / (f i).natDegree) × Fin (f i).natDegree) := v.2 < (f i).natDegree - Nat.card κ * Q i
  have el := (Entries.one (ι := fun i => Fin (Nat.card κ * Q i))).kronecker (entries_indicator (R := R) low) fun _ _ => RingClosed.mul (P := R)
  have k := j.op (.monomials Q κ) (blocks Q' f) .one (entries_indicator low)
  have r := ratio_indicator ℬ (blocks Q' f) low
  generalize ℬ.op (blocks Q' f) (blocks Q' f) _ = π at k r
  have e : shear κ 𝒥 * each κ π = blockShear κ 𝒥 m * each κ π := by
    rw [op_monomials_one, one_mul] at k
    have c := op_comap 𝒥 (plane Q Q' κ) (fun i => Prod.map id (place Q' f i)) (.of_forall fun i => Function.injective_id.prodMap (injective_place i))
    have s := (product (.monomials Q κ) (blocks Q' f)).poly
    rw [← k]
    refine (congrArg _ (c _)).trans <| (𝒥.op_comp _ _ _ (entries_ite _) (((Entries.one.submatrix ..).mul el s).mul (Entries.one.submatrix ..) s)).trans <|
      .trans ?_ ((𝒥.op_comp _ _ _ (entries_shearMod m) el).trans (c _)).symm
    congr 1; funext i; simp only [← Matrix.mul_assoc]; congr 1
    rw [← diagonal_one (n := Fin _), diagonal_kronecker_diagonal]
    ext x ⟨u, b, w⟩; simp only [mul_diagonal]
    by_cases h : low i (b, w); swap; · simp [h]
    have lt : u.1 + w < (f i).natDegree := by have := u.2; simp only [low] at h; omega
    have this (y) : shearMod (m.monic i) _ _ y (u, b, w) = if y = (u, b, ⟨_, lt⟩) then 1 else 0 := by
      rw [shearMod_apply, ← pow_add, (modByMonic_eq_self_iff (m.monic i)).2 (degree_lt_degree (by simpa)), coeff_X_pow]
      simp [Prod.ext_iff, Fin.ext_iff, ite_and]
    congr 1
    simp only [Matrix.mul_apply, this]
    simp [Matrix.one_apply]
    simp [Prod.ext_iff, Fin.ext_iff, place, add_assoc]
  have : π.range.pow κ ≤ (shear κ 𝒥 - blockShear κ 𝒥 m).ker := fun x h => by
    simp only [Lin.Sub.mem_pow, Lin.Map.mem_image] at h
    choose y _ h using h
    obtain rfl : each κ π (y · ()) = x := funext fun k => congrFun (h k) ()
    simpa [sub_eq_zero] using congrArg (· (y · ())) e
  have q : Q.Ratio (fun i => (f i).natDegree - Nat.card κ * Q i) (t - Nat.card κ) :=
    have c : Q.Ratio (fun i => Nat.card κ * Q i) (Nat.card κ) := by simpa using Q.ratio_mul (Nat.card κ) Q.ratio_self
    (m.ratio.sub c).congr' <| (c.eventually_lt m.ratio l).mono fun i h => by
      rw [div_lt_div_iff_of_pos_right (mod_cast Q.pos i), Nat.cast_lt] at h; simp only [Nat.cast_sub h.le, sub_div]
  replace r := tendsto_nhds_unique r <| (ratio_blocks m j.ratio p q).congr fun i => by
    simp only [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, low]; simp [Fin.card_filter_val_lt]
  grw [← this, excess_of_ge₂ le_top, rk_top, rk_pow, r]; apply le_of_eq; field_simp; ring

omit [Ranked L] in
theorem rem_blockShear (j : IsJoint 𝒜 ℬ 𝒥) {a b : τ → Qbar} {n e d : τ → ℕ} {s s'} (le : ∀ i, e i + d i ≤ n i) (p : IsPoly R g)
    (h : ∀ᶠ i in τ.𝒰, f i ∣ (X - C (a i)) ^ d i * g i) (u : IsMonic R Q (fun i => (X - C (b i)) ^ e i) s)
    (v : IsMonic R Q (fun i => (X - C (b i * a i)) ^ n i) s') :
    (𝒜.rem κ fun i => (X - C (b i)) ^ e i) * each κ (onBlocks ℬ m fun _ => 1) * blockShear κ 𝒥 m *
      ((𝒜.oper κ κ fun i p => p - p %ₘ (X - C (b i * a i)) ^ n i) * each κ (onBlocks ℬ m g)) = 0 := by
  have s := (product (.monomials Q κ) (blocks Q' f)).poly
  have x := u.rem.block (Q := Q) (c := Nat.card κ) (k := fun i => Nat.card κ * Q i)
  have y := (IsOper.id.sub v.rem).block (Q := Q) (c := Nat.card κ) (k := fun i => Nat.card κ * Q i)
  have x' := x.kronecker (entries_mulMod m .one (r := fun i => Q' i / (f i).natDegree)) fun _ _ => RingClosed.mul (P := R)
  have y' := y.kronecker (entries_mulMod m p (r := fun i => Q' i / (f i).natDegree)) fun _ _ => RingClosed.mul (P := R)
  have z := x'.mul (entries_shearMod m) s
  rw [Acts.rem, Acts.oper, Acts.oper, onBlocks, onBlocks, ← j.op _ _ x (entries_mulMod m .one), ← j.op _ _ y (entries_mulMod m p), blockShear,
    Lin.Map.mul_eq_comp, Lin.Map.mul_eq_comp, 𝒥.op_comp _ _ _ x' (entries_shearMod m), 𝒥.op_comp _ _ _ z y']
  exact (𝒥.op_congr _ _ (z.mul y' s) (h.mono fun i h => rem_shearMod (m.monic i) _ _ (le i) h)).trans (𝒥.op_zero ..)

end RankTwoForms.Integers.Gauss
