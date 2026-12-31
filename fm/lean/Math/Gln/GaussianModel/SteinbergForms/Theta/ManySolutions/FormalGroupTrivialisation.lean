import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.IntegerPullbacks
import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.Conjugates

noncomputable section
namespace SteinbergForms.Theta.Many
open Abelian Legs.Heights MvPowerSeries Filter
open scoped Classical Pointwise

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Finite α] {A : Torus V ι} {Λ : Submodule ℤ V} {H H' : Matrix ι ι ℂ} {E E' F : V → MvPowerSeries ι Qbar}
  {K : Finset Qbar} {O : Subring Qbar} {P : QPlace} {f u u' : MvPowerSeries ι Qbar} {q p₀ : ℕ} {a : V} {s s' : Set (V → MvPowerSeries ι Qbar)}

abbrev AlgebraicIntegers₇ : Subring Qbar := (integralClosure ℤ Qbar).toSubring

theorem dilate_mul (x y : Qbar) : (dilate (x * y) : Germ ι ι Qbar) = (dilate x).comp (dilate y) := by ext1; simp [smul_smul]

def funs (G : Formal ι (fieldIntegers K)) (O : Subring Qbar) (q : ℕ) : Subalgebra O (MvPowerSeries ι Qbar) :=
  (series ι O).comap (((dilate (q : Qbar)).comp G.log).pull.restrictScalars O)

variable {G : Formal ι (fieldIntegers K)}

theorem mem_funs : f ∈ funs G O q ↔ G.log.pull ((dilate (q : Qbar)).pull f) ∈ series ι O := by rw [← Germ.comp_pull]; rfl

theorem mem_functions_mul_iff_pull_dilate {m : ℕ} : f ∈ funs G O (m * q) ↔ (dilate (m : Qbar)).pull f ∈ funs G O q := by simp only [mem_funs, Nat.cast_mul, dilate_mul, Germ.comp_pull]

theorem dilate_mem (l : AlgebraicIntegers₇ ≤ O) (h : f ∈ funs G O q) (m : ℕ) : (dilate (m : Qbar)).pull f ∈ funs G O q := by
  obtain ⟨x, int, e⟩ : ∃ x : Germ ι ι Qbar, (∀ i, x i ∈ series ι O) ∧ (dilate (m : Qbar)).comp G.log = G.log.comp x := by
    induction m with
    | zero => exact ⟨0, by simp, by ext1; simp⟩
    | succ m ih =>
      obtain ⟨x, int, e⟩ := ih
      refine ⟨G.add.comp (x.pair .id), fun i => pull_mem (Sum.forall.2 ⟨int, X_mem⟩) fun d => l (G.add_mem i d).2, Germ.ext fun i => ?_⟩
      rw [G.log.comp_apply, Germ.comp_pull, G.log_add, map_add, ← Germ.comp_pull, ← Germ.comp_pull, Germ.inl_comp, Germ.inr_comp, ← Germ.comp_apply, ← e]; simp [add_smul]
  rw [← mem_functions_mul_iff_pull_dilate, mul_comm, mem_functions_mul_iff_pull_dilate, mem_funs, ← Germ.comp_pull, e, Germ.comp_pull]
  exact pull_mem int (mem_funs.1 h)

variable (A Λ H P E) in
structure IntegralAt : Prop where
  mem : E ∈ A.Θ Λ H
  le (a : V) : Λ.mkQ a ∈ tame Λ P.p → P.v (constantCoeff (E a)) ≤ 1

theorem IntegralAt.mul (h : IntegralAt A Λ H E P) (k : IntegralAt A Λ H' E' P) : IntegralAt A Λ (H + H') (E * E') P :=
  ⟨Torus.mul_mem_Θ h.1 k.1, fun a t => by simpa using mul_le_one' (h.2 a t) (k.2 a t)⟩

variable (A Λ G p₀ q) in
structure Gauge (H : Matrix ι ι ℂ) (a : V) (s : Set (V → MvPowerSeries ι Qbar)) (u : MvPowerSeries ι Qbar) : Prop where
  const : constantCoeff u = 1
  field : ∀ᶠ K in atTop, u ∈ series ι (fld K).toSubring
  mem : ∀ F ∈ s, u * F a ∈ funs G AlgebraicIntegers₇ q
  unit (P : QPlace) : p₀ < P.p → ∃ E, IntegralAt A Λ H E P ∧ P.v (constantCoeff (E a)) = 1 ∧ u * E a ∈ funs G P.v.integer q

theorem Gauge.mul (h : Gauge A Λ q p₀ G H a s u) (k : Gauge A Λ q p₀ G H' a s' u') : Gauge A Λ q p₀ G (H + H') a (s * s') (u * u') where
  const := by simp [h.1, k.1]
  field := by filter_upwards [h.2, k.2] with _ using mul_mem
  mem := by rintro _ ⟨F, f, E, e, rfl⟩; exact mul_mul_mul_comm u (F a) u' (E a) ▸ mul_mem (h.3 F f) (k.3 E e)
  unit P l := let ⟨E, x, y, z⟩ := h.4 P l; let ⟨F, x', y', z'⟩ := k.4 P l
    ⟨_, x.mul x', by simp [y, y'], mul_mul_mul_comm u (E a) u' (F a) ▸ mul_mem z z'⟩

theorem dilate_series (h : u ∈ series ι O) (m : ℕ) : (dilate (m : Qbar)).pull u ∈ series ι O := fun d => by
  rw [coeff_dilate]; exact mul_mem (pow_mem (natCast_mem ..) _) (h d)

theorem Gauge.times {m : ℕ} (h : Gauge A Λ q p₀ G H (m • a) s u) : Gauge A Λ q p₀ G (m ^ 2 • H) a (times m '' s) ((dilate (m : Qbar)).pull u) where
  const := by simp [h.1]
  field := h.2.mono fun _ h => dilate_series h m
  mem := Set.forall_mem_image.2 fun F f => by simpa using dilate_mem le_rfl (h.3 F f) m
  unit P l := let ⟨E, x, y, z⟩ := h.4 P l
    ⟨_, ⟨times_mem x.1 m, fun a t => by simpa using x.2 (m • a) (map_nsmul Λ.mkQ .. ▸ nsmul_mem t m)⟩, by simpa, by simpa using dilate_mem (O := P.v.integer) (fun _ => P.v_le_of_isIntegral) z m⟩

variable [Λ.IsLattice ℚ] [A.Algebraic]

theorem IntegralAt.div_mem (i : IntegralAt A Λ H E P) (h : A.Ample Λ H) (X : Abelian.Model A Λ P) (t : Λ.mkQ a ∈ tame Λ P.p) (n : P.v (constantCoeff (E a)) = 1)
    (m : X.triv H a * X.log.pull f ∈ series ι P.v.integer) : X.log.pull (f * (E a)⁻¹) ∈ series ι P.v.integer := by
  obtain ⟨u, e⟩ := X.triv_unit H a
  have o : P.v (constantCoeff (X.triv H a * X.log.pull (E a))) = 1 := by simp [e, n, P.isUnit_iff.1 u.isUnit]
  convert mul_mem m (inv_mem_series (X.v_coeff_le h i.1 i.2 t) (by rw [Valuation.mem_integer_iff, map_inv₀, o, inv_one])) using 1
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (P.v.ne_zero_iff.1 (o ▸ one_ne_zero)), mul_left_comm, ← map_mul, mul_assoc,
    MvPowerSeries.inv_mul_cancel _ (P.v.ne_zero_iff.1 (n ▸ one_ne_zero)), mul_one]

variable (A Λ G p₀ q) in
def HasGauges (a : V) : Prop := ∀ H, A.Ample Λ H → ∃ u, constantCoeff u = 1 ∧ (∀ᶠ K in atTop, u ∈ series ι (fld K).toSubring) ∧
  (∀ P : QPlace, p₀ < P.p → ∀ F, IntegralAt A Λ H F P → u * F a ∈ funs G P.v.integer q) ∧ ∀ F ∈ A.Θ Λ H, ∃ N : ℕ, 0 < N ∧ N • (u * F a) ∈ funs G AlgebraicIntegers₇ q

variable (A Λ G p₀ q) in
def Generates : Prop := ∀ P : QPlace, p₀ < P.p → Nonempty (Abelian.Model A Λ P) ∧ ∀ (X : Abelian.Model A Λ P) f, X.log.pull f ∈ series ι P.v.integer → f ∈ funs G P.v.integer q

variable (A Λ) in
theorem exists_gauges : ∃ (K : _) (G : Formal ι (fieldIntegers K)) (Q : ℕ), 0 < Q ∧ ∀ᶠ p₀ in atTop, Generates A Λ Q p₀ G ∧ HasGauges A Λ Q p₀ G 0 := by
  obtain ⟨t, -⟩ := A.exists_coords 0
  obtain ⟨H₀, h₀⟩ := A.exists_ample Λ
  obtain ⟨c, m₀, amp, span⟩ : ∃ c : Finset _, H₀ ∈ c ∧ (∀ H : c, A.Ample Λ H.1) ∧ ∀ H, A.Ample Λ H → H ∈ AddSubgroup.closure c :=
    let ⟨c, a, l⟩ := exists_classes A Λ
    ⟨insert H₀ c, by simp, by simpa [h₀], fun H h => (Submodule.span_int_eq_addSubgroupClosure _).le (Submodule.span_mono (by simp) (l H h))⟩
  have unit {H} (h : A.Ample Λ H) : ∃ E ∈ A.Θ Λ H, constantCoeff (E 0) = 1 :=
    let ⟨E, m, n⟩ := Torus.exists_Θ_unit h.posDef h.even {0}
    ⟨(constantCoeff (E 0))⁻¹ • E, Submodule.smul_mem _ _ m, by simpa using inv_mul_cancel₀ (n 0 (by simp))⟩
  choose e mem val using fun H => unit (amp H)
  obtain ⟨L, hL, big⟩ : ∃ L, A.Ample Λ L ∧ ∀ H : c, A.Ample Λ (L - H.1) :=
    let ⟨_, p, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun H => h₀.eventually_sub (amp H).posDef.1 (amp H).divisible)).exists
    ⟨_, h₀.nsmul p, h⟩
  choose e' mem' val' using fun H => unit (big H)
  obtain ⟨U, mU, vU⟩ := unit hL
  obtain ⟨d, b, -⟩ := Torus.exists_basis_Θ hL.posDef hL.even
  obtain ⟨K, G, Q, z, -, ring⟩ := exists_formal' t (P := 1) (by simp [Function.Injective]) (J := c ⊕ Fin d) (u := Sum.elim _ _) (Sum.forall.2
    ⟨fun H => t.ratio hL U mU (e H * e' H) (by simpa using Torus.mul_mem_Θ (mem H) (mem' H)) 0 (by simp [val, val']), fun j => t.ratio hL _ (b j).2 _ mU 0 (by simp [vU])⟩)
  replace ring (N : ℕ) (j h) : N • _ ∈ funs G AlgebraicIntegers₇ Q := mem_funs.2 (by
    have := series_mono (inf_le_right : _ ≤ AlgebraicIntegers₇) (G.mem_ring.1 (ring N j h))
    rwa [Matrix.smul_one_eq_diagonal, Nat.cast_smul_eq_nsmul, ← map_nsmul] at this)
  let R : Subalgebra Qbar (MvPowerSeries ι Qbar) :=
    { carrier := {f | ∃ N : ℕ, 0 < N ∧ N • f ∈ funs G AlgebraicIntegers₇ Q}
      mul_mem' := fun ⟨N, p, h⟩ ⟨M, q, k⟩ => ⟨N * M, by positivity, smul_mul_smul_comm N (β := MvPowerSeries ι Qbar) _ M _ ▸ mul_mem h k⟩
      add_mem' := fun ⟨N, p, h⟩ ⟨M, q, k⟩ => ⟨N * M, by positivity, by rw [smul_add, mul_nsmul, mul_nsmul']; exact add_mem (nsmul_mem h M) (nsmul_mem k N)⟩
      algebraMap_mem' x := let ⟨N, p, i⟩ := exists_den fun _ : Unit => x
        ⟨N, p, by rw [← map_nsmul, nsmul_eq_mul]; exact Algebra.algebraMap_eq_smul_one (A := MvPowerSeries ι Qbar) (N * x) ▸ (funs G AlgebraicIntegers₇ Q).smul_mem (one_mem _) ⟨_, i ()⟩⟩ }
  have all (j) : _ ∈ R := (exists_den fun _ : Unit => _).imp fun N h => ⟨h.1, ring N j (h.2 ())⟩
  have pow (k : ℕ) : A.Θ Λ (2 ^ k • L) ≤ R.toSubmodule.comap (.mulRight Qbar ((U 0)⁻¹ ^ 2 ^ k) ∘ₗ .proj 0) := by
    induction k with
    | zero =>
      rw [pow_zero, one_smul, pow_one, ← (Submodule.span_range_subtype_eq_top_iff _ fun j => (b j).2).1 b.span_eq]
      exact Submodule.span_le.2 (Set.range_subset_iff.2 fun j => all (.inr j))
    | succ k h =>
      rw [pow_succ', mul_smul, ← (hL.nsmul (by positivity)).Θ_sq]
      refine Submodule.mul_le.2 fun F m E n => show F 0 * E 0 * _ ∈ R from ?_
      rw [two_mul, pow_add, mul_mul_mul_comm]; exact R.mul_mem (h m) (h n)
  have sec (k : ℕ) : ∀ F ∈ A.Θ Λ (k • L), F 0 * (U 0)⁻¹ ^ k ∈ R := Nat.decreasingInduction (motive := fun k _ => ∀ F ∈ A.Θ Λ (k • L), F 0 * (U 0)⁻¹ ^ k ∈ R)
    (fun k _ h F m => by
      have := h (F * U) (succ_nsmul L k ▸ Torus.mul_mem_Θ m mU)
      rwa [pow_succ, Pi.mul_apply, mul_mul_mul_comm, MvPowerSeries.mul_inv_cancel _ (by simp [vU]), mul_one] at this) (fun _ m => pow k m) k.lt_two_pow_self.le
  choose N pN den using fun j => all (.inr j)
  choose M pM int using fun H => (amp H).exists_denominator (mem H)
  obtain ⟨p₁, large⟩ := large_iff.1 <| (large_iff.2 (A.eventually_model Λ)).and <| (eventually_generate (σ := ι) hL mU b (by simp [vU])).and <|
    (eventually_all.2 fun j => eventually_v_eq (x := N j) (mod_cast (pN j).ne')).and (eventually_all.2 fun j => eventually_v_eq (x := M j) (mod_cast (pM j).ne'))
  refine ⟨K, G, Q, Nat.pos_of_ne_zero (mod_cast z), (eventually_ge_atTop p₁).mono fun p₀ le => ?_⟩
  replace large (P : QPlace) (l : p₀ < P.p) := large P (le.trans_lt l)
  have gen : Generates A Λ Q p₀ G := fun P l => (large P l).imp_right fun h X => h.1 X _ fun j d => by
    simpa [Valuation.mem_integer_iff, (large P l).2.2.1, Germ.comp_pull, ← Nat.cast_smul_eq_nsmul Qbar, -nsmul_eq_mul] using P.v_le_of_isIntegral (mem_funs.1 (den j) d)
  let Nice (H) := A.Ample Λ H ∧ ∃ E ∈ A.Θ Λ H, constantCoeff (E 0) = 1 ∧ 
    (∃ k : ℕ, ∃ Z ∈ A.Θ Λ (k • L - H), constantCoeff (Z 0) = 1 ∧ U 0 ^ k * ((E * Z) 0)⁻¹ ∈ R) ∧ ∀ P : QPlace, p₀ < P.p → IntegralAt A Λ H E P
  have nice (H : c) : Nice H := ⟨amp H, _, mem H, val H, ⟨1, e' H, by simpa using mem' H, val' H, by rw [pow_one]; exact all (.inl H)⟩,
    fun P l => ⟨mem H, fun a _ => by simpa [(large P l).2.2.2 H] using P.v_le_of_isIntegral (int H a)⟩⟩
  have add {H H'} : Nice H → Nice H' → Nice (H + H') := fun ⟨h, E, m, v, ⟨k, Z, n, w, r⟩, i⟩ ⟨h', E', m', v', ⟨k', Z', n', w', r'⟩, i'⟩ =>
    ⟨h.add h', _, Torus.mul_mem_Θ m m', by simp [v, v'], ⟨k + k', Z * Z', by rw [add_smul, add_sub_add_comm]; exact Torus.mul_mem_Θ n n', by simp [w, w'],
      by convert mul_mem r r' using 1; simp; ring⟩, fun P l => (i P l).mul (i' P l)⟩
  refine ⟨gen, fun H h => ?_⟩
  obtain ⟨H', ⟨h₁, E, m, v, -, i⟩, h₂, E', m', v', ⟨k, Z, n, w, r⟩, i'⟩ : ∃ H', Nice H' ∧ Nice (H + H') := AddSubgroup.closure_induction (p := fun H _ => ∃ H', Nice H' ∧ Nice (H + H'))
    (fun H m => ⟨H, nice ⟨H, m⟩, add (nice ⟨H, m⟩) (nice ⟨H, m⟩)⟩) ⟨H₀, by simpa only [zero_add, and_self] using nice ⟨_, m₀⟩⟩
    (fun x y _ _ ⟨u, a, b⟩ ⟨v, c, d⟩ => ⟨_, add a c, add_add_add_comm x u y v ▸ add b d⟩) (fun x _ ⟨u, a, b⟩ => ⟨_, b, by rwa [neg_add_cancel_left]⟩) (span H h)
  refine ⟨E 0 * (E' 0)⁻¹, by simp [v, v'], ?_, fun P l F j => ?_, fun F f => show _ ∈ R from ?_⟩
  · filter_upwards [(Torus.overNumberField h₁ m 0).eventually_series, (Torus.overNumberField h₂ m' 0).eventually_series] with _ a b
    exact mul_mem a (inv_mem_series b (by simp [v']))
  · obtain ⟨X⟩ := (large P l).1
    refine (gen P l).2 X _ ?_
    rw [← mul_rotate]
    exact (i' P l).div_mem h₂ X (a := 0) (zero_mem _) (by simp [v']) (X.v_coeff_le h₂ (j.mul (i P l)).1 (j.mul (i P l)).2 (a := 0) (zero_mem _))
  · convert mul_mem (sec k (F * E * Z) (by simpa only [add_sub_cancel] using Torus.mul_mem_Θ (Torus.mul_mem_Θ f m) n)) r using 1
    trans E 0 * (E' 0)⁻¹ * F 0 * (U 0 * (U 0)⁻¹) ^ k * (Z 0 * (Z 0)⁻¹)
    · simp [vU, w]
    · simp only [Pi.mul_apply, MvPowerSeries.mul_inv_rev]; ring

omit [Λ.IsLattice ℚ] [Module ℚ V] in
theorem mem_tame (t : q • a ∈ Λ) (small : ∀ p, p.Prime → p ∣ q → p ≤ p₀) (l : p₀ < P.p) : Λ.mkQ a ∈ tame Λ P.p :=
  ⟨q, (P.prime.coprime_iff_not_dvd.2 fun d => (small _ P.prime d).not_gt l).symm, (map_nsmul ..).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 t)⟩

omit [A.Algebraic] in
theorem HasGauges.translate {Q} (g : HasGauges A Λ Q p₀ G 0) (p : 0 < q) (t : q • a ∈ Λ) (small : ∀ p, p.Prime → p ∣ q → p ≤ p₀) : HasGauges A Λ (q * Q) p₀ G a := fun H h => by
  obtain ⟨u, one, field, int, den⟩ := g _ (h.nsmul (pow_pos p 2))
  have e : (dilate (q : Qbar)).pull ((dilate (q : Qbar)⁻¹).pull u) = u := by ext; simp [coeff_dilate, p.ne']
  refine ⟨(dilate (q : Qbar)⁻¹).pull u, by simpa, field.mono fun K h d => ?_, fun P l F i => ?_, fun F m => ?_⟩
  · rw [coeff_dilate]; exact (fld K).mul_mem (pow_mem (inv_mem (natCast_mem ..)) _) (h d)
  · obtain ⟨E, m, z, v⟩ := exists_translate h i.1 p t
    rw [mem_functions_mul_iff_pull_dilate, map_mul, e, ← z]
    exact int P l E ⟨m, fun b k => (v P b).trans_le (i.2 _ (by rw [map_add, map_nsmul]; exact add_mem (nsmul_mem k q) (mem_tame t small l)))⟩
  · obtain ⟨E, m, z, -⟩ := exists_translate h m p t
    simpa only [mem_functions_mul_iff_pull_dilate, map_nsmul, map_mul, e, z] using den E m

omit [Λ.IsLattice ℚ] [A.Algebraic] in
theorem exists_unitAt (h : A.Ample Λ H) (X : Abelian.Model A Λ P) (t : Λ.mkQ a ∈ tame Λ P.p) : ∃ E, IntegralAt A Λ H E P ∧ P.v (constantCoeff (E a)) = 1 := by
  obtain ⟨f, m, u⟩ := X.exists_unit h {⟨_, t⟩}
  obtain ⟨F, m, rel⟩ := X.exists_generic h f m
  have e (a t) : P.v (constantCoeff (f ⟨Λ.mkQ a, t⟩)).1 = P.v (constantCoeff (F a)) := by
    obtain ⟨u, e⟩ := X.triv_unit H a
    simpa [e, P.isUnit_iff.1 u.isUnit] using congr(P.v (constantCoeff $(rel a t)))
  exact ⟨F, ⟨m, fun a t => e a t ▸ P.v_le _⟩, e a t ▸ P.isUnit_iff.1 ((u _ (by simp)).map constantCoeff)⟩

variable (A Λ G p₀ q) in
def HasGens (H : Matrix ι ι ℂ) (site : α → V) (S : Submodule Qbar (V → MvPowerSeries ι Qbar)) (b : ℝ) : Prop := ∃ s : Set _, s.Finite ∧ .span Qbar s = S ∧
  (∀ F ∈ s, (∀ a, IsIntegral ℤ (constantCoeff (F a))) ∧ ValuesLe F (.exp b)) ∧ ∀ j, ∃ u, Gauge A Λ q p₀ G H (site j) s u

variable {site : α → V} {S S' : Submodule Qbar (V → MvPowerSeries ι Qbar)} {b b' : ℝ} {Q : ℕ}

omit [Λ.IsLattice ℚ] [A.Algebraic] [Finite α] in
theorem HasGens.mul : HasGens A Λ q p₀ G H site S b → HasGens A Λ q p₀ G H' site S' b' → HasGens A Λ q p₀ G (H + H') site (S * S') (b + b') := by
  rintro ⟨s, f, rfl, v, g⟩ ⟨s', f', rfl, v', g'⟩
  refine ⟨s * s', f.mul f', (Submodule.span_mul_span ..).symm, ?_, fun j => let ⟨_, x⟩ := g j; let ⟨_, y⟩ := g' j; ⟨_, x.mul y⟩⟩
  rintro _ ⟨F, m, E, n, rfl⟩
  exact ⟨fun a => by simpa using ((v F m).1 a).mul ((v' E n).1 a), fun a e => by simpa [Real.exp_add] using norm_mul_le_of_le ((v F m).2 a e) ((v' E n).2 a e)⟩

omit [A.Algebraic] [Finite α] in
theorem HasGens.times {m : ℕ} (g : HasGens A Λ q p₀ G H (fun _ : Unit => 0) (A.Θ Λ H) b) (h : A.Ample Λ H) (t : ∀ j, m • site j ∈ Λ) :
    HasGens A Λ q p₀ G (m ^ 2 • H) site ((A.Θ Λ H).map (times m).toLinearMap) b := by
  obtain ⟨s, f, e, v, g⟩ := g
  obtain ⟨u, g⟩ := g ()
  exact ⟨_, f.image (Many.times m), e ▸ Submodule.span_image (Many.times m).toLinearMap,
    Set.forall_mem_image.2 fun F i => ⟨fun a => by simpa using (v F i).1 _, fun a => by simpa using (v F i).2 _⟩, fun j => ⟨_, .times ⟨g.1, g.2,
      fun F i => apply_of_mem h (e.le (Submodule.subset_span i)) (t j) ▸ g.3 F i, fun P l => (g.4 P l).imp fun E k => by rwa [apply_of_mem h k.1.1 (t j)]⟩⟩⟩

variable (gen : Generates A Λ Q p₀ G) (g : HasGauges A Λ Q p₀ G 0) (p : 0 < q) (small : ∀ p, p.Prime → p ∣ q → p ≤ p₀)
include gen g p small

theorem exists_hasGens (h : A.Ample Λ H) (t : ∀ j, q • site j ∈ Λ) : ∃ b, HasGens A Λ (q * Q) p₀ G H site (A.Θ Λ H) b := by
  choose u one field int den using fun j => g.translate p (t j) small H h
  obtain ⟨r, B, -⟩ := Torus.exists_basis_Θ h.posDef h.even
  choose N pN den using fun j i => den j _ (B i).2
  choose M pM val using fun i => h.exists_denominator (B i).2
  obtain ⟨c, ⟨pc, -⟩, dN, dM⟩ := ((eventually_dvd one_pos).and <| (eventually_all.2 fun j => eventually_all.2 fun i => eventually_dvd (pN j i)).and <|
    eventually_all.2 fun i => eventually_dvd (pM i)).exists
  let C := B.isUnitSMul (w := fun _ => (c : Qbar)) fun _ => by simpa using pc.ne'
  have e (i) : (C i).1 = c • (B i).1 := by simp only [C, Module.Basis.isUnitSMul_apply, Nat.cast_smul_eq_nsmul]; rfl
  obtain ⟨b, le⟩ := (Real.tendsto_exp_atTop.eventually (eventually_all.2 fun i => eventually_valuesLe h (C i).2)).exists
  refine ⟨b, _, Set.finite_range _, (Submodule.span_range_subtype_eq_top_iff _ fun j => (C j).2).1 C.span_eq, Set.forall_mem_range.2 fun i => ⟨fun a => ?_, le i⟩,
    fun j => ⟨u j, one j, field j, Set.forall_mem_range.2 fun i => ?_, fun P l => ?_⟩⟩
  · obtain ⟨-, k, d⟩ := dM i
    convert (val i a).nsmul k using 1; simp [e, d]; ring
  · obtain ⟨-, k, d⟩ := dN j i
    rw [e, Pi.smul_apply, mul_smul_comm, d, mul_nsmul]; exact nsmul_mem (den j i) k
  · exact (exists_unitAt h (gen P l).1.some (mem_tame (t j) small l)).imp fun E k => ⟨k.1, k.2, int j P l E k.1⟩

theorem exists_small (h : A.Ample Λ H) (t : ∀ j, q • site j ∈ Λ) {ε : ℝ} (pε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ b ≤ ε * k, HasGens A Λ (q * Q) p₀ G (k • H) site (A.Θ Λ (k • H)) b := by
  obtain ⟨b, base⟩ := exists_hasGens gen g p small h (site := fun _ : Unit => 0) (by simp)
  have big (x : ℝ) : ∃ m : ℕ, 0 < m ∧ x ≤ ε / 2 * m := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos pε)).eventually_ge_atTop x)).exists
  obtain ⟨m, pm, l⟩ := big b
  have pos := Nat.mul_pos pm p
  obtain ⟨c, pc, step⟩ := exists_Θ_eq h pos
  obtain ⟨b', start⟩ := exists_hasGens gen g p small ((h.nsmul (pow_pos pos 2)).nsmul pc) t
  obtain ⟨k, -, l'⟩ := big b'
  refine ⟨(c + k) * (m * q) ^ 2, by positivity, b' + k * b, ?_, ?_⟩
  · grw [l, l', ← show k * m ≤ (c + k) * (m * q) ^ 2 from mul_le_mul' le_add_self ((Nat.le_mul_of_pos_right m p).trans (Nat.le_self_pow two_ne_zero _))]
    have := le_mul_of_one_le_right (show 0 ≤ ε * k by positivity) (Nat.one_le_cast.2 pm)
    push_cast; linarith
  rw [mul_smul]; clear l'
  induction k with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero]
  | succ k ih => rw [← add_assoc, step, succ_nsmul, Nat.cast_succ, add_one_mul, ← add_assoc]; exact ih.mul (base.times h fun j => mul_smul m q (site j) ▸ nsmul_mem (t j) m)

end SteinbergForms.Theta.Many
