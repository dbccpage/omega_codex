import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.Algebra
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.ModerateSequences
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.Motive

noncomputable section
namespace ShtukaTheory.Abelian.Twist
open Matrix Polynomial Filter Gauge IsLocalRing
open scoped Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false

variable {ι κ δ K L E : Type} [Fintype ι] [Fintype κ] [Fintype δ] [DecidableEq ι] [DecidableEq κ] [DecidableEq δ]
  [NormedField K] [NormedField L] [NormedAlgebra K L] [Ring E] [Algebra K E] [FiniteDimensional K E] {G : Gauge}

instance : Algebra K (G.Loc L) := ((germ.comp (G.const L)).comp (algebraMap K L)).toAlgebra
instance : IsScalarTower K L (G.Loc L) := .of_algebraMap_eq fun _ => rfl

variable (L) in
def inc : G.Seq K →+* G.Seq L where
  toFun x := ((mod_ev x).mono (f := fun n => algebraMap K L (ev n x)) (by simp)).seq
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem ev_inc (x : G.Seq K) (n) : ev n (inc L x) = algebraMap K L (ev n x) := rfl

variable (G K L) in
theorem exists_inc : ∃ j : G.Fld K →+* G.Fld L, ∀ x, j (cls x) = cls (inc L x) :=
  ⟨cls.liftOfSurjective cls_surjective ⟨cls.comp (inc L), fun _ h => cls_eq_zero.2 ((cls_eq_zero.1 h).mono (by simp))⟩,
    RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩

theorem ext_ev {A B : Matrix ι κ (G.Seq K)} (h : ∀ n, A.map (ev n) = B.map (ev n)) : A = B := by
  ext a b n; exact congrFun₂ (h n) a b

theorem map_aeval {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (u : Matrix ι ι R) (P : R[X]) :
    (aeval u P).map f = aeval (u.map f) (P.map f) :=
  map_aeval_eq_aeval_map (φ := f) (ψ := f.mapMatrix) (by ext c x y; by_cases k : x = y <;> simp [algebraMap_matrix_apply, k]) P u

theorem map_surjective {R R' : Type} {f : R → R'} (h : Function.Surjective f) (w : Matrix ι κ R') :
    ∃ z : Matrix ι κ R, z.map f = w := ⟨w.map (Function.surjInv h), by ext; exact Function.surjInv_eq _ _⟩

theorem Gauge.Mod.matMul {A B : ℕ → Matrix ι ι K} (a : G.Mod A) (b : G.Mod B) : G.Mod fun n => A n * B n := by
  obtain ⟨X, a⟩ := a.matrix
  obtain ⟨Y, b⟩ := b.matrix
  simpa only [Matrix.map_mul, a, b] using mod_matrix (X * Y)

theorem apply_eq_sum (l : Matrix δ δ K →ₗ[K] K) (A : Matrix δ δ K) : l A = ∑ x : δ × δ, l (single x.1 x.2 1) * A x.1 x.2 := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [Fintype.sum_prod_type, map_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm, ← smul_eq_mul, ← l.map_smul]; simp

variable (val : E →ₐ[K] Matrix δ δ K)

structure Approx (φ : E →ₗ[K] Matrix ι ι K) (Γ : Set (E × Matrix ι ι K)) (B η : ℝ) : Prop where
  pos : 0 < η
  bounded (a) : ‖φ a‖ ≤ B * ‖val a‖
  faithful (a) : ‖val a‖ ≤ B * ‖φ a‖
  one : ‖φ 1 - 1‖ ≤ η
  mul (a b) : ‖φ (a * b) - φ a * φ b‖ ≤ η * ‖val a‖ * ‖val b‖
  size : ∀ x ∈ Γ, ‖val x.1‖ ≤ B ∧ ‖x.2‖ ≤ B
  conj (a) : ∀ x ∈ Γ, ‖x.2 * φ (a * x.1) - φ (x.1 * a) * x.2‖ ≤ η * ‖val (a * x.1)‖
  lift (u ε) : 0 < ε → η * ‖u‖ ≤ ε → (∀ a, ‖u * φ a - φ a * u‖ ≤ ε * ‖val a‖) →
    ∃ w, (∀ x ∈ Γ, Commute x.2 w) ∧ ‖w - u‖ ≤ ε * B

variable {val} (inj : Function.Injective val)
include inj

theorem coord_le (l : E →ₗ[K] K) : ∃ C ≥ 0, ∀ a, ‖l a‖ ≤ C * ‖val a‖ := by
  obtain ⟨l, rfl⟩ := LinearMap.dualMap_surjective_of_injective (f := val.toLinearMap) inj l
  refine ⟨∑ x : δ × δ, ‖l (single x.1 x.2 1)‖, by positivity, fun a => ?_⟩
  rw [LinearMap.dualMap_apply, apply_eq_sum, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun _ _ => norm_mul_le_of_le le_rfl (norm_entry_le_entrywise_sup_norm _)

variable {φ : ℕ → E →ₗ[K] Matrix ι ι K} {Γ : ℕ → Set (E × Matrix ι ι K)} {B η : ℕ → ℝ} (mB : G.Mod B) (sη : G.Small η)
  (h : ∀ n, Approx val (φ n) (Γ n) (B n) (η n))
include mB h

section
variable {P : E → Matrix ι ι (G.Seq K)} (hP : ∀ a n, (P a).map (ev n) = φ n a)
include hP

theorem independent {Λ : Type} [Field Λ] (j : G.Fld K →+* Λ) :
    LinearIndependent Λ fun k => ((P (Module.finBasis K E k)).map cls).map j := by
  generalize Module.finBasis K E = b
  let := j.toAlgebra
  refine Fintype.linearIndependent_iff.2 fun z e k => (Module.forall_dual_apply_eq_zero_iff (G.Fld K) _).1 fun l => ?_
  choose c hc using fun k => cls_surjective (l (z k))
  have : (∑ k, c k • P (b k)).map cls = (0 : Matrix ι ι (G.Seq K)).map cls := by
    ext x y
    have m (c : G.Fld K) (z : Λ) : l (z * j c) = l z * c := by rw [mul_comm, mul_comm (l z)]; exact l.map_smul c z
    simpa [Matrix.sum_apply, m, hc] using congrArg l (congrFun₂ e x y)
  have s : G.Small fun n => φ n (∑ k, ev n (c k) • b k) := (cls_matrix.1 this).mono fun n => le_of_eq <| congrArg _ <| by
    simp only [map_sum, map_smul]
    ext; simp [Matrix.sum_apply, ← hP]
  obtain ⟨C, nn, le⟩ := coord_le inj (b.coord k)
  rw [← hc, cls_eq_zero]
  refine ((s.norm.mul mB).mul (G.mod_const C)).le fun n => ?_
  have := (le (∑ k, ev n (c k) • b k)).trans (mul_le_mul_of_nonneg_left ((h n).faithful _) nn)
  rw [b.coord_apply, b.repr_sum_self] at this
  linarith

include sη in
theorem exists_commute {u₀ : Matrix ι ι (G.Fld K)} (c : ∀ a, (P a).map cls * u₀ = u₀ * (P a).map cls) :
    ∃ w : Matrix ι ι (G.Seq K), w.map cls = u₀ ∧ ∀ n, ∀ x ∈ Γ n, Commute x.2 (w.map (ev n)) := by
  obtain ⟨u, rfl⟩ := map_surjective cls_surjective u₀
  let b := Module.finBasis K E
  choose C nn le using fun k => coord_le inj (b.coord k)
  let D (n) (a) := u.map (ev n) * φ n a - φ n a * u.map (ev n)
  have s (a) : G.Small (D · a) := by
    simpa only [Matrix.map_mul, hP] using (cls_matrix (A := u * P a) (B := P a * u)).1 (by simp only [Matrix.map_mul, c])
  let ε (n) := η n + η n * ‖u.map (ev n)‖ + ∑ k, ‖D n (b k)‖ * C k
  have sε : G.Small ε := (sη.add (sη.mul (mod_matrix u).norm)).add (.sum fun k => (s _).norm.mul (G.mod_const _))
  choose w hw l using fun n =>
    have a := (h n).pos
    have a' : 0 ≤ η n * ‖u.map (ev n)‖ := by positivity
    have a'' : 0 ≤ ∑ k, ‖D n (b k)‖ * C k := Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (nn k)
    (h n).lift (u.map (ev n)) (ε n) (by dsimp only [ε]; linarith) (by dsimp only [ε]; linarith) fun x => by
      have e : D n x = ∑ k, b.coord k x • D n (b k) := by
        conv_lhs => rw [← b.sum_repr x]
        simp only [D, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_sub, Finset.sum_sub_distrib, b.coord_apply,
          Matrix.mul_smul, Matrix.smul_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (show ∑ k, ‖D n (b k)‖ * C k ≤ ε n by dsimp only [ε]; linarith)
        (norm_nonneg _))
      change ‖D n x‖ ≤ _
      rw [e, Finset.sum_mul]
      exact norm_sum_le_of_le _ fun k _ => by rw [norm_smul, mul_comm, mul_assoc]; gcongr; exact le k x
  have sm := (sε.mul mB).le l
  have md : G.Mod fun n => w n - u.map (ev n) := ⟨0, by simpa only [pow_zero, inv_one] using sm 0⟩
  obtain ⟨W, hW⟩ := (md.add (mod_matrix u)).matrix
  simp only [sub_add_cancel] at hW
  exact ⟨W, cls_matrix.2 (by simpa only [hW] using sm), by simpa only [hW] using hw⟩

end

include sη in
theorem exists_near [IsAlgClosed L] (α : E →ₐ[K] Matrix κ κ L) (span : Submodule.span L (Set.range α) = ⊤)
    (occurs : ∀ φ : E →ₐ[K] Matrix ι ι (G.Fld L), LinearIndependent (G.Fld L) (fun k => φ (Module.finBasis K E k)) →
      ∃ i q, ∀ x, Summand (φ x) ((α x).map (algebraMap L (G.Fld L))) i q) :
    ∃ (i : ℕ → Matrix ι κ L) (q : ℕ → Matrix κ ι L),
      (∀ᶠ n in hyperfilter ℕ, q n * i n = 1 ∧ ∀ x ∈ Γ n, Commute (x.2.map (algebraMap K L)) (i n * q n)) ∧
      ∀ x : ℕ → E × Matrix ι ι K, (∀ n, x n ∈ Γ n) →
        G.Small fun n => defect (α (x n).1) (q n * (x n).2.map (algebraMap K L) * i n) := by
  choose P hP using fun a => ((mB.mul (G.mod_const _)).le fun n => (h n).bounded a).matrix
  have hP' (a n x y) : ev n (P a x y) = φ n a x y := congrFun₂ (hP a n) x y
  obtain ⟨j, hj⟩ := exists_inc K L G
  have alg (c : K) : algebraMap K (G.Fld L) c = j (cls (G.const K c)) := by rw [hj]; rfl
  let Φ : E →ₐ[K] Matrix ι ι (G.Fld L) := .ofLinearMap
    { toFun a := ((P a).map cls).map j
      map_add' a b := by rw [show P (a + b) = P a + P b by ext; simp [hP']]; ext; simp
      map_smul' c a := by
        rw [show P (c • a) = G.const K c • P a by ext; simp [hP']]
        ext; rw [Matrix.smul_apply, RingHom.id_apply, Algebra.smul_def c, alg]; simp }
    (by
      have : (P 1).map cls = (1 : Matrix ι ι (G.Seq K)).map cls := cls_matrix.2 (sη.le fun n => by simpa [hP] using (h n).one)
      simp [this, -Matrix.map_map])
    fun a b => by
      have : (P (a * b)).map cls = (P a * P b).map cls := cls_matrix.2
        (((sη.mul (G.mod_const ‖val a‖)).mul (G.mod_const ‖val b‖)).le fun n => by
          simpa only [Matrix.map_mul, hP] using (h n).mul a b)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, this, Matrix.map_mul]
  have hΦ (a) : Φ a = ((P a).map cls).map j := rfl
  obtain ⟨i₀, q₀, s⟩ := occurs Φ (independent inj mB h hP j)
  clear_value Φ
  obtain ⟨u, hu, cu⟩ : ∃ u : Matrix ι ι (G.Seq L), u.map cls = i₀ * q₀ ∧
      ∀ n, ∀ x ∈ Γ n, Commute (x.2.map (algebraMap K L)) (u.map (ev n)) := by
    obtain ⟨A, t, c, w, e, k⟩ := exists_components j (i₀ * q₀)
    choose W hW cW using fun a => exists_commute inj mB sη h hP (u₀ := w a) fun x => k _ _ (hΦ x ▸ (s x).commute.eq) a
    choose z hz using fun a => cls_surjective (c a)
    refine ⟨∑ a ∈ t, z a • (W a).map (inc L), by rw [e]; ext; simp [Matrix.sum_apply, hz, ← hW, hj], fun n x m => ?_⟩
    rw [show (∑ a ∈ t, z a • (W a).map (inc L)).map (ev n) = ∑ a ∈ t, ev n (z a) • ((W a).map (ev n)).map (algebraMap K L) by
      ext; simp [Matrix.sum_apply]]
    exact .sum_right _ _ _ fun a _ => ((cW a n x m).map (algebraMap K L).mapMatrix).smul_right _
  obtain ⟨i, q, hi, hq, o, Q, e⟩ := exists_lift Gauge.splits (u := u.map germ) (s 1).one hu
  obtain ⟨i, rfl⟩ := map_surjective germ_surjective i
  obtain ⟨q, rfl⟩ := map_surjective germ_surjective q
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective _ germ_surjective Q
  refine ⟨fun n => i.map (ev n), fun n => q.map (ev n), ?_, fun x m => ?_⟩
  · rw [← Matrix.map_mul, ← map_aeval, germ_matrix] at e
    rw [← Matrix.map_mul, ← Matrix.map_one germ (map_zero _) (map_one _), germ_matrix] at o
    filter_upwards [o, e] with n o e
    rw [Matrix.map_mul, map_aeval] at e
    exact ⟨by simpa using o, fun x m => e ▸
      Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton _ _) (cu n x m)⟩
  replace hi : i.map cls = i₀ := hi
  replace hq : q.map cls = q₀ := hq
  have seq (a : ℕ → E) (md : G.Mod fun n => val (a n)) : ∃ (X : Matrix ι ι (G.Seq K)) (Y : Matrix κ κ (G.Seq L)),
      (∀ n, X.map (ev n) = φ n (a n)) ∧ (∀ n, Y.map (ev n) = α (a n)) ∧ Summand ((X.map cls).map j) (Y.map cls) i₀ q₀ := by
    let b := Module.finBasis K E
    choose C _ le using fun k => coord_le inj (b.coord k)
    let c (k) := (((G.mod_const (C k)).mul md.norm).le fun n => le k (a n)).seq
    have e (n) : a n = ∑ k, ev n (c k) • b k := (b.sum_repr _).symm
    clear_value c
    refine ⟨∑ k, c k • P (b k), ∑ k, inc L (c k) • (α (b k)).map (G.const L), fun n => ?_, fun n => ?_, ?_⟩
    · ext; simp [e n, Matrix.sum_apply, hP']
    · ext; simp [e n, Matrix.sum_apply, ← Algebra.smul_def]
    · convert Summand.sum (s 1).one .univ fun k => (s (b k)).smul (j (cls (c k))) using 1
      · ext; simp [Matrix.sum_apply, hΦ]
      · ext; simp [Matrix.sum_apply, hj, show ∀ z, algebraMap L (G.Fld L) z = cls (G.const L z) from fun _ => rfl]
  have mg := mB.le fun n => ((h n).size _ (m n)).1
  obtain ⟨T, hT⟩ := (mB.le fun n => ((h n).size _ (m n)).2).matrix
  obtain ⟨-, A, -, hA, -⟩ := seq _ mg
  suffices cls (defect A (q * T.map (inc L) * i)) = 0 by
    simpa only [map_defect, Matrix.map_mul, hA, ← hT,
      show ∀ n, (T.map (inc L)).map (ev n) = (T.map (ev n)).map (algebraMap K L) from fun _ => rfl] using cls_eq_zero.1 this
  rw [map_defect, Matrix.map_mul, Matrix.map_mul, hi, hq, show (T.map (inc L)).map cls = (T.map cls).map j by ext; simp [hj]]
  have key (z : Matrix κ κ L) : q₀ * (T.map cls).map j * i₀ * (Algebra.ofId L (G.Fld L)).mapMatrix z * A.map cls =
      A.map cls * (Algebra.ofId L (G.Fld L)).mapMatrix z * (q₀ * (T.map cls).map j * i₀) := by
    have mem : z ∈ Submodule.span L (Set.range α) := span ▸ trivial
    induction mem using Submodule.span_induction with
    | zero => simp only [map_zero, mul_zero, zero_mul]
    | add x y _ _ a b => simp only [map_add, mul_add, add_mul, a, b]
    | smul c y _ a => simp only [map_smul, mul_smul_comm, smul_mul_assoc, a]
    | mem z k =>
      obtain ⟨a, rfl⟩ := k
      have m₁ : G.Mod fun n => val (a * (x n).1) := by simpa only [map_mul] using (G.mod_const (val a)).matMul mg
      obtain ⟨X, Y, hX, hY, s₁⟩ := seq _ m₁
      obtain ⟨X', Y', hX', hY', s₂⟩ := seq (fun n => (x n).1 * a) (by simpa only [map_mul] using mg.matMul (G.mod_const (val a)))
      have cst (n) : ((α a).map (G.const L)).map (ev n) = α a := rfl
      obtain rfl : Y = (α a).map (G.const L) * A := ext_ev fun n => by rw [hY, Matrix.map_mul, hA, cst, map_mul]
      obtain rfl : Y' = A * (α a).map (G.const L) := ext_ev fun n => by rw [hY', Matrix.map_mul, hA, cst, map_mul]
      have : (T * X).map cls = (X' * T).map cls := cls_matrix.2 ((sη.mul m₁.norm).le fun n => by
        simpa only [Matrix.map_mul, hT, hX, hX'] using (h n).conj a _ (m n))
      have := congrArg (q₀ * ·.map j * i₀) this
      simp only [Matrix.map_mul, Matrix.mul_assoc] at this
      rw [s₁.incl, ← Matrix.mul_assoc q₀ ((X'.map cls).map j), s₂.proj] at this
      simpa only [Matrix.map_mul, Matrix.mul_assoc,
        show ((α a).map (G.const L)).map cls = (Algebra.ofId L (G.Fld L)).mapMatrix (α a) from rfl] using this
  refine defect_eq_zero fun a b => ?_
  rw [show single a b 1 = (Algebra.ofId L (G.Fld L)).mapMatrix (single a b 1) by ext; simp [single, apply_ite]]
  exact key _

end ShtukaTheory.Abelian.Twist
