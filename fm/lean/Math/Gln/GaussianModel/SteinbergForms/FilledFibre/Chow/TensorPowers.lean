import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.SmallCorank
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers
import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorCalculus
import Gln.GaussianModel.MaassForms.RichFields.Hall.BidiagonalBlock

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology Local Local.Lengths
open Lin.Sub (inter mem_inter inter_le le_inter_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped Kronecker
variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {J J' α S : Type} [Finite J] [Finite J'] {T : J → Bop K} {w w' : J → ℝ} {Z : Set Site} {t : ℝ}

def sol (T : J → Bop K) (w : J → ℝ) : K.Mod Unit := inter fun j => (T j).val.submodulePreimage (ball (w j))

theorem sol_le (T : J → Bop K) (w j) : sol T w ≤ (T j).val.submodulePreimage (ball (w j)) := inter_le _ j
theorem le_sol {M} : M ≤ sol T w ↔ ∀ j, (T j).val.act M ≤ ball (w j) := by simp [sol, act_le_iff]
theorem twist_sol (t) (T : J → Bop K) (w) : twist t (sol T w) = sol T (t + w ·) := by simp [sol, ← preact_twist]
theorem sol_anti (T : J → Bop K) (l : ∀ j, w' j ≤ w j) : sol T w ≤ sol T w' := le_sol.2 fun j => (le_sol.1 le_rfl j).trans (by gcongr; exact l j)
theorem lies_sol (h : ∀ j, (T j).On Z) (w) : Lies Z (sol T w) := Class.inter _ fun j => Lies.lies_submodulePreimage (Z := ball (w j)) (by sites) (h j)
@[simp] theorem span_sol (T : J → Bop K) (w) : span (sol T w) = ⊤ := by ext; simp [sol]

theorem move_sol (g : Equiv.Perm Site) (T : J → Bop K) (w) : move g (sol T w) = sol (g • T ·) w := by
  simp [sol, preact_eq_relPreimage, Lin.Sub.relPreimage, ← Hom.map_graph]

theorem mul_preact {I : K.Mod Unit} {b : Bop K} (h : span I = ⊤) (o : Lies Z I) (o' : b.On Zᶜ) : I * b.val.submodulePreimage (ball t) = b.val.submodulePreimage (twist t I) := by
  have : On Zᶜ b.val.graph := o'
  simp only [preact_eq_relPreimage, mul_eq_smul, Lin.Sub.relPreimage]
  rw [smul_map, smul_inf_sub, smul_comap, h]
  congr 2; ext; simp

theorem sol_mul {T' : J' → Bop K} (h : ∀ j, (T j).On Z) (h' : ∀ j, (T' j).On Zᶜ) (w w') :
    sol T w * sol T' w' = sol (fun p : J × J' => T p.1 * T' p.2) fun p => w' p.2 + w p.1 := by
  have o := lies_sol h w
  rw [mul_eq_smul, sol.eq_1 T', inter, smul_finsetInf fun j _ => ⟨Z, o, Lies.lies_submodulePreimage (by sites) (h' j)⟩]
  simp only [← mul_eq_smul, mul_preact (span_sol T w) o (h' _), twist_sol, span_sol]
  ext x; simpa [sol, mem_preact] using forall_comm

variable [SteinbergRankThree.Datum]

theorem ball_le_sol (h : ∀ j, ‖T j‖ ≤ 1) (l : ∀ j, w j ≤ t) : ball t ≤ sol T w :=
  le_sol.2 fun j => (Divisible.act_le (Bop.norm_le_one_iff.1 (h j)) t).trans (by gcongr; simpa using l j)

theorem within_sol (T : J → Bop K) (w) {M : K.Mod Unit} (h : M ≲ ball 0 := by within) : M ≲ sol T w := by
  choose s d using fun j => (T j).exists_divisible
  obtain ⟨t, l⟩ := Finite.exists_le fun j => w j - s j
  exact h.trans ⟨t, le_sol.2 fun j => by rw [twist_ball]; exact ((d j).act_le _).trans (by gcongr; linarith [l j])⟩

theorem act_act_le {M : K.Mod Unit} (a X : J → Bop K) (w) (h : M ≤ sol (fun j => a j * X j) w) (j) : (a j).val.act ((X j).val.act M) ≤ ball (w j) := by
  rw [← act_mul, ← map_mul]; exact le_sol.1 h j


variable [AdicField σ K] {κ : σ → Type} [∀ i, Fintype (κ i)]

theorem act_le_ball_of_vanishing [Finite α] {R : Chart κ} {s : α → ∀ i, Matrix (κ i) (κ i) Cl} {s' : ∀ i, Matrix (κ i) (κ i) Cl} {w : α → ℝ} {M : K.Mod Unit}
    (h : ∀ a, IsInt (s a)) (h' : IsInt s') (m : M ≤ ball 0) (k : ∀ a, (ordOp K R (s a)).val.act M ≤ ball (w a))
    (l : ∀ᶠ i in σ.𝒰, ∀ v, ‖v‖ ≤ 1 → (∀ a, ApproxAnnihilates (s a i) (small (w a) i) v) → ApproxAnnihilates (s' i) (small t i) v) : (ordOp K R s').val.act M ≤ ball t := by
  classical
  have := Fintype.ofFinite α
  choose π o mem n using fun a => exists_scalar σ (w a)
  obtain ⟨𝕜, e⟩ := (eventually_all.2 fun a => eventually_entries (h a)).exists
  have key (i : σ) : ∃ c : α → Matrix (κ i) (κ i) Cl, (∀ a, Entries 𝕜.int (c a)) ∧
      ((∀ v, ‖v‖ ≤ 1 → (∀ a, ApproxAnnihilates (s a i) (small (w a) i) v) → ApproxAnnihilates (s' i) (small t i) v) → (∀ a u v, ‖(s' i * c a) u v‖ ≤ small t i) ∧
        ∀ u v, ‖(s' i - ∑ a, (π a i)⁻¹ • (s' i * c a) * s a i) u v‖ ≤ small t i) := by
    by_cases d : ∀ v, ‖v‖ ≤ 1 → (∀ a, ApproxAnnihilates (s a i) (small (w a) i) v) → ApproxAnnihilates (s' i) (small t i) v
    · obtain ⟨_, ⟨c, x, rfl⟩, y, z⟩ := exists_factor (𝕜 := 𝕜) (a := .of fun (p : α × κ i) v => (π p.1 i)⁻¹ * s p.1 i p.2 v) (π := 1)
        (fun p v => mul_mem (inv_mem (mem ..)) (e p.1 i p.2 v).1) (one_mem _) one_ne_zero fun v l h => d v l fun a u => by
          refine le_trans ?_ (n a i).2.1
          simpa [mulVec, dotProduct, mul_assoc, ← Finset.mul_sum, inv_mul_le_iff₀ (norm_pos_iff.2 (n a i).1)] using h (a, u)
      refine ⟨fun a => c.submatrix id (a, ·), fun a u v => x .., fun _ => ⟨fun a u v => y u (a, v), fun u v => (congrArg _ ?_).trans_le (z u v)⟩⟩
      simp only [Matrix.sub_apply, Matrix.sum_apply, inv_one, one_smul, mul_apply (M := s' i * c), Fintype.sum_prod_type, mul_apply (N := s _ i)]
      congr! 3 with a _ b; simp only [Matrix.smul_apply, smul_eq_mul, of_apply, mul_apply, submatrix_apply, id]; ring
    · exact ⟨0, fun _ => .zero, (absurd · d)⟩
  choose c x y using key
  have a (a) := ordinary (h a); have := ordinary h'; have b (a) := Ordinary.of_int 𝕜 (x · a)
  let u (a) := ordOp K R fun i => (π a i)⁻¹ • (s' i * c i a)
  have p (a) : Divisible (t - w a) (u a).val := Bop.norm_le_iff.1 <| norm_ordOp_le_of_mul R (by positivity) ℓ <| l.mono fun i d u v => by
    rw [Matrix.smul_apply, norm_smul, ← small_eq_pow, ← neg_add_eq_sub, ← Lengths.small_mul, ← mul_assoc]
    exact mul_le_mul (n a i).2.2 ((y i d).1 a u v) (norm_nonneg _) ((norm_nonneg _).trans (n a i).2.2)
  have q : Divisible t (ordOp K R s' - ∑ a, u a * ordOp K R (s a)).val := by
    rw [← Bop.norm_le_iff, Finset.sum_congr rfl fun j _ => (ordOp_mul R (by have := b j; have := o j; fun_prop) (a j)).symm]
    have r (j) : Ordinary fun i => (π j i)⁻¹ • (s' i * c i j) * s j i := by have := a j; have := b j; have := o j; fun_prop
    rw [← ordOp_sum R fun j _ => r j, ← ordOp_sub R this (.sum fun j _ => r j)]
    exact norm_ordOp_le R (by positivity) (l.mono fun i d => small_eq_pow t i ▸ (y i d).2)
  have add (a b : Bop K) (p : a.val.act M ≤ ball t) (q : b.val.act M ≤ ball t) : (a + b).val.act M ≤ ball t := by
    rw [map_add]; exact (act_add_le ..).trans (sup_le p q)
  rw [← sub_add_cancel (ordOp K R s') (∑ a, u a * ordOp K R (s a))]
  refine add _ _ ((act_mono _ m).trans q) (Finset.sum_induction _ (fun a : Bop K => a.val.act M ≤ ball t) add (by simp) fun j _ => ?_)
  rw [map_mul, act_mul]; simpa using (act_mono _ (k j)).trans ((p j).act_le _)

section
variable {l l' m m' n n' : Type} [Fintype n] [Fintype n'] {a : Matrix l n Cl} {b : Matrix m n Cl} {i : σ} {s : ℝ}

def Under (i : σ) (t : ℝ) (a : Matrix l n Cl) (b : Matrix m n Cl) : Prop := ∀ v s, ApproxAnnihilates a (small s i) v → ApproxAnnihilates b (small (s + t) i) v

theorem Under.refl : Under i 0 a a := fun _ _ h => by rwa [add_zero]

theorem Under.kronecker {a' : Matrix l' n' Cl} {b' : Matrix m' n' Cl} (h : Under i t a b) (k : Under i s a' b') : Under i (s + t) (a ⊗ₖ a') (b ⊗ₖ b') :=
  fun _ r d => add_assoc r s t ▸ approxKernel_kronecker_iff_left.2 fun u => h _ _ (approxKernel_kronecker_iff_left.1 (approxKernel_kronecker_iff_right.2 fun u => k _ _ (approxKernel_kronecker_iff_right.1 d u)) u)

variable (𝒜 : Subalgebra Cl (S → Cl)) (B : α → Set S) (y₀ : S)

def Between (i : σ) (M : Option α → Matrix n n Cl) (w : Option α → ℝ) : Prop := ∃ (ρ : Type) (m : S → Matrix ρ n Cl), (∀ u v, (m · u v) ∈ 𝒜) ∧
  Under i (w none) (m y₀) (M none) ∧ ∀ a, ∀ y ∈ B a, Under i (-w (some a)) (M (some a)) (m y)

def Encloses (c : α → ℝ) (c₀ : ℝ) : Prop := ∀ f ∈ 𝒜, ∀ k > (0 : ℝ), (∀ a, ∀ y ∈ B a, ‖f y‖ ≤ (ℓ : ℝ) ^ (c a * k)) → ‖f y₀‖ ≤ (ℓ : ℝ) ^ (c₀ * k)

variable (σ) in
def IsSystem (L : Option α → K.Mod Unit) : Prop :=
  ∃ (J : Type) (_ : Finite J) (κ : σ → Type) (_ : ∀ i, Fintype (κ i)) (R : Chart κ) (M : J → Option α → ∀ i, Matrix (κ i) (κ i) Cl) (X : J → Bop K)
    (w : J → Option α → ℝ), (∀ j a, IsInt (M j a)) ∧ (∀ j, ‖X j‖ ≤ 1) ∧ (∀ j, ∀ᶠ i in σ.𝒰, Between 𝒜 B y₀ i (M j · i) (w j)) ∧
      ∀ a, L a = sol (fun j => ordOp K R (M j a) * X j) (w · a)

end
variable {𝒜 : Subalgebra Cl (S → Cl)} {B : α → Set S} {y₀ : S} {L : Option α → K.Mod Unit} {c : α → ℝ} {c₀ : ℝ}

theorem IsSystem.square (h : IsSystem σ 𝒜 B y₀ L) : ∃ g, (∀ a, Apart (L a) (move g (L a))) ∧ IsSystem σ 𝒜 B y₀ fun a => L a * move g (L a) := by
  obtain ⟨J, _, κ, _, R, M, X, w, int, n, b, e⟩ := h
  choose Z z o using fun j => (X j).exists_on
  obtain ⟨g, d⟩ : ∃ g : Equiv.Perm Site, Disjoint (↑R.sites ∪ ⋃ j, Z j) (g '' (↑R.sites ∪ ⋃ j, Z j)) := by
    have c := R.sites.countable_toSet.union (Set.countable_iUnion z)
    obtain ⟨g, d, -⟩ := Maass.Hall.exists_exchange c c
    exact ⟨g.symm, by simpa only [Set.union_self, Equiv.image_symm_eq_preimage] using d⟩
  replace o (j) := (o j).mono (Set.subset_iUnion Z j)
  generalize ⋃ j, Z j = Z at d o
  have p (a j) : (ordOp K R (M j a) * X j).On (↑R.sites ∪ Z) := by have := o j; sites
  have q (a j) : (g • (ordOp K R (M j a) * X j)).On (↑R.sites ∪ Z)ᶜ := by have := p a j; sites
  refine ⟨g, fun a => by rw [e, move_sol]; exact ⟨_, lies_sol (p a) _, lies_sol (q a) _⟩, J × J, inferInstance, fun i => κ i × κ i, inferInstance,
    R.tens (R.move g) (by sites), fun j a i => M j.1 a i ⊗ₖ M j.2 a i, fun j => X j.1 * g • X j.2, fun j a => w j.2 a + w j.1 a,
    fun j a => isInt_kronecker (int ..) (int ..), fun j => by simpa using norm_mul_le_of_le (n j.1) ((Bop.norm_perm g _).trans_le (n j.2)), fun j => ?_, fun a => ?_⟩
  · filter_upwards [b j.1, b j.2] with i ⟨ρ, m, a, b, c⟩ ⟨ρ', m', a', b', c'⟩
    exact ⟨ρ × ρ', fun y => m y ⊗ₖ m' y, fun u v => mul_mem (a ..) (a' ..), b.kronecker b', fun x y h => neg_add (w j.2 _) _ ▸ (c x y h).kronecker (c' x y h)⟩
  · beta_reduce
    rw [e, move_sol, sol_mul (p a) (q a)]
    congr 1 with j : 1
    rw [ordOp_kronecker _ _ _ (ordinary (int ..)) (ordinary (int ..)), smul_mul', perm_ordOp]
    exact ((o j.1).commute_ordOp (R.move g) (by sites) _).mul_mul_mul_comm ..

variable [Fintype α]

theorem IsSystem.le (h : IsSystem σ 𝒜 B y₀ L) (k : Encloses 𝒜 B y₀ c c₀) : ball 0 ⊓ Finset.univ.inf (fun a => twist (-c a) (L (some a))) ≤ twist (-c₀) (L none) := by
  obtain ⟨J, _, κ, _, R, M, X, w, int, n, b, e⟩ := h
  simp only [e, twist_sol]
  refine le_sol.2 fun j => ?_
  rw [map_mul, act_mul]
  refine act_le_ball_of_vanishing (w := fun a => -c a + w j (some a)) (fun a => int j (some a)) (int ..) ((act_mono _ inf_le_left).trans (Bop.norm_le_one_iff.1 (n j)))
    (fun a => ?_) ((b j).mono fun i ⟨ρ, m, mem, lo, hi⟩ v _ d => lo v _ fun u => ?_)
  · refine act_act_le (fun j => ordOp K R (M j (some a))) X (fun j => -c a + w j (some a)) (inf_le_of_right_le ?_) j
    exact Finset.inf_le_of_le (Finset.mem_univ a) le_rfl
  · simpa [small] using k (fun y => (m y *ᵥ v) u) (by
      convert sum_mem (t := .univ) fun x _ => 𝒜.smul_mem (mem u x) (v x); simp [mulVec, dotProduct, mul_comm]) (σ.N i) (mod_cast σ.N_pos i)
      fun a y h => by simpa [small] using hi a y h v _ (d a) u

theorem IsSystem.mean_le_add (k : ℕ) {m : Option α → ℝ} {v : ℝ} (h : IsSystem σ 𝒜 B y₀ L) (d : ∀ a, Concentrated (ball 0) (L a) (m a) v)
    (e : Encloses 𝒜 B y₀ (fun a => m (some a)) c₀) : m none ≤ c₀ + (Fintype.card α + 1) * √v * (√2 / 2) ^ k := by
  induction k generalizing L m v c₀ with
  | zero =>
    have w (a) := (d a).comm.1; have w' := (d none).comm.2
    have x (a) : ball 0 ≲ twist (-m (some a)) (L (some a)) := by have := w (some a); within
    have a : len (ball c₀) (L none) ≤ Fintype.card α * √v := by
      have := w none
      have y : ball 0 ≲ Finset.univ.inf fun a => twist (-m (some a)) (L (some a)) :=
        Finset.inf_induction (p := (ball 0 ≲ ·)) (by within) (fun _ _ _ _ => by within) fun a _ => x a
      rw [show len (ball c₀) (L none) = len (ball 0) (twist (-c₀) (L none)) by rw [len_twist_right _ (ball 0) (L none)]; simp]
      refine (len_mono_right _ (h.le e)).trans ?_
      rw [inf_comm, len_inf']
      refine (len_finsetInf_le _ _ _ fun a _ => x a).trans ((Finset.sum_le_sum (g := fun _ => √v) fun a _ => ?_).trans (by simp))
      rw [len_twist_right _ _ _ (w _)]; simpa using (d (some a)).twist_len_le
    have b : len (L none) (ball (m none)) ≤ √v := by simpa using (d none).len_twist_le
    obtain l | l := le_total (m none) c₀; · exact l.trans (le_add_of_nonneg_right (by positivity))
    have := w none
    have := len_triangle (ball c₀) (L none) (ball (m none))
    simp only [len_ball_ball l, Nat.card_unique, Nat.cast_one] at this
    linarith
  | succ k ih =>
    obtain ⟨g, a, s⟩ := h.square
    have := ih (m := fun a => m a + m a) (v := v + v) (c₀ := c₀ * 2) s (fun x => by
      have := a x; simpa only [← mul_eq_smul, ball_mul_eq, twist_zero, move_ball] using ((d x).move g).smul (d x)) fun f o k p l => by
        simpa only [mul_assoc] using e f o (2 * k) (by positivity) fun a y h => (l a y h).trans_eq (by congr 1; ring)
    rw [← two_mul v, Real.sqrt_mul two_pos.le] at this
    linear_combination this / 2

theorem IsSystem.len_le (h : IsSystem σ 𝒜 B y₀ L) (lo : ∀ a, ball t ≤ L a) (hi : ∀ a, L a ≤ ball 0) (l : ∀ a, len (ball 0) (L (some a)) ≤ c a)
    (e : Encloses 𝒜 B y₀ c c₀) : len (ball 0) (L none) ≤ c₀ := by
  have d (a) : Concentrated (ball 0) (L a) (len (ball 0) (L a)) (t ^ 2 / 4) := by
    simpa [expMean, ValuedField.vol, len_of_le (hi a)] using concentrated_of_le (M := ball 0) (Y := L a) (a := 0) (b := t) (by simpa using hi a) (by simpa using lo a)
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := √2 / 2) (by positivity) (by linarith [Real.sqrt_two_lt_three_halves])).const_mul
    ((Fintype.card α + 1) * √(t ^ 2 / 4))).const_add c₀
  rw [mul_zero, add_zero] at this
  exact ge_of_tendsto' this fun k => h.mean_le_add k d fun f o k p b => e f o k p fun a y m => (b a y m).trans (by gcongr; exacts [ell_gt.le, l a])

theorem len_sol_le [∀ i, DecidableEq (κ i)] {R : Chart κ} (o : ordOp K R (fun _ => 1) = 1) {M : J → Option α → ∀ i, Matrix (κ i) (κ i) Cl} {X : J → Bop K}
    {w : J → Option α → ℝ} (int : ∀ j a, IsInt (M j a)) (n : ∀ j, ‖X j‖ ≤ 1) (b : ∀ j, ∀ᶠ i in σ.𝒰, Between 𝒜 B y₀ i (M j · i) (w j))
    (e : Encloses 𝒜 B y₀ c c₀) (l : ∀ a, len (ball 0) (sol (fun j => ordOp K R (M j (some a)) * X j) (w · (some a))) ≤ c a) :
    len (ball 0) (sol (fun j => ordOp K R (M j none) * X j) (w · none)) ≤ c₀ := by
  have s : IsSystem σ 𝒜 B y₀ fun a => sol (fun j => ordOp K R (M j a) * X j) (w · a) ⊓ ball 0 :=
    ⟨Option J, inferInstance, κ, inferInstance, R, fun j => j.elim (fun _ _ => 1) M, fun j => j.elim 1 X, fun j => j.elim 0 w,
      Option.forall.2 ⟨fun _ => isInt_one, int⟩, Option.forall.2 ⟨by simp, n⟩, Option.forall.2 ⟨.of_forall fun i => ⟨κ i, fun _ => 1,
        fun _ _ => 𝒜.algebraMap_mem _, .refl, fun _ _ _ => by simpa using Under.refl⟩, b⟩, fun a => by ext; simp [sol, Option.forall, ordOp_eq_one.1 o, mem_preact, and_comm]⟩
  obtain ⟨t, h⟩ := Finite.exists_le (Function.uncurry w)
  simpa using s.len_le (t := max t 0) (fun a => le_inf (ball_le_sol (fun j => by simpa using norm_mul_le_of_le (norm_op (K := K) (R := R) (int j a)) (n j))
    fun j => le_max_of_le_left (h (j, a))) (by gcongr; simp)) (fun _ => inf_le_right) (by simpa using l) e

end SteinbergForms.Filling.Chow
