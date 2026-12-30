import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Ample
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Place
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Main

noncomputable section

namespace SteinbergForms.Abelian
open MvPowerSeries Module Torus

namespace QPlace
variable (P : QPlace) {x y : Qbar}

theorem exists_complex_valuationSubring : ∃ O : ValuationSubring ℂ, (O.valuation.comap toC).IsEquiv P.v := by
  obtain ⟨O, m, l⟩ := IsLocalRing.exists_factor_valuationRing (toC.comp P.v.valuationSubring.subtype)
  refine ⟨O, Valuation.isEquiv_iff_val_le_one.2 fun {x} => ⟨fun h => not_lt.1 fun n => ?_, fun h => (O.valuation_le_one_iff _).2 (m ⟨x, h⟩)⟩⟩
  have z : x ≠ 0 := by rintro rfl; simp at n
  replace n := (P.v.one_lt_val_iff z).1 n
  exact (P.v.mem_maximalIdeal_iff _ (a := ⟨_, n.le⟩)).2 n (l.1 _ (.of_mul_eq_one ⟨_, O.mem_of_valuation_le_one _ h⟩ (Subtype.ext (by simp [z]))))

@[irreducible] def cx : ValuationSubring ℂ := P.exists_complex_valuationSubring.choose

theorem isEquiv_complexValuation : (P.cx.valuation.comap toC).IsEquiv P.v := by rw [cx]; exact P.exists_complex_valuationSubring.choose_spec
theorem complexValuation_le_iff : P.cx.valuation (toC x) ≤ P.cx.valuation (toC y) ↔ P.v x ≤ P.v y := P.isEquiv_complexValuation x y
theorem complexValuation_toC_eq_one_iff : P.cx.valuation (toC x) = 1 ↔ P.v x = 1 := P.isEquiv_complexValuation.eq_one_iff_eq_one
theorem complexValuation_toC_lt_one_iff : P.cx.valuation (toC x) < 1 ↔ P.v x < 1 := P.isEquiv_complexValuation.lt_one_iff_lt_one
theorem mem_complexValuationSubring_iff : toC x ∈ P.cx ↔ P.v x ≤ 1 := (P.cx.valuation_le_one_iff _).symm.trans P.isEquiv_complexValuation.le_one_iff_le_one
theorem complexValuation_natCast_eq_one_iff {k : ℕ} : P.cx.valuation k = 1 ↔ k.Coprime P.p := by rw [← map_natCast toC, complexValuation_toC_eq_one_iff, v_natCast_eq]

end QPlace

namespace Reduction

theorem basis_of_dual {K S : Type} [Field K] [AddCommGroup S] [Module K S] {r : ℕ} (φ : S →ₗ[K] Fin r → K) {b : Fin r → S} (h : ∀ i, φ (b i) = Pi.single i 1)
    (inj : Function.Surjective φ → Function.Injective φ) : ∃ B : Basis (Fin r) K S, B = b ∧ ∀ s i, B.repr s i = φ s i := by
  have s : Function.Surjective φ := fun c => ⟨∑ i, c i • b i, by ext; simp [h, Pi.single_apply]⟩
  exact ⟨.ofEquivFun (.ofBijective φ ⟨inj s, s⟩), funext fun i => by simpa [LinearEquiv.symm_apply_eq] using! (h i).symm, fun _ _ => rfl⟩

theorem exists_dual_integral {K S X Γ : Type} [Field K] [AddCommGroup S] [Module K S] [FiniteDimensional K S] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (e : X → Dual K S) (h : ∀ s ≠ 0, ∃ x, e x s ≠ 0 ∧ ∀ y, w (e y s) ≤ w (e x s)) :
    ∃ (r : ℕ) (b : Basis (Fin r) K S) (a : Fin r → X), (∀ s i, b.repr s i = e (a i) s) ∧ ∀ i x, w (e x (b i)) ≤ 1 := by
  let Q (r) := ∃ (b : Fin r → S) (a : Fin r → X), (∀ i j, e (a j) (b i) = if j = i then 1 else 0) ∧ ∀ i x, w (e x (b i)) ≤ 1
  obtain ⟨r, q, n⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := (¬Q ·)) (not_not.2 ⟨![], ![], by simp⟩) ⟨finrank K S + 1, fun ⟨b, a, d, _⟩ => by
    simpa using (LinearIndependent.of_pairwise_dual_eq_zero_one b (e ∘ a) (fun i j n => by simp [d, n]) (by simp [d])).fintype_card_le_finrank⟩
  obtain ⟨b, a, d, int⟩ := not_not.1 q
  obtain ⟨B, rfl, k⟩ := basis_of_dual (.pi (e ∘ a)) (b := b) (fun i => by ext; simp [d, Pi.single_apply]) fun _ => (injective_iff_map_eq_zero _).2 fun s z => by
    refine not_not.1 fun ne => n ?_
    obtain ⟨x, x0, max⟩ := h s ne
    replace z (i) : e (a i) s = 0 := congrFun z i
    have le (y) : w (e y ((e x s)⁻¹ • s)) ≤ 1 := by simpa using inv_mul_le_one_of_le₀ (max y) zero_le
    refine ⟨Fin.cons ((e x s)⁻¹ • s) fun i => b i - e x (b i) • (e x s)⁻¹ • s, Fin.cons x a, by simp [Fin.forall_fin_succ, z, d, x0, (Fin.succ_ne_zero _).symm],
      Fin.cases le fun i y => ?_⟩
    rw [Fin.cons_succ, map_sub, map_smul]
    exact w.map_sub_le (int i y) ((map_mul w ..).trans_le (mul_le_one' (int i x) (le y)))
  exact ⟨r, B, a, k, int⟩

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {H : Matrix ι ι ℂ} {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {f : Fn ι}
  {F : V → MvPowerSeries ι Qbar}

theorem _root_.SteinbergForms.Abelian.Torus.HasJet.val_eq (j : A.HasJet H f F) (a) : val A H f a = toC (constantCoeff (F a)) := by rw [j.value, val_apply, tr]

theorem good_top (A : Torus V ι) : Good A 2 (⊤ : ValuationSubring ℂ) := by
  refine ⟨Nat.prime_two, trivial, fun {Λ} _ {H} am => ?_, fun {H} p => ?_⟩
  · have := finite_theta am.1 am.even
    obtain ⟨r, b, a, e, -⟩ := exists_dual_integral (1 : Valuation ℂ NNReal) (fun a : powAddr 2 Λ => .proj a.1 ∘ₗ val A H ∘ₗ (A.theta Λ H).subtype) fun f n =>
      let ⟨a, m, z⟩ := (Sec.of am f.2).exists_ne (by simpa) Nat.prime_two Λ
      ⟨⟨a, m⟩, z, fun _ => (Valuation.one_apply_le_one _).trans (Valuation.one_apply_of_ne_zero z).ge⟩
    exact ⟨r, b, a, e, fun _ _ _ => trivial⟩
  obtain ⟨L, _⟩ := exists_lattice A
  obtain ⟨Λ, -, l, am⟩ := p.2.exists_lattice p.1 L
  refine ⟨Λ, l, fun y _ => ?_⟩
  obtain ⟨f, m, n⟩ := exists_theta_ne p.1 am.even (A.emb y)
  exact ⟨(val A H f y)⁻¹ • f, Submodule.smul_mem _ _ m, by simp [val_eq_zero, n], fun _ _ => trivial⟩

variable (ι) in
def dominated (B : ∀ O : ValuationSubring ℂ, V → O.ValueGroup) : Submodule Qbar (V → MvPowerSeries ι Qbar) where
  carrier := {F | ∃ N : ℕ, 0 < N ∧ ∀ O a, O.valuation (N * toC (constantCoeff (F a))) ≤ B O a}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨M, p, x⟩ ⟨N, r, y⟩ => ⟨M * N, by positivity, fun O a => by
    convert O.valuation.map_add_le ((map_mul _ ..).trans_le (mul_le_of_le_one_of_le (O.valuation_le_one N) (x O a)))
      ((map_mul _ ..).trans_le (mul_le_of_le_one_of_le (O.valuation_le_one M) (y O a))) using 2
    simp; ring⟩
  smul_mem' := fun c F ⟨M, p, x⟩ => let ⟨N, r, i⟩ := exists_denom c; ⟨M * N, by positivity, fun O a => by
    convert (map_mul _ ..).trans_le (mul_le_of_le_one_of_le ((Valuation.integer.integers O.valuation).mem_of_integral (map_isIntegral_int toC i).tower_top) (x O a)) using 2
    simp; ring⟩

omit [AddCommGroup V] [Module ℚ V] [Fintype ι] in
theorem dominated_mul (B B' : ∀ O : ValuationSubring ℂ, V → O.ValueGroup) : dominated ι B * dominated ι B' ≤ dominated ι (B * B') :=
  Submodule.mul_le.2 fun F ⟨M, p, x⟩ G ⟨N, r, y⟩ => ⟨M * N, by positivity, fun O a => le_trans (by simp [mul_mul_mul_comm]) (mul_le_mul' (x O a) (y O a))⟩

variable [A.Algebraic]

theorem exists_bounds (am : A.Ample Λ H) {r : ℕ} (b : Basis (Fin r) Qbar (A.Θ Λ H)) : A.Θ Λ H ≤ dominated ι 1 ∧
    ∃ N : ℕ, 0 < N ∧ ∀ (O : ValuationSubring ℂ) a, ∃ i, O.valuation N ≤ O.valuation (toC (constantCoeff ((b i).1 a))) := by
  let M (O : ValuationSubring ℂ) (a) := Finset.univ.sup fun i => O.valuation (toC (constantCoeff ((b i).1 a)))
  have base : A.Θ Λ H ≤ dominated ι M := fun F m => by
    rw [show F = _ from congrArg Subtype.val (b.sum_repr ⟨F, m⟩).symm, Submodule.coe_sum]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ ⟨1, one_pos, fun O a => by
      rw [Nat.cast_one, one_mul]; exact Finset.le_sup (f := fun i => O.valuation (toC (constantCoeff ((b i).1 a)))) (Finset.mem_univ i)⟩
  have pos (O a) : 0 < M O a := by
    obtain ⟨F, m, n⟩ := exists_Θ_unit am.1 am.even {a}
    obtain ⟨N, p, l⟩ := base m
    exact lt_of_lt_of_le (by simp [zero_lt_iff, p.ne', n]) (l O a)
  have top (O a) : ∃ i, M O a = O.valuation (toC (constantCoeff ((b i).1 a))) :=
    let ⟨i, m, _⟩ := Finset.lt_sup_iff.1 (pos O a); (Finset.exists_mem_eq_sup _ ⟨i, m⟩ _).imp fun _ => And.right
  have pow {n : ℕ} (p : 0 < n) : A.Θ Λ (n • H) ≤ dominated ι (M ^ n) := by
    induction n, p using Nat.le_induction with
    | base => simpa
    | succ n p ih =>
      grw [pow_succ', ← dominated_mul, ← ih, ← base]
      obtain _ | _ | n := n
      · omega
      · rw [zero_add, one_nsmul, am.Θ_sq]
      rw [am.Θ_mul (am.nsmul p) (by rw [succ_nsmul, add_sub_cancel_right]; exact (am.nsmul n.succ_pos).1), succ_nsmul']
  have common {F : Fin r → V → MvPowerSeries ι Qbar} {B} (h : ∀ i, F i ∈ dominated ι B) :
      ∃ N : ℕ, 0 < N ∧ ∀ i O a, O.valuation N * O.valuation (toC (constantCoeff (F i a))) ≤ B O a := by
    choose N p l using h
    refine ⟨∏ i, N i, Finset.prod_pos fun i _ => p i, fun i O a => le_trans ?_ (l i O a)⟩
    rw [Fintype.prod_eq_mul_prod_compl i, Nat.cast_mul, map_mul, map_mul]
    exact mul_le_mul' (mul_le_of_le_one_right' (O.valuation_le_one (_ : ℕ))) le_rfl
  let D := Hom.scalar A 2
  have cls : D.cls H = 4 • H := by classical simp [D, Hom.cls, Matrix.map_smul', smul_smul, -nsmul_eq_mul, map_ofNat]; module
  have lat : ∀ a ∈ Λ, D.map a ∈ Λ := fun a m => by simpa [D, two_smul] using add_mem m m
  have two (F a) : constantCoeff (D.pull F a) = constantCoeff (F (2 • a)) := by simp [Hom.pull_apply, D, two_smul]
  obtain ⟨N, N0, up⟩ := common fun i => pow four_pos (cls ▸ D.pull_mem_Θ lat (b i).2)
  obtain ⟨L, L0, down⟩ : ∃ L : ℕ, 0 < L ∧ ∀ O a, O.valuation L * M O a ^ 4 ≤ M O (2 • a) := by
    have G := good_top A
    obtain ⟨c, h⟩ := G.succ_le (H := D.cls H) (cls ▸ am.nsmul four_pos) (Submodule.map_le_iff_le_comap.2 fun _ => along_mem D.emb_map lat) ((G.basePointFree_integralSections am).along D.emb_map)
    have le : A.Θ Λ ((c + 1 + 1) • D.cls H) ≤ dominated ι (M ^ (4 * (c + 1)) * fun O a => M O (2 • a)) := fun F m => by
      obtain ⟨f, m, j⟩ := exists_hasJet m
      refine j.mem_of_span (Submodule.mul_induction_on (h (c + 1) c.le_succ ⟨m, fun _ => trivial⟩) ?_ fun _ _ => add_mem)
      rintro g ⟨i, -⟩ _ ⟨k, ⟨l, -⟩, rfl⟩
      have a : A.Ample Λ ((c + 1) • D.cls H) := cls ▸ (am.nsmul four_pos).nsmul c.succ_pos
      refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul (theta_le_span_jet a.1 a.even i)
        (Submodule.apply_mem_span_image_of_mem_span (along (D.mat.map toC)).toLinearMap (theta_le_span_jet am.1 am.even l))))
      rintro _ ⟨g, ⟨G, i, x⟩, _, ⟨k, ⟨K, l, y⟩, rfl⟩, rfl⟩
      rw [cls, ← mul_nsmul] at i
      exact ⟨_, dominated_mul _ _ (Submodule.mul_mem_mul (pow (by omega) i) ((base l).imp fun _ h => ⟨h.1, fun O a => two K a ▸ h.2 O _⟩)),
        succ_nsmul (D.cls H) _ ▸ x.mul (y.pull D)⟩
    have mem (i) {n : ℕ} (p : 0 < n) : (b i).1 ^ n ∈ A.Θ Λ (n • H) := by
      induction n, p using Nat.le_induction with
      | base => simp
      | succ n _ ih => rw [pow_succ, succ_nsmul]; exact mul_mem_Θ ih (b i).2
    rw [cls, ← mul_nsmul] at le
    refine (common fun i => le (mem i (by omega))).imp fun L h => ⟨h.1, fun O a => le_of_mul_le_mul_left ?_ (pow_pos (pos O a) (4 * (c + 1)))⟩
    obtain ⟨i, e⟩ := top O a
    simpa only [Pi.pow_apply, Pi.mul_apply, map_pow, ← e, mul_add_one 4 (c + 1), pow_add, map_mul, mul_left_comm] using h.2 i O a
  have fin (O a) : (M O '' (ℤ ∙ a)).Finite := finite_image (Λ := Λ) (Submodule.fg_span_singleton a) fun l m x => Finset.sup_congr rfl fun i _ => by
    obtain ⟨f, k, j⟩ := exists_hasJet (b i).2
    simpa only [j.val_eq] using (Signs.of k).periodic (.of am) O l m x
  have self (O a) : M O a ∈ M O '' (ℤ ∙ a) := ⟨a, Submodule.mem_span_singleton_self a, rfl⟩
  refine ⟨fun F m => let ⟨K, p, l⟩ := base m; ⟨L * K, by positivity, fun O a => ?_⟩, N, N0, fun O a => (top O a).imp fun i e => ?_⟩
  · obtain ⟨_, ⟨x, m, rfl⟩, max⟩ := Set.exists_max_image _ id (fin O a) ⟨_, self O a⟩
    rw [Nat.cast_mul, mul_assoc, map_mul]
    refine (mul_le_mul' le_rfl ((l O a).trans (max _ (self O a)))).trans ((le_total (M O x) 1).elim (mul_le_one' (O.valuation_le_one L)) fun big => ?_)
    exact (mul_le_mul' le_rfl (le_self_pow big three_ne_zero)).trans ((mul_le_iff_le_one_left (pos O x)).1
      (by rw [mul_assoc, ← pow_succ]; exact (down O x).trans (max _ ⟨_, nsmul_mem m 2, rfl⟩)))
  obtain ⟨_, ⟨x, m, rfl⟩, min⟩ := Set.exists_min_image _ id (fin O a) ⟨_, self O a⟩
  refine e ▸ le_trans ((le_total 1 (M O x)).elim (O.valuation_le_one N).trans fun small => ?_) (min _ (self O a))
  obtain ⟨j, k⟩ := top O (2 • x)
  refine (le_of_mul_le_mul_right ?_ (pos O x)).trans (pow_le_of_le_one zero_le small three_ne_zero)
  exact (mul_le_mul' le_rfl (min _ ⟨_, nsmul_mem m 2, rfl⟩)).trans (by rw [← pow_succ, id, k, ← two]; exact up j O x)

variable (P : QPlace) {q : ℕ}

theorem exists_greatest (am : A.Ample Λ H) (m : F ∈ A.Θ Λ H) (n : F ≠ 0) (p : q.Prime) (ne : q ≠ P.p) (L : Submodule ℤ V) [L.IsLattice ℚ] :
    ∃ a ∈ powAddr q L, ∃ γ < P.v (constantCoeff (F a)), ∀ x ∈ powAddr q L, P.v (constantCoeff (F x)) = P.v (constantCoeff (F a)) ∨ P.v (constantCoeff (F x)) ≤ γ := by
  obtain ⟨r, l, h⟩ := exists_discrete am m P p ne L
  have := finite_Θ am.1 am.even
  obtain ⟨N, z, le⟩ := (exists_bounds am (finBasis Qbar _)).1 m
  obtain ⟨B, big⟩ := pow_unbounded_of_one_lt (P.v N)⁻¹ l
  obtain ⟨k, ⟨a, i, e⟩, max⟩ := Int.exists_greatest_of_bdd (P := fun k => ∃ a ∈ powAddr q L, P.v (constantCoeff (F a)) = r ^ k) ⟨B, fun k ⟨a, _, e⟩ => by
    rw [← zpow_le_zpow_iff_right₀ l, ← e]
    refine le_trans ((NNReal.le_inv_iff_mul_le (by simp [z.ne'])).2 ?_) big.le
    rw [mul_comm, ← map_mul, ← P.mem_complexValuationSubring_iff, map_mul, map_natCast]; exact P.cx.mem_of_valuation_le_one _ (le _ a)⟩ (by
    contrapose! n
    exact eq_zero_of_values (Λ' := L) m p.one_lt fun a j i => not_not.1 fun z => let ⟨k, e⟩ := h a j i z; n k a ⟨j, i⟩ e)
  refine ⟨a, i, r ^ (k - 1), e ▸ zpow_lt_zpow_right₀ l (by omega), fun x ⟨j, i⟩ => ?_⟩
  by_cases z : constantCoeff (F x) = 0
  · simp [z]
  obtain ⟨n, c⟩ := h x j i z
  rw [e, c]
  exact (max n ⟨x, ⟨j, i⟩, c⟩).eq_or_lt.imp (congrArg _) fun _ => zpow_le_zpow_right₀ l.le (by omega)

theorem exists_bases (am : A.Ample Λ H) (p : q.Prime) (ne : q ≠ P.p) : ∃ (r : ℕ) (b : Basis (Fin r) Qbar (A.Θ Λ H)) (c : Basis (Fin r) ℂ (A.theta Λ H))
    (a : Fin r → powAddr q Λ), (∀ i, A.HasJet H (c i) (b i)) ∧ (∀ F i, b.repr F i = constantCoeff (F.1 (a i))) ∧ (∀ f i, c.repr f i = val A H f (a i)) ∧
    ∀ i, ∀ x ∈ powAddr q Λ, val A H (c i) x ∈ P.cx := by
  have := finite_Θ am.1 am.even
  have := finite_theta am.1 am.even
  obtain ⟨r, b, a, e, int⟩ := exists_dual_integral P.v (fun a : powAddr q Λ => coeff 0 ∘ₗ .proj a.1 ∘ₗ (A.Θ Λ H).subtype) fun F n => by
    obtain ⟨a, m, γ, l, h⟩ := exists_greatest P am F.2 (by simpa) p ne Λ
    exact ⟨⟨a, m⟩, P.v.ne_zero_iff.1 l.ne_bot, fun x => (h x x.2).elim le_of_eq (·.trans l.le)⟩
  replace e (F i) : b.repr F i = constantCoeff (F.1 (a i)) := e F i
  choose f m j using fun i => exists_hasJet (b i).2
  obtain ⟨c, eq, k⟩ := basis_of_dual (.pi fun i => .proj (a i).1 ∘ₗ val A H ∘ₗ (A.theta Λ H).subtype) (b := fun i => ⟨f i, m i⟩)
    (fun i => by ext; simp [(j i).val_eq, ← e, Finsupp.single_eq_pi_single, Pi.single_apply]) (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_fintype_fun_eq_card, ← finrank_eq_card_basis b, ← Nat.cast_inj (R := ℝ), finrank_theta am.1 am.even, finrank_Θ am.1 am.even])).2
  exact ⟨r, b, c, a, eq ▸ j, e, k, fun i x h => by rw [eq, (j i).val_eq, P.mem_complexValuationSubring_iff]; exact int i ⟨x, h⟩⟩

theorem good (A : Torus V ι) [A.Algebraic] (p : q.Prime) (ne : q ≠ P.p) : Good A q P.cx := by
  have unit := P.complexValuation_natCast_eq_one_iff.2 ((Nat.coprime_primes p P.prime).2 ne)
  refine ⟨p, P.cx.mem_of_valuation_le_one _ (by simp [unit]), fun am => let ⟨r, _, c, a, _, _, h⟩ := exists_bases P am p ne; ⟨r, c, a, h⟩, fun {H} pos => ?_⟩
  classical
  obtain ⟨Q, T, -, j⟩ := (nonempty_principal pos.1 pos.2).some.exists_isJet
  have R := IsPrincipalTheta.of pos Q
  replace j := j.hasJet Q.differentiable
  obtain ⟨Λ, le, _, am, mem⟩ := R.sec.exists_ample R.lattice
  have := finite_Θ am.1 am.even
  let B := finBasis Qbar (A.Θ Λ H)
  obtain ⟨N, N0, low⟩ := (exists_bounds am B).2
  choose co sum using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1
    (Submodule.span_mono (Set.image_subset_range ..) ((Q.Θ_eq j.isJet mem le).le (B i).2))
  obtain ⟨c, b, -, o₁, o₂⟩ := R.exists_dilate unit (R.sec.pow (pow_pos p.pos 2)) (R.signs.pow _)
  obtain ⟨L, lat, sub, bL, coL⟩ : ∃ L : Submodule ℤ V, L.IsLattice ℚ ∧ Q.level ≤ L ∧ b ∈ L ∧ ∀ i, ∀ x ∈ (co i).support, x ∈ L :=
    ⟨Q.level ⊔ .span ℤ ↑(insert b (Finset.univ.biUnion fun i => (co i).support)), .of_le_of_isLattice_of_fg ℚ le_sup_left (R.lattice.fg.sup ⟨_, rfl⟩), le_sup_left,
      Submodule.mem_sup_right (Submodule.subset_span (by simp)), fun i x m => Submodule.mem_sup_right (Submodule.subset_span
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, m⟩)))⟩
  obtain ⟨a₀, m₀, γ, lt, disc⟩ := exists_greatest P am (j.mem mem) (fun e => R.ne_zero (j.origin.unique (by simpa [e] using HasTaylor.zero))) p ne L
  obtain ⟨u, hu⟩ : ∃ u : V → NNReal, ∀ a, P.v (constantCoeff (T a)) = u a := ⟨_, fun _ => rfl⟩
  simp only [hu] at lt disc
  have u0 : 0 < u a₀ := lt.bot_lt
  have max {x} (m : x ∈ powAddr q L) : P.cx.valuation (val A H Q.θ x) ≤ P.cx.valuation (val A H Q.θ a₀) := by
    rw [j.val_eq, j.val_eq, P.complexValuation_le_iff, hu, hu]; exact (disc x m).elim le_of_eq (·.trans lt.le)
  have dil (x) : P.cx.valuation (val A (q ^ 2 • H) (c • tr A (q ^ 2 • H) b (dilate q Q.θ)) x) = P.cx.valuation c * P.cx.valuation (val A H Q.θ (q • (x + b))) := by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, (pos.nsmul (pow_pos p.pos 2)).val_tr, ← sq_smul, val_dilate, Nat.cast_smul_eq_nsmul]
  have orb {f g} (o : g ∈ orbit A (q ^ 2 • H) (divide Q.level (q ^ 2 : ℕ)) P.cx f) (x) :
      ∃ a, q ^ 2 • a ∈ L ∧ P.cx.valuation (val A (q ^ 2 • H) g x) ≤ P.cx.valuation (val A (q ^ 2 • H) f (x + a)) :=
    (exists_le_of_mem_orbit (.proj x ∘ₗ val A (q ^ 2 • H)) o).imp fun a h =>
      ⟨sub (Nat.cast_smul_eq_nsmul ℚ _ a ▸ mem_divide.1 h.1), h.2.trans ((pos.nsmul (pow_pos p.pos 2)).val_tr ..).le⟩
  have step (x) : ∃ a, q ^ 2 • a ∈ L ∧ u (q • (x + b)) / u a₀ ≤ (u (x + a) / u a₀) ^ q ^ 2 := by
    obtain ⟨a₁, m, l₁⟩ := orb o₁ a₀
    refine (orb o₂ x).imp fun a => .imp_right fun l₂ => ?_
    rw [dil, val_pow] at l₁ l₂
    rw [div_pow, div_le_div_iff₀ u0 (by positivity)]
    simp only [← hu, ← map_pow P.v, ← map_mul P.v, ← P.complexValuation_le_iff]
    simp only [map_mul, map_pow toC, ← j.val_eq]
    grw [l₁, ← l₂, max (nsmul_mem (add_mem (add_mem m₀ ⟨2, m⟩) (mem_powAddr bL)) q), mul_left_comm, mul_assoc]
  let Low (ε) := ∃ n : ℕ, ∀ y, ∃ a, q ^ n • a ∈ L ∧ ε < u (y + a) / u a₀
  have root {ε} : Low (ε ^ q ^ 2) → Low ε := fun ⟨n, h⟩ => ⟨n + 2, fun y => by
    obtain ⟨a, m, l⟩ := h (q • (y + b))
    obtain ⟨a, rfl⟩ : ∃ x, q • x = a := ⟨(q : ℚ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by simpa using p.ne_zero)]⟩
    obtain ⟨x, i, k⟩ := step (y + a)
    rw [add_right_comm, nsmul_add, add_assoc] at k
    exact ⟨a + x, by convert add_mem (nsmul_mem m q) (nsmul_mem i (q ^ n)) using 1; module, lt_of_pow_lt_pow_left' _ (l.trans_le k)⟩⟩
  obtain ⟨n, small⟩ := (Filter.eventually_all.2 fun i => (co i).support.eventually_all.2 fun x _ =>
    (((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one u0).2 lt)).comp (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_pow two_ne_zero p.one_lt))).const_mul
      (P.v (co i x) * u a₀)).eventually (gt_mem_nhds ((mul_zero _).trans_lt (by simp [zero_lt_iff, N0.ne'] : 0 < P.v N)))).exists
  have base : Low ((γ / u a₀) ^ (q ^ 2) ^ n) := ⟨0, fun y => by
    obtain ⟨i, l⟩ := low P.cx y
    rw [← map_natCast toC, P.complexValuation_le_iff, ← sum, Finsupp.sum, Finset.sum_apply, map_sum] at l
    contrapose! l
    refine P.v.map_sum_lt (by simp [N0.ne']) fun x m => lt_of_le_of_lt ?_ (small i x m)
    rw [Pi.smul_apply, constantCoeff_smul, smul_eq_mul, map_mul, mul_assoc]
    gcongr
    refine le_trans ?_ ((div_le_iff₀' u0).1 (l x (by simpa using coL i x m)))
    rw [← hu, ← P.complexValuation_le_iff, ← j.val_eq, ← (j.translate pos.2 x).val_eq]; exact (pos.val_tr ..).le⟩
  obtain ⟨n, h⟩ : Low (γ / u a₀) := by
    clear small
    induction n with
    | zero => simpa using base
    | succ n ih => exact ih (root (by rwa [← pow_mul, ← pow_succ]))
  obtain ⟨k, k0, into⟩ := exists_nsmul_le Λ (isLattice_divide lat (r := (q ^ n : ℕ)) (by simp [p.ne_zero])).fg
  have z : (k : ℚ) ≠ 0 := by positivity
  have small : divide Λ (k : ℚ)⁻¹ ≤ Λ := fun x h => by simpa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ z] using nsmul_mem (mem_divide.1 h) k
  have mono := powAddr_mono (q := q) (small.trans (le.trans sub))
  refine ⟨_, isLattice_divide ‹Λ.IsLattice ℚ› (inv_ne_zero z), fun y m => ?_⟩
  obtain ⟨a, i, l⟩ := h y
  have eq := (disc _ (add_mem (mono m) ⟨n, i⟩)).resolve_right ((div_lt_div_iff_of_pos_right u0).1 l).not_ge
  refine ⟨(val A H (tr A H a Q.θ) y)⁻¹ • tr A H a Q.θ, Submodule.smul_mem _ _ (shift_mem_theta pos.2.1 (theta_mono small mem) fun x h => ?_), ?_, fun x h => ?_⟩
  · simpa [k0.ne'] using am.2.int (into a (by rwa [mem_divide, Nat.cast_smul_eq_nsmul])) (mem_divide.1 h)
  · rw [map_smul]
    refine inv_mul_cancel₀ (P.cx.valuation.ne_zero_iff.1 ?_)
    rw [pos.val_tr, j.val_eq]; simpa using P.v.ne_zero_iff.1 (((hu _).trans eq).trans_ne u0.ne')
  refine P.cx.mem_of_valuation_le_one _ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, pos.val_tr, pos.val_tr]
  exact inv_mul_le_one_of_le₀ ((max (add_mem (mono h) ⟨n, i⟩)).trans (by rw [j.val_eq, j.val_eq, P.complexValuation_le_iff, hu, hu, eq])) zero_le

end Reduction
end SteinbergForms.Abelian
