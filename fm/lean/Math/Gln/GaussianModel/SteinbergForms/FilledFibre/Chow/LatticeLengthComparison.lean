import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Plurisubharmonic
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.OperatorProducts
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.LimitConfigurations

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology Local Local.Lengths
open Fintype (card)
open scoped Kronecker
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {J : Type} [Finite J] {θ ε D : ℝ} {F : Set Site} {Λ L : K.Mod Unit} {c : J → Bop K}

def cost (L : K.Mod Unit) (θ : ℝ) (Λ : K.Mod Unit) : ℝ := len Λ (twist θ L)

omit [Datum] in
theorem cost_latticeLength_sol_eq_len (T : J → Bop K) (θ) (X : Bop K) : cost (sol T 0) θ X.lattice = len X.lattice (opSol T (fun _ => ⊥) θ) := by
  rw [cost, twist_sol]; simp [sol, opSol]

omit [Datum] in
theorem cost_latticeLength_le_mul_rank (h : ball 0 ≤ L) (l : Λ ≤ ball 0) (p : 0 ≤ θ) : cost L θ Λ ≤ θ * rk (span Λ) := len_le_mul_rk p ((twist θ).mono (l.trans h))

omit [Datum] in
theorem cost_colength_add_le (h : ball 0 ≤ L) (l : Λ ≲ ball 0) (p : 0 ≤ D) : cost L (θ + D) Λ ≤ cost L θ Λ + D * rk (span Λ) := by
  rw [cost, cost, add_comm θ, ← twist_twist, add_comm, ← len_twist_self Λ p, ← len_twist D Λ (twist θ L)]
  exact len_triangle _ _ _

theorem mul_int {a b : Bop K} (h : ‖a‖ ≤ 1) (k : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by simpa using norm_mul_le_of_le h k

theorem cost_latticeLength_le_of_swap {s s' : J → Bop K} {φ π : Bop K} (f : F.Countable) (hs : ∀ j, ‖s j‖ ≤ 1 ∧ ‖s' j‖ ≤ 1) (hc : ∀ j, ‖c j‖ ≤ 1 ∧ (c j).On Fᶜ)
    (hφ : ‖φ‖ ≤ 1 ∧ φ.On F) (hπ : ‖π‖ ≤ 1 ∧ π.On F) (l : Λ ≤ ball 0) (o : Lies Fᶜ Λ) (p : 0 ≤ θ) (q : 0 ≤ D) (r : (1 - φ * φ).rank ≤ ε)
    (h : ∀ j, ∀ M ≤ ball 0, (s j * π).val.act M ≤ ball (θ + D) → (s' j * φ).val.act M ≤ ball θ) :
    cost (sol (fun j => s' j * c j) 0) θ Λ ≤ cost (sol (fun j => s j * c j) 0) θ Λ + (ε * θ + D) * rk (span Λ) := by
  obtain ⟨X, x, rfl⟩ := Bop.exists_lattice_off f o
  have n (j) := mul_int (hs j).1 (hc j).1; have n' (j) := mul_int (hs j).2 (hc j).1; have m := Bop.norm_le_one_iff.2 l
  have k {a b : Bop K} (h : a.On F) (k : b.On Fᶜ) := h.commute k disjoint_compl_right
  have a := cost_colength_add_le (θ := θ) (ball_le_sol (w := 0) n fun _ => le_rfl) X.lattice_within q
  simp only [cost_latticeLength_sol_eq_len, ← opLength_mul n, ← opLength_mul n', Bop.span_lattice, ← Bop.rank.eq_1] at a ⊢
  have b := opLength_mul_add_le (Y := fun _ => ⊥) (θ := θ) n' (X * φ * φ) (X * (1 - φ * φ))
  have d := opLength_mul_le_rank (Y := fun _ => ⊥) n' (mul_int m (Bop.deep_zero_iff.1 (.sub .one (Bop.deep_zero_iff.2 (mul_int hφ.1 hφ.1))))) p
  have e := opLength_mul_le (Y := fun _ => ⊥) (θ := θ) (fun j => mul_int (n' j) (mul_int m hφ.1)) hφ.1
  have g := opLength_mul_le (Y := fun _ => ⊥) (θ := θ + D) (fun j => mul_int (n j) m) hπ.1
  have i := opLength_le (Y := fun _ => ⊥) (θ := θ + D) (θ' := θ) (s' := fun j => s' j * c j * (X * φ)) (fun j => mul_int (mul_int (n j) m) hπ.1) <| by
    simp only [opSol, show sub (⊥ : K.Sub Unit) = ⊥ by simp, bot_sup_eq, Lin.Sub.le_inter_iff, ← act_le_iff]
    intro j
    rw [← mul_assoc, mul_assoc (s' j), ← (k hφ.2 ((hc j).2.mul x)).right_comm, map_mul, act_mul]
    refine h j _ ((act_mono _ inf_le_left).trans (Bop.norm_le_one_iff.1 (mul_int (hc j).1 m))) ?_
    rw [← act_mul, ← map_mul, (k hπ.2 ((hc j).2.mul x)).right_comm, ← mul_assoc, act_le_iff]
    exact inf_le_of_right_le (Lin.Sub.inter_le _ j)
  rw [show X * φ * φ + X * (1 - φ * φ) = X by noncomm_ring] at b
  have := X.rank_nonneg
  grw [x.rank_mul (.sub .one (hφ.2.mul hφ.2)) disjoint_compl_left, r] at d
  simp only [mul_assoc] at a b d e g i ⊢
  linarith

variable [AdicField σ K] {κ κ' : σ → Type} {ρ ρ' : J → σ → Type} [∀ i, Fintype (κ i)] [∀ i, Fintype (κ' i)] [HasChart κ] [HasChart κ']
  {a : ∀ j i, Matrix (ρ j i) (κ i) Cl} {a' : ∀ j i, Matrix (ρ' j i) (κ' i) Cl} {R : Chart κ} {R' : Chart κ'}

def marked (R : Chart κ) (a : ∀ j i, Matrix (ρ j i) (κ i) Cl) (c : J → Bop K) : K.Mod Unit := sol (fun j => ops K R a j * c j) 0

omit [HasChart κ] in
theorem ball_le_marked (h : ∀ j, ‖c j‖ ≤ 1) : ball 0 ≤ marked R a c := ball_le_sol (fun j => mul_int (norm_ops j) (h j)) fun _ => le_rfl

theorem exists_retraction {μ : σ → Type} [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)] [∀ i, DecidableEq (κ i)] {T : ∀ i, Matrix (κ i) (μ i) Cl} (h : IsInt T)
    (k : ∀ᶠ i in σ.𝒰, (∀ v, ‖T i *ᵥ v‖ = ‖v‖) ∧ (1 - ε) * card (κ i) ≤ card (μ i)) :
    ∃ ψ : ∀ i, Matrix (μ i) (κ i) Cl, IsInt ψ ∧ (∀ᶠ i in σ.𝒰, ψ i * T i = 1) ∧ ordRank (fun i => 1 - T i * ψ i) ≤ ε := by
  obtain ⟨𝕜, e⟩ := h
  have (i : σ) : ∃ ψ : Matrix (μ i) (κ i) Cl, Entries 𝕜.int ψ ∧ ((∀ v, ‖T i *ᵥ v‖ = ‖v‖) → ψ * T i = 1) := by
    by_cases h : ∀ v, ‖T i *ᵥ v‖ = ‖v‖
    exacts [(exists_left_inverse (Entries.coef (e i)) h).imp fun _ => .imp_right fun h _ => h, ⟨0, .zero, (absurd · h)⟩]
  choose ψ x y using this
  exact ⟨ψ, ⟨𝕜, x⟩, k.mono fun i h => y i h.1, ordRank_le_of_rank HasChart.nonempty fun s l => k.mono fun i h => by
    grw [← l.lt]; linarith [rank_one_sub (y i h.1)]⟩

theorem cost_latticeLength_le_of_disjoint (h : Cong θ D ε a a') (ha : ∀ j, IsInt (a j)) (ha' : ∀ j, IsInt (a' j)) (f : Full K R) (f' : Full K R') (z : F.Countable)
    (d : Disjoint R.sites R'.sites) (d' : Disjoint F (R.sites ∪ R'.sites)) (hc : ∀ j, ‖c j‖ ≤ 1 ∧ (c j).On F) (l : Λ ≤ ball 0) (o : Lies F Λ) (p : 0 ≤ θ) (q : 0 ≤ D) :
    cost (marked R' a' c) θ Λ ≤ cost (marked R a c) θ Λ + (2 * ε * θ + D) * rk (span Λ) := by
  classical
  obtain ⟨δ, δ', _, _, _, _, μ, _, T, T', t, t', h⟩ := h
  have n (δ) [Fintype δ] [Nonempty δ] (κ : σ → Type) [∀ i, Fintype (κ i)] [h : HasChart κ] : HasChart fun i => δ × κ i :=
    ⟨by simpa using (Scale.Poly.const (card δ)).mul h.poly, h.nonempty.mono fun _ _ => inferInstance⟩
  have := n δ κ; have := n δ' κ'
  obtain ⟨ψ, s, inv, r⟩ := exists_retraction t (h.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  obtain ⟨ψ', s', inv', r'⟩ := exists_retraction t' (h.mono fun _ h => ⟨h.2.1, h.2.2.2.1⟩)
  have z' := (z.union R.sites.countable_toSet).union R'.sites.countable_toSet
  obtain ⟨Q, e, u⟩ := exists_chart_one K (ι := fun _ : σ => δ) (.const _) (.of_forall fun _ => inferInstance) z'
  obtain ⟨Q', e', u'⟩ := exists_chart_one K (ι := fun _ : σ => δ') (.const _) (.of_forall fun _ => inferInstance) (z'.union Q.sites.countable_toSet)
  obtain ⟨A, hA, eA⟩ : ∃ A : Chart fun i => δ × κ i, A.sites = Q.sites ∪ R.sites ∧ ∀ m, IsInt m → ordOp K A (1 ⊗ₖ m ·) = ordOp K R m :=
    ⟨Q.tens R (by sites), rfl, fun m h => ordOp_one_kronecker u _ (ordinary h)⟩
  obtain ⟨B, hB, eB⟩ : ∃ A : Chart fun i => δ' × κ' i, A.sites = Q'.sites ∪ R'.sites ∧ ∀ m, IsInt m → ordOp K A (1 ⊗ₖ m ·) = ordOp K R' m :=
    ⟨Q'.tens R' (by sites), rfl, fun m h => ordOp_one_kronecker u' _ (ordinary h)⟩
  have oA : ordOp K A (fun _ => 1) = 1 := by simpa [f.one] using eA _ isInt_one
  have oB : ordOp K B (fun _ => 1) = 1 := by simpa [f'.one] using eB _ isInt_one
  have AB : Disjoint A.sites B.sites := by rw [← Finset.disjoint_coe, hA, hB]; push_cast; sites
  let φ (i : σ) := ((T i * ψ' i) ⊗ₖ (T' i * ψ i)).submatrix id (Equiv.prodComm _ _)
  have iφ : IsInt φ := isInt_submatrix (isInt_kronecker (isInt_mul t s') (isInt_mul t' s)) _ _
  have iπ : IsInt fun i => (T i * ψ i) ⊗ₖ (1 : Matrix (δ' × κ' i) _ Cl) := isInt_kronecker (isInt_mul t s) isInt_one
  have le : F ⊆ (↑(A.tens B AB).sites)ᶜ := by rw [Chart.tens_sites, hA, hB]; push_cast; sites
  refine cost_latticeLength_le_of_swap (φ := ordOp K (A.tens B AB) φ) (Finset.countable_toSet _) (fun j => ⟨norm_ops j, norm_ops j⟩) (fun j => (hc j).imp_right (·.mono le))
    ⟨norm_op iφ, on_ordOp ..⟩ ⟨norm_op (R := A.tens B AB) iπ, on_ordOp ..⟩ l (Lies.mono o le) p q ?_ fun j M m k => ?_
  · have : ordOp K (A.tens B AB) φ * ordOp K (A.tens B AB) φ = ordOp K A (fun i => (T i * ψ i :)) * ordOp K B fun i => (T' i * ψ' i :) := by
      rw [← ordOp_mul _ (ordinary iφ) (ordinary iφ), ← ordOp_kronecker A B AB (ordinary (isInt_mul t s)) (ordinary (isInt_mul t' s'))]
      refine ordOp_congr _ ((inv.and inv').mono fun i h => ?_)
      have : φ i = ((T' i * ψ i) ⊗ₖ (T i * ψ' i)).submatrix (Equiv.prodComm _ _) id := by ext; exact mul_comm ..
      nth_rw 2 [this]
      rw [submatrix_mul_equiv, submatrix_id_id, ← mul_kronecker_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (ψ i), ← Matrix.mul_assoc (ψ' i), h.1, h.2]
      simp
    have b := Bop.rank_mul_sub_mul_le (ordOp K A fun _ => 1) (ordOp K B fun _ => 1) (ordOp K A fun i => (T i * ψ i :)) (ordOp K B fun i => (T' i * ψ' i :))
    rw [← ordOp_sub A (ordinary isInt_one) (ordinary (isInt_mul t s)), ← ordOp_sub B (ordinary isInt_one) (ordinary (isInt_mul t' s')), oA, oB, mul_one] at b
    grw [this, b, rank_ordOp_le, rank_ordOp_le, r, r', two_mul]
  have x : IsInt fun i => (1 : Matrix δ δ Cl) ⊗ₖ square (a j) i := isInt_kronecker isInt_one (isInt_square _)
  have x' : IsInt fun i => (1 : Matrix δ' δ' Cl) ⊗ₖ square (a' j) i := isInt_kronecker isInt_one (isInt_square _)
  rw [ops, ← eA _ (isInt_square _), ← ordOp_kronecker_one (ordOp_eq_one.1 oB) AB (ordinary x), ← ordOp_mul _ (ordinary (isInt_kronecker x isInt_one)) (ordinary iπ)] at k
  rw [ops, ← eB _ (isInt_square _), ← ordOp_one_kronecker (ordOp_eq_one.1 oA) AB (ordinary x'), ← ordOp_mul _ (ordinary (isInt_kronecker isInt_one x')) (ordinary iφ)]
  refine act_le_ball_of_vanishing (α := Unit) (fun _ => isInt_mul (isInt_kronecker x isInt_one) iπ) (isInt_mul (isInt_kronecker isInt_one x') iφ) m (fun _ => k)
    (h.mono fun i h v n d => ?_)
  replace d := d ()
  rw [← mul_kronecker_mul, Matrix.mul_one] at d
  replace d := approxKernel_kronecker_iff_left.1 ((Under.refl (i := i)).kronecker (s := 0) (b' := T i * ψ' i) (fun v r d u => by
    rw [add_zero]; exact dot_le (small_gt ..).le (entry_le (isInt_mul t s') i u) fun x => by simpa using d x) v _ d)
  rintro ⟨u, b, w⟩
  have one {δ : Type} [Fintype δ] [DecidableEq δ] {m n : Type} [Fintype n] {a : Matrix m n Cl} {r v} :
      ApproxAnnihilates ((1 : Matrix δ δ Cl) ⊗ₖ a) r v ↔ ∀ d, ApproxAnnihilates a r fun k => v (d, k) := by simp [approxKernel_kronecker_iff_right]
  have := (one (a := square (a' j) i)).2 (fun b => (approxKernel_square_iff (ha' j) (small_gt ..).le).2 <| h.2.2.2.2 j _ ((mulVec_le (entry_le s i) _).trans <|
    le_one_iff.2 fun k => dot_le zero_le_one (entry_le (isInt_mul t s') i u) fun l => le_one_iff.1 n (k, l))
    (fun b => (approxKernel_square_iff (ha j) (small_gt ..).le).1 (one.1 (approxKernel_mul_iff.1 (approxKernel_mul_iff.1 (by simp only [add_zero] at d; rw [Matrix.mul_assoc]; exact d u))) b)) b)
  refine le_of_eq_of_le (congrArg _ ?_) (approxKernel_mul_iff.2 (approxKernel_mul_iff.2 this) (b, w))
  rw [← mulVec_mulVec, submatrix_mulVec_equiv, Function.comp_id, mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc]
  simp only [mulVec, dotProduct, kroneckerMap_apply (A := T i * ψ' i), Finset.mul_sum]
  rw [Fintype.sum_prod_type_right]; congr! 2; simp; ring

theorem cost_latticeLength_le_of_congruent (h : Cong θ D ε a a') (ha : ∀ j, IsInt (a j)) (ha' : ∀ j, IsInt (a' j)) (f : Full K R) (f' : Full K R') (s : ↑R.sites ⊆ F) (s' : ↑R'.sites ⊆ F)
    (hc : ∀ j, ‖c j‖ ≤ 1 ∧ (c j).On Fᶜ) (l : Λ ≤ ball 0) (o : Lies Fᶜ Λ) (p : 0 ≤ θ) (q : 0 ≤ D) :
    cost (marked R' a' c) θ Λ ≤ cost (marked R a c) θ Λ + (2 * ε * θ + D) * rk (span Λ) := by
  obtain ⟨Z, z, d, o, k⟩ : ∃ Z : Set Site, Z.Countable ∧ Z ⊆ Fᶜ ∧ Lies Z Λ ∧ ∀ j, (c j).On Z := by
    choose Z d z k using fun j => (hc j).2.exists_countable
    obtain ⟨T, e, t, o⟩ := Lies.exists_countable o
    exact ⟨T ∪ ⋃ j, Z j, t.union (Set.countable_iUnion z), by simp [*], Lies.mono o Set.subset_union_left,
      fun j => (k j).mono ((Set.subset_iUnion Z j).trans Set.subset_union_right)⟩
  obtain ⟨g, G, e⟩ := exists_copies Unit z R'.sites.countable_toSet R.sites.countable_toSet (by sites)
  have fix := G.fix (); have e := e ()
  convert cost_latticeLength_le_of_disjoint (R' := R'.move (g ())) h ha ha' f (f'.move fun _ => Class.bot _) z (by sites) (by sites) (fun j => ⟨(hc j).1, k j⟩) l o p q using 1
  rw [cost, cost, ← len_move (g ()), Lies.fixed o fix, move_twist, marked, move_sol]
  simp [marked, (k _).fixed fix]

end SteinbergForms.Filling.Chow
