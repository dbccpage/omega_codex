import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.IntegralGenerators
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Lemmas

namespace SteinbergForms.Factor.Forms

open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam Filter Topology MeasureTheory Matrix
open scoped NNReal Kronecker

noncomputable section

attribute [-instance] NumberField.IsCMField.starRing

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P : Type} [Leaf P] {𝕜 𝕜' : Coef} {U V : σ → Type}

def IsBoundedFunctionFamily (q : ∀ i, U i → V i → P → Cl) : Prop := ∃ 𝕜, ∀ R, ∃ t, ∀ᶠ i in σ.𝒰, ∀ u v, q i u v ∈ Sec 𝕜 (region P R) fun _ => size t i

namespace IsBoundedFunctionFamily
variable {q : ∀ i, U i → V i → P → Cl}

theorem isFn (h : IsBoundedFunctionFamily q) : ∀ᶠ 𝕜 in atTop, ∀ᶠ i in σ.𝒰, ∀ u v, IsFn 𝕜 (q i u v) :=
  let ⟨𝕜, h⟩ := h
  (eventually_ge_atTop 𝕜).mono fun _ l => (h 0).choose_spec.mono fun _ h u v => (h u v).1.mono l

theorem mul (h : IsBoundedFunctionFamily q) {f} (k : IsMult f) : IsBoundedFunctionFamily fun i u v => f i * q i u v := by
  obtain ⟨⟨𝕜, h⟩, 𝕜', a⟩ := And.intro h k.isFn
  refine ⟨𝕜 ⊔ 𝕜', fun R => let ⟨t, h⟩ := h R; let ⟨s, k⟩ := k.le R; ⟨s + t, ?_⟩⟩
  filter_upwards [h, k, a] with i h k a u v using size_add s t i ▸ mul_mem_Sec (ρ := fun _ => _) ⟨a.mono le_sup_right, k⟩ (sec_enlarge (h u v) le_sup_left)

theorem comp (h : IsBoundedFunctionFamily q) {φ : P → P} (k : IsFn ⊥ φ) : IsBoundedFunctionFamily fun i u v z => q i u v (φ z) := h.imp fun _ h R =>
  let ⟨R', l⟩ := k.exists_mapsTo R
  (h R').imp fun _ h => h.mono fun _ h u v => ⟨(h u v).1.comp (k.mono bot_le), fun _ r => (h u v).2 _ (l r)⟩

end IsBoundedFunctionFamily

class Lower (J : Jets K P) : Prop where
  out (i u) : ∀ d ≤ J.deg i u, ∃ v, J.deg i v = d

variable (J : Jets K P) {i : σ} {f g : P → Cl}

def seriesToeplitzMatrix (i : σ) (F : MvPowerSeries (Var P) Cl) : Matrix (J.Idx i) (J.Idx i) Cl := .of fun u v => (F * .monomial (J.deg i v) 1).coeff (J.deg i u)

def block (q : ∀ i, U i → U i → P → Cl) (z : P) (i : σ) : Matrix (U i × J.Idx i) (U i × J.Idx i) Cl :=
  .of fun a b => seriesToeplitzMatrix J i (Half.taylor z (q i a.1 b.1)) a.2 b.2

@[irreducible] def mat (R : Chart U) (d : Disjoint R.sites J.chart.sites) (q : ∀ i, U i → U i → P → Cl) : J.End :=
  Classical.epsilon fun Φ : J.End => ∀ s z, Φ s z = ordOp K (R.tens J.chart d) (block J q z) * s z

variable {J} {R : Chart U} {q : ∀ i, U i → U i → P → Cl}

theorem IsBoundedFunctionFamily.ordinary (h : IsBoundedFunctionFamily q) (J : Jets K P) (z) : Ordinary (block J q z) := by
  obtain ⟨𝕜, fn, has⟩ := (h.isFn.and (Coef.eventually_has z)).exists
  obtain ⟨R, r⟩ := exists_region z
  obtain ⟨t, b⟩ := h.choose_spec R
  refine .of_le (r := ℓ ^ t * (ℓ ^ (R + 1)) ^ Fintype.card (Var P)) 𝕜 ((fn.and b).mono fun i ⟨fn, b⟩ u v => ?_)
  simp only [block, seriesToeplitzMatrix, of_apply, MvPowerSeries.coeff_mul_monomial, mul_one]
  split; swap; exact ⟨zero_mem _, by rw [norm_zero]; positivity⟩
  refine ⟨(fn _ _).coeff_mem has _, ?_⟩
  have s := inv_pow_mul_height_lt r R.lt_add_one
  have := ((fn u.1 v.1).cauchy s).1 (fun y m => (b ..).2 y (disc_subset_region r s m)) (J.deg i u.2 - J.deg i v.2)
  rw [inv_pow, inv_pow, mul_inv_le_iff₀ (pow_pos (pow_pos ell_pos _) _)] at this
  rw [mul_pow, ← coe_size_eq_pow, ← pow_mul _ (Fintype.card _)]
  exact_mod_cast this.trans (mul_le_mul_right (pow_le_pow_right₀ (n := Fintype.card (Var P) * σ.N i) (one_le_pow₀ one_lt_ell.le)
    ((Finsupp.degree_eq_sum _).trans_le (Finset.sum_le_card_nsmul _ _ _ fun w _ => tsub_le_self.trans (J.deg_lt i u.2 w).le))) _)

variable [Lower J] [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem toeplitz_mulVec_coeff (F G : MvPowerSeries (Var P) Cl) : seriesToeplitzMatrix J i F *ᵥ (fun u => G.coeff (J.deg i u)) = fun u => (F * G).coeff (J.deg i u) := by
  classical
  ext u
  trans (F * ∑ v, G.coeff (J.deg i v) • .monomial (J.deg i v) 1).coeff (J.deg i u)
  · simp [mulVec, dotProduct, seriesToeplitzMatrix, Finset.mul_sum, mul_comm (G.coeff _)]
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p m => ?_
  obtain ⟨v, e⟩ := Lower.out i u p.2 (Finset.HasAntidiagonal.mem_antidiagonal.1 m ▸ le_add_self)
  simp [← e, MvPowerSeries.coeff_monomial]

theorem toeplitz_mul₂ (F G) : seriesToeplitzMatrix J i F * seriesToeplitzMatrix J i G = seriesToeplitzMatrix J i (F * G) := by
  ext u v; simpa only [mul_apply, mulVec, dotProduct, seriesToeplitzMatrix, of_apply, mul_assoc] using congrFun (toeplitz_mulVec_coeff F (G * .monomial (J.deg i v) 1)) u

theorem toeplitz_taylor_mulVec_jet (a : IsFn 𝕜 f) (b : IsFn 𝕜' g) (z) : seriesToeplitzMatrix J i (Half.taylor z f) *ᵥ J.jet i z g = J.jet i z (f * g) :=
  (toeplitz_mulVec_coeff ..).trans (by rw [← (a.mono le_sup_left).taylor_mul (b.mono le_sup_right)]; rfl)

variable (one : ordOp K R (fun _ => 1) = 1) {d : Disjoint R.sites J.chart.sites}
include one

theorem in_block {β : Type} [Fintype β] {x : β → Bop K} {Λ' Λ Y} {ρ : σ → _} {s} {q : β → ∀ i, U i → U i → P → Cl} (h : ∀ b, IsBoundedFunctionFamily (q b)) (a : Spanned R Λ' x)
    (o : ∀ b, (x b).On (↑J.chart.sites)ᶜ) (k : J.In (fun i => Sec 𝕜 Y (ρ i)) s)
    (l : ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ' i, ∀ g ∈ Sec 𝕜 Y (ρ i), ∀ a, (∑ b, ∑ u, v b u • q b i a u) * g ∈ Λ i) :
    J.In Λ fun z => ∑ b, ordOp K (R.tens J.chart d) (block J (q b) z) * (x b * s z) := fun A t ord pass => by
  have := (a.mul k d o fun z => ((Coef.eventually_has z).and (eventually_ge_atTop 𝕜)).exists.imp fun _ h => .of_forall fun _ =>
    Set.forall_mem_image.2 fun _ m _ => (m.1.mono h.2).coeff_mem h.1 _).test (A ×ˢ .univ) Prod.swap (fun p i => 1 ⊗ₖ t p.1 i * block J (q p.2) p.1 i)
      (fun p m => (Ordinary.one.kronecker (ord _ (Finset.mem_product.1 m).1)).mul ((h _).ordinary J _)) ?_
  · rw [Finset.sum_product] at this
    convert this using 3 with z m
    simp only [Finset.mul_sum, ordOp_mul _ (Ordinary.one.kronecker (ord z m)) ((h _).ordinary J z), ordOp_one_kronecker (ordOp_eq_one.1 one) d (ord z m),
      mul_assoc, Prod.swap]
  obtain ⟨𝕜', fn⟩ := (eventually_all.2 (h · |>.isFn)).exists
  filter_upwards [l, pass, eventually_all.2 fn] with i l pass fn
  rintro _ ⟨v, m, _, ⟨g, n, rfl⟩, rfl⟩
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun u => le_of_eq_of_le ?_ ((norm_le_pi_norm _ u.2).trans (pass _ ⟨_, l v m g n u.1, rfl⟩))
  obtain ⟨𝕜, c, x, y⟩ := ((eventually_all.2 fun b => eventually_all.2 fun w => Coef.eventually_mem (v b w)).and
    ((eventually_ge_atTop 𝕜).and (eventually_ge_atTop 𝕜'))).exists
  have e (z) : J.jet i z ((∑ b, ∑ w, v b w • q b i u.1 w) * g) = ∑ b, ∑ w, v b w • seriesToeplitzMatrix J i (Half.taylor z (q b i u.1 w)) *ᵥ J.jet i z g := by
    have f (b w) : IsFn 𝕜 (q b i u.1 w * g) := ((fn _ _ _).mono y).mul (n.1.mono x)
    simp only [toeplitz_taylor_mulVec_jet (fn _ _ _) n.1, J.jet_eq (f _ _), ← map_smul, ← map_sum, Finset.sum_mul, smul_mul_assoc]
    exact J.jet_eq (𝕜 := 𝕜) (mem_Fn.1 (sum_mem fun b _ => sum_mem fun w _ => mem_Fn.2 ((isFn_const (c b w)).mul (f b w)))) ..
  simp only [e, Finset.sum_product, mulVec_sum, Finset.sum_apply, mulVec_smul, mulVec_mulVec]
  congr! 3 with z _ b _
  simp [mulVec, dotProduct, Fintype.sum_prod_type, mul_apply, one_apply, block, Finset.mul_sum, mul_left_comm]

theorem mat_apply (h : IsBoundedFunctionFamily q) (s : J.Fun) (z) : mat J R d q s z = ordOp K (R.tens J.chart d) (block J q z) * s z ∧ Continuous (mat J R d q) := by
  have b (r) : ∃ c, ∀ s t, J.Bdd r t s → J.Bdd r (t + c) fun z => ordOp K (R.tens J.chart d) (block J q z) * s z := by
    refine (h.choose_spec r).imp fun c b s t k => Jets.In.bdd (𝕜 := h.choose) ?_
    simpa [one] using in_block one (d := d) (fun _ : Unit => h) (Λ' := fun _ => {v | ∀ b u, v b u ∈ h.choose.int})
      (Λ := fun i => Sec h.choose (region P r) fun _ => size (t + c) i)
      (.of_ordinary (fun _ => .one) (.of_forall fun _ _ _ _ => by simp only [one_apply]; split <;> simp))
      (fun _ => (on_ordOp ..).mono (Set.subset_compl_iff_disjoint_right.2 (mod_cast d))) k (b.mono fun i b v m g n a => by
        rw [add_comm, size_add]
        exact mul_mem_Sec (ρ := fun _ => _) (sum_mem fun x _ => sum_mem fun u _ => Submodule.smul_mem _ (⟨_, m x u⟩ : h.choose.int) (b a u)) (sec_enlarge n bot_le))
  have e : ∀ s z, mat J R d q s z = ordOp K (R.tens J.chart d) (block J q z) * s z := by
    rw [mat]
    exact Classical.epsilon_spec (p := fun Φ : J.End => ∀ s z, Φ s z = ordOp K (R.tens J.chart d) (block J q z) * s z)
      ⟨⟨⟨fun s => .mk _ fun r => ⟨_, (b r).choose_spec s _ (s.exists_bdd r).choose_spec⟩, fun _ _ => Jets.Fun.ext fun _ => mul_add ..⟩,
        fun _ _ => Jets.Fun.ext fun _ => (mul_assoc ..).symm⟩, fun _ _ => rfl⟩
  exact ⟨e s z, Jets.continuous_of_bdd fun r => ⟨r, (b r).imp fun _ b s t k => funext (e s) ▸ b s t k⟩⟩

omit one in
theorem mul_apply_eq_toeplitz {f} (h : IsMult f) (z) : (Ordinary fun i => seriesToeplitzMatrix J i (Half.taylor z (f i))) ∧
    ∀ s, J.mul f s z = ordOp K J.chart (fun i => seriesToeplitzMatrix J i (Half.taylor z (f i))) * s z := by
  have o : Ordinary fun i => seriesToeplitzMatrix J i (Half.taylor z (f i)) := (IsBoundedFunctionFamily.ordinary (U := fun _ => Unit) (q := fun i _ _ => f i)
    (h.isFn.imp fun _ a R => (h.le R).imp fun _ b => (a.and b).mono fun _ k _ _ => k) J z).submatrix (fun _ => ((), ·)) fun _ => ((), ·)
  exact ⟨o, Jets.app_apply (by ordinary) o (h.isFn.choose_spec.mono fun _ a _ b => (toeplitz_taylor_mulVec_jet a b z).symm)⟩

theorem mul_mat (h : IsBoundedFunctionFamily q) {f} (k : IsMult f) : J.mul f * mat J R d q = mat J R d fun i u v => f i * q i u v := by
  refine LinearMap.ext fun s => Jets.Fun.ext fun z => ?_
  have ⟨o, e⟩ := mul_apply_eq_toeplitz (J := J) k z
  rw [Module.End.mul_apply, e, (mat_apply one h ..).1, (mat_apply one (h.mul k) ..).1, ← mul_assoc, ← ordOp_one_kronecker (ordOp_eq_one.1 one) d o,
    ← ordOp_mul _ (Ordinary.one.kronecker o) (h.ordinary J z)]
  obtain ⟨𝕜, a, b⟩ := (h.isFn.and k.eventually_isFn).exists
  refine congrArg (· * _) (ordOp_congr _ ((a.and b).mono fun i ⟨a, b⟩ => ?_))
  ext u v; simp [block, b.taylor_mul (a _ _), ← toeplitz_mul₂, mul_apply, Fintype.sum_prod_type, one_apply]

theorem commute_mat {R' : Chart V} (one' : ordOp K R' (fun _ => 1) = 1) {d' q'} (h : IsBoundedFunctionFamily q) (h' : IsBoundedFunctionFamily q') (e : Disjoint R.sites R'.sites) :
    Commute (mat J R d q) (mat J R' d' q') := by
  refine LinearMap.ext fun s => Jets.Fun.ext fun z => ?_
  simp only [Module.End.mul_apply, (mat_apply one h ..).1, (mat_apply one' h' ..).1, ← mul_assoc]
  have a : Disjoint (R.tens J.chart d).sites R'.sites := by simp [e, d'.symm]
  have b : Disjoint (R'.tens J.chart d').sites R.sites := by simp [e.symm, d.symm]
  have o := h.ordinary J z
  have o' := h'.ordinary J z
  have r : ((R.tens J.chart d).tens R' a).Renames ((R'.tens J.chart d').tens R b) fun _ =>
      ⟨fun x => ((x.2, x.1.2), x.1.1), fun x => ((x.2, x.1.2), x.1.1), fun _ => rfl, fun _ => rfl⟩ :=
    ⟨by ext; simp; tauto, fun _ _ _ _ _ => by simp only [Chart.joins_tens, Equiv.coe_fn_mk]; tauto⟩
  rw [← ordOp_kronecker_one (ordOp_eq_one.1 one') a o, ← ordOp_kronecker_one (ordOp_eq_one.1 one) b o', ← ordOp_renames r, ← ordOp_mul, ← ordOp_mul]
  congr 2; ext i u v
  have := toeplitz_mul₂ (J := J) (i := i) (Half.taylor z (q i u.1.1 v.1.1)) (Half.taylor z (q' i u.2 v.2))
  rw [mul_comm (Half.taylor z _), ← toeplitz_mul₂] at this
  simpa [mul_apply, Fintype.sum_prod_type, one_apply, block] using congrFun₂ this u.1.2 v.1.2

theorem commute_left_mat {a : Bop K} {S} (o : a.On S) (h : IsBoundedFunctionFamily q) (x : Disjoint S R.sites) (y : Disjoint S J.chart.sites) :
    Commute (J.left a) (mat J R d q) := by
  refine LinearMap.ext fun s => Jets.Fun.ext fun z => ?_
  simp only [Module.End.mul_apply, (mat_apply one h ..).1, (Jets.Off.of_on o y).left_apply]
  exact (o.commute_ordOp _ (by simp [x, y]) _).left_comm _

omit one

omit [Lower J] in
theorem commute_left {a b : Bop K} (x : J.Off a) (y : J.Off b) (h : Commute a b) : Commute (J.left a) (J.left b) := by
  rw [commute_iff_eq, ← x.left_mul y, ← y.left_mul x, h]

variable {H : Type} [TopologicalSpace H] [MeasureSpace H] {S T : Set Site}

inductive Word (L : Cuts K P H) (S : Set Site) : L.End → Prop
  | const {a : Bop K} : a.On S ∨ (∃ Z, MeasurableSet Z ∧ L.cut Z = a) → Word L S (L.left a)
  | mat {U : σ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] {R : Chart U} {d q} : ordOp K R (fun _ => 1) = 1 → IsBoundedFunctionFamily q → ↑R.sites ⊆ S →
      Word L S (mat L.toJets R d q)
  | add {Φ Ψ} : Word L S Φ → Word L S Ψ → Word L S (Φ + Ψ)
  | mul {Φ Ψ} : Word L S Φ → Word L S Ψ → Word L S (Φ * Ψ)
  | lim {α : Type} (l : Filter α) [l.NeBot] {Φ : L.End} {Ψ : α → L.End} : (∀ a, Word L S (Ψ a)) → Continuous Φ →
      (∀ s, Tendsto (Ψ · s) l (𝓝 (Φ s))) → Word L S Φ

namespace Word

variable {L : Cuts K P H} {Φ Ψ : L.End}

theorem left {a : Bop K} (h : a.On S) : Word L S (L.left a) := .const (.inl h)
theorem only {Z} (h : MeasurableSet Z) : Word L S (L.only Z) := .const (.inr ⟨Z, h, rfl⟩)
protected theorem one : Word L S 1 := Jets.left_one (J := L.toJets) ▸ left .one
protected theorem zero : Word L S 0 := Jets.left_zero (J := L.toJets) ▸ left .zero

theorem sum {α : Type*} {F : Finset α} {Φ : α → L.End} (h : ∀ a, Word L S (Φ a)) : Word L S (∑ a ∈ F, Φ a) :=
  Finset.sum_induction _ _ (fun _ _ => add) .zero fun a _ => h a

theorem pow (h : Word L S Φ) : ∀ n : ℕ, Word L S (Φ ^ n)
  | 0 => .one
  | n + 1 => pow_succ Φ n ▸ (h.pow n).mul h

theorem sub (h : Word L S Φ) (k : Word L S Ψ) : Word L S (Φ - Ψ) := by
  convert h.add ((left (.neg .one)).mul k) using 1
  exact LinearMap.ext fun s => Jets.Fun.ext fun z => by simp [Jets.Off.left_apply (J := L.toJets) (a := -1) fun _ => .neg_one_right _, sub_eq_add_neg]

variable [Lower L.toJets]

theorem fn {f} (h : IsMult f) : Word L S (L.mul f) := by
  have k : IsBoundedFunctionFamily (U := fun _ => Unit) (V := fun _ => Unit) fun i _ _ => f i := h.isFn.imp fun _ a R => (h.le R).imp fun _ b => (a.and b).mono fun _ k _ _ => k
  convert Word.mat (L := L) (S := S) (d := by simp [Chart.unit]) ordOp_unit k (by simp [Chart.unit]) using 1
  refine LinearMap.ext fun s => Jets.Fun.ext fun z => ?_
  have ⟨o, e⟩ := mul_apply_eq_toeplitz (J := L.toJets) h z
  rw [e, (mat_apply (J := L.toJets) (U := fun _ => Unit) (d := by simp [Chart.unit]) ordOp_unit k s z).1, ← ordOp_one_kronecker (ordOp_eq_one.1 ordOp_unit) (by simp [Chart.unit]) o]
  congr 2; ext; simp [block]

theorem continuous (h : Word L S Φ) (d : Disjoint S L.allSites) : Continuous Φ := by
  induction h with
  | const h => exact Jets.Off.continuous_left (h.elim (.of_on · (d.mono_right le_sup_right)) fun ⟨Z, _, e⟩ => e ▸ L.off_cut Z)
  | mat o h _ => exact (mat_apply o h 0 Leaf.nonempty.some).2
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.comp b
  | lim _ _ c => exact c

theorem commute_of (h : Word L S Φ) (c : Continuous Ψ) (a : ∀ a : Bop K, a.On S ∨ (∃ Z, MeasurableSet Z ∧ L.cut Z = a) → Commute (L.left a) Ψ)
    (b : ∀ (U : σ → Type) [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (R : Chart U) d q, ordOp K R (fun _ => 1) = 1 → IsBoundedFunctionFamily q → ↑R.sites ⊆ S →
      Commute (Forms.mat L.toJets R d q) Ψ) : Commute Φ Ψ := by
  induction h with
  | const h => exact a _ h
  | mat o h l => exact b _ _ _ _ o h l
  | add _ _ a b => exact a.add_left b
  | mul _ _ a b => exact a.mul_left b
  | lim l _ _ t k => exact LinearMap.ext fun s => tendsto_nhds_unique ((t (Ψ s)).congr fun a => congr($(k a) s)) ((c.tendsto _).comp (t s))

theorem commute (h : Word L S Φ) (k : Word L T Ψ) (d : Disjoint S T) (s : Disjoint S L.allSites) (t : Disjoint T L.allSites) : Commute Φ Ψ := by
  have ⟨s₁, s₂⟩ := Set.disjoint_union_right.1 s
  have ⟨t₁, t₂⟩ := Set.disjoint_union_right.1 t
  refine h.commute_of (k.continuous t) (fun a x => ?_) fun _ _ _ R e q o x l => ?_
  · refine (k.commute_of ((const x).continuous s) (fun b y => ?_) fun _ _ _ R _ q o y l => .symm ?_).symm
    · obtain x | ⟨Z, m, rfl⟩ := x <;> obtain y | ⟨Z', n, rfl⟩ := y
      · exact commute_left (.of_on y t₂) (.of_on x s₂) (y.commute x d.symm)
      · exact commute_left (L.off_cut _) (.of_on x s₂) ((L.on_cut _).commute x s₁.symm)
      · exact commute_left (.of_on y t₂) (L.off_cut _) (y.commute (L.on_cut _) t₁)
      · exact commute_left (L.off_cut _) (L.off_cut _) (by rw [commute_iff_eq, ← L.cut_inter m n, ← L.cut_inter n m, Set.inter_comm])
    obtain x | ⟨Z, m, rfl⟩ := x
    exacts [commute_left_mat o x y (d.mono_right l) s₂, commute_left_mat o (L.on_cut Z) y (t₁.symm.mono_right l) L.disjoint]
  refine (k.commute_of ((mat (d := e) o x l).continuous s) (fun b y => ?_) fun _ _ _ _ _ _ o' y l' => commute_mat o' o y x (Finset.disjoint_coe.1 (d.symm.mono l' l))).symm
  obtain y | ⟨Z, m, rfl⟩ := y
  exacts [commute_left_mat o y x (d.symm.mono_right l) t₂, commute_left_mat o (L.on_cut Z) x (s₁.symm.mono_right l) L.disjoint]

end Word

variable {Γ : Type} [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H] {L : Label K P Γ H}

theorem commute_push_left {a : Bop K} (o : a.On L.allSitesᶜ) (γ) : Commute (L.push γ) (L.left a) := by
  refine LinearMap.ext fun s => Jets.Fun.ext fun z => ?_
  simp only [Module.End.mul_apply, Label.push_apply, (Jets.Off.of_on o (disjoint_compl_left.mono_right le_sup_right)).left_apply]
  exact ((L.on_move ..).commute o disjoint_compl_right).left_comm _

theorem intertwine {α : Type} {Q : Chart V} {M} {c : α → Bop K} (h : Mixes Q S M c) (R : Chart U) (d) (far : Disjoint S R.sites)
    (full : ordOp K (Q.tens R d) (fun _ => 1) = 1) {x y z} (a : Ordinary x)
    (b : Ordinary y) (e : ∀ᶠ i in σ.𝒰, ∀ m ∈ M i, m z ⊗ₖ 1 * x i = y i * m z ⊗ₖ 1) : c z * ordOp K (Q.tens R d) x = ordOp K (Q.tens R d) y * c z := by
  have k := h R d (fun _ : Bool => z) far (Spanned.of_ordinary (Λ := fun i => {v | v true = x i *ᵥ v false}) (y := fun t => bif t then x else fun _ => 1)
    (by simpa) (.of_forall fun i w => by ext; simp [mulVec, dotProduct, one_apply]))
  refine sub_eq_zero.1 (eq_zero_of_forall_rpow fun t => ?_)
  simpa [sub_eq_add_neg, mul_assoc, full] using k.size_le (t := t) (A := .univ) (q := fun t => bif t then fun _ => 1 else fun i => -y i) (by simp [b.neg]) 0
    (e.mono fun i e => by rintro _ ⟨m, n, v, l : _ = _, rfl⟩; simp [l, e m n, neg_mulVec])

include one in
theorem push_mat [Lower L.toJets] {d} (h : IsBoundedFunctionFamily q) (far : Disjoint L.sites R.sites) (γ : Γ) :
    L.push γ * mat L.toJets R d q = mat L.toJets R d (fun i u v z => q i u v (γ⁻¹ • z)) * L.push γ := by
  have act := (IsFoliation.leafAction (P := P) (H := H)).isFn γ⁻¹
  refine LinearMap.ext fun s => Jets.Fun.ext fun z => ?_
  simp only [Module.End.mul_apply, Label.push_apply, (mat_apply one h ..).1, (mat_apply one (h.comp act) ..).1, ← mul_assoc, ← ordOp_tens_comm _ _ d]
  have x := (h.ordinary L.toJets (γ⁻¹ • z)).submatrix (fun _ => .swap) fun _ => .swap
  have y := ((h.comp act).ordinary L.toJets z).submatrix (fun _ => .swap) fun _ => .swap
  refine congrArg (· * _) (intertwine (L.tame γ 0) R _ far (ordOp_eq_one.2 (chart_one_tens (ordOp_eq_one.1 L.chart_one) (ordOp_eq_one.1 one) _)) x y
    (h.isFn.exists.choose_spec.mono ?_))
  rintro i fn m ⟨f, a, e⟩
  have this (u v) : m (γ⁻¹ • z) * seriesToeplitzMatrix L.toJets i (Half.taylor (γ⁻¹ • z) (q i u v)) = seriesToeplitzMatrix L.toJets i (Half.taylor z fun z => q i u v (γ⁻¹ • z)) * m (γ⁻¹ • z) := by
    refine ext_of_mulVec_single fun w => ?_
    obtain ⟨𝕜, has, l⟩ := ((Coef.eventually_has (γ⁻¹ • z)).and (eventually_ge_atTop h.isFn.exists.choose)).exists
    have g : IsFn 𝕜 (monomialAt (γ⁻¹ • z) (L.deg i w)) := .prod fun v _ => ((isFn_coord v).sub (isFn_const (has v))).pow _
    rw [show Pi.single w 1 = L.jet i (γ⁻¹ • z) (monomialAt (γ⁻¹ • z) (L.deg i w)) by
        classical ext; simp [Jets.jet, MvPowerSeries.coeff_monomial, Pi.single_apply],
      ← mulVec_mulVec, ← mulVec_mulVec, toeplitz_taylor_mulVec_jet (fn u v) g, e 𝕜 _ g, e 𝕜 (_ * _) (((fn u v).mono l).mul g), smul_inv_smul,
      toeplitz_taylor_mulVec_jet ((fn u v).comp (act.mono bot_le)) (g := fun y => (f * _) (γ⁻¹ • y)) (((a.1.mono bot_le).mul g).comp (act.mono bot_le))]
    exact congrArg _ (funext fun _ => mul_left_comm ..)
  ext u v
  simpa [mul_apply, Fintype.sum_prod_type, one_apply, block] using congrFun₂ (this u.2 v.2) u.1 v.1

end

end SteinbergForms.Factor.Forms
