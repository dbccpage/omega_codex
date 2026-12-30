import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.Koszul
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.SectionGrowth

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset
open SteinbergRankThree.Picard (IsTimes)
open Minors (spare isMetric_spare)

noncomputable section

theorem taylorPoly_le_near [SteinbergRankThree.Datum] {m 𝕜 B} {f : Hs m → Cl} (fn : IsFn 𝕜 f) {x} (h : ∀ y, spread x y = 1 → ‖f y‖₊ ≤ B) (n z) :
    ‖taylorPoly n x f z‖₊ ≤ B * (ℓ * height x ^ 2 * height z) ^ n := IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => by
  have p := mul_pos ell_pos (height_pos x)
  have l : height x * (ℓ * height x)⁻¹ < 1 := (mul_inv_lt_iff₀ p).2 (by simpa using lt_mul_of_one_lt_left (height_pos x) one_lt_ell)
  have c := (fn.cauchy ((mul_comm ..).trans_lt l)).1 (fun y k => h y (spread_eq_one_of_lt (lt_of_le_of_lt
    (mul_le_mul_right (by rw [← nnnorm_coord_sub, ← nnnorm_neg, neg_sub]; exact pi_nnnorm_le_iff.2 k) _) l))) d.1
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos p _)] at c
  have e : ‖coord z - coord x‖₊ ≤ height x * height z := nnnorm_coord_sub z x ▸ pi_nnnorm_le_iff.2 fun i =>
    SteinbergRankThree.Picard.ultra_sub (le_mul_of_one_le_of_le (one_le_height x) (z.vec_le_height i)) (le_mul_of_le_of_one_le (x.vec_le_height i) (one_le_height z))
  refine (nnnorm_monomial_le (fun v => (nnnorm_le_pi_nnnorm (coord z - coord x) v).trans e) ..).trans ?_
  grw [SteinbergRankThree.jetOf, c, ← pow_le_pow_right₀ (one_le_mul (one_le_mul one_lt_ell.le (one_le_pow₀ (one_le_height x))) (one_le_height z)) d.2.le]
  exact le_of_eq (by ring)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Type} [Fintype V]

def tower (A : V → Fin 2 → ℕ) (z : V → Hs₂) : ℝ≥0 := ∏ v, ∏ j, height (z v j) ^ A v j

theorem one_le_tower (A) (z : V → Hs₂) : 1 ≤ tower A z := one_le_prod fun _ _ => one_le_prod fun _ _ => one_le_pow₀ (one_le_height _)

variable (w : V → Width) (A : V → Fin 2 → ℕ) (u : ℝ)

def grown (i : σ) (g : V → LeafGroup) (z : V → Hs₂) : ℝ≥0 := spare w i g z * tower A z ^ expo u i

theorem isNef_grown : IsNef (grown (σ := σ) w A u) := (Minors.nef_spare w).mul (IsNef.power (.prod fun v _ => .prod fun j _ =>
  (((nef_height ⊥).comp ((isFn_apply j).comp (isFn_apply (A := fun _ => Hs₂) v))).isNef).pow _) (.expo u))

variable (L : Cuts K (V → Hs₂) (V → LeafGroup))

def tame : L.Sub := .span _ {s | L.Le s (grown w A u)}

variable [DecidableEq V] (e : Edge V) (δ : D'ˣ) (t : Width)

abbrev jets : L.End := L.app (Diag.both e.slot (fun j z => e.base δ z j) t 0)

def loss (i : σ) (z : V → Hs₂) : ℝ≥0 := ∏ j, (ℓ * height (e.base δ z j) ^ 2 * height (z e.tip j)) ^ expo (t j) i

def degrees (p : Fin 2 → ℕ) (v : V) (j : Fin 2) : ℕ := e.deg v * (2 * (m + 3) * p j)

variable {w A u L e δ t} {s : L.Fun} {ρ τ : σ → (V → LeafGroup) → (V → Hs₂) → ℝ≥0}

theorem le_jets (h : e.start ≠ .inl e.tip) (l : L.Le s ρ) (w : IsWeight ρ) (k : ∀ R, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region _ R, ∀ y : Hs₂,
    (∀ j, spread (e.base δ z j) (y j) = 1) → ρ i g (update z e.tip y) * loss e δ t i z ≤ τ i g z) : L.Le (jets L e δ t s) τ := by
  obtain ⟨𝕜, fn⟩ := e.exists_isFn
  replace fn : IsFn 𝕜 (e.base δ) := isFn_pair_smul fn _
  refine l.app w ((Diag.isBox h δ).isOper t 0) ((eventually_ge_atTop 𝕜).mono fun 𝕜' le R ε p => ?_)
  obtain ⟨R', maps⟩ := fn.exists_mapsTo R
  refine ⟨R ⊔ R', (k R).mono fun i k g m f b z r => le_mul_of_one_le_of_le (one_le_size.2 p.le) ?_⟩
  have pos : 0 < loss e δ t i z := prod_pos fun _ _ => pow_pos (mul_pos (mul_pos ell_pos (pow_pos (height_pos _) _)) (height_pos _)) _
  obtain ⟨_, x⟩ := ((e.slot 1).eventually_slice (((e.slot 0).isLinear ((isFn_apply 0).comp (fn.mono le)) (expo (t 0) i)).isFn b.1) z).exists
  refine (taylorPoly_le_near (B := τ i g z / loss e δ t i z * (ℓ * height (e.base δ z 0) ^ 2 * height (z e.tip 0)) ^ expo (t 0) i) x (fun y₁ a₁ => ?_) ..).trans_eq ?_
  · obtain ⟨_, x⟩ := ((e.slot 0).eventually_slice b.1 ((e.slot 1).set z y₁)).exists
    refine (taylorPoly_le_near (B := τ i g z / loss e δ t i z) x (fun y₀ a₀ => ?_) ..).trans_eq (by simp [Edge.slot, Slot.pi, e.base_update h])
    have near : ∀ j, spread (e.base δ z j) (![y₀, y₁] j) = 1 := Fin.forall_fin_two.2 ⟨by simpa [Edge.slot, Slot.pi, e.base_update h] using a₀, a₁⟩
    rw [show (e.slot 0).set ((e.slot 1).set z y₁) y₀ = update z e.tip ![y₀, y₁] by
      simp only [Edge.slot, Slot.comp, Slot.pi, update_self, update_idem]; congr 1; funext j; fin_cases j <;> simp]
    refine (b.2 _ (update_mem_region (region_mono le_sup_left r) (mem_region_pi.2 fun j => ?_))).trans ((le_div_iff₀ pos).2 (k g m z r _ near))
    rw [mem_region_iff_height, ← height_congr (near j)]; exact mem_region_iff_height.1 (region_mono le_sup_right (mem_region_pi.1 (maps r) j))
  · rw [mul_assoc]; exact (congrArg _ (Fin.prod_univ_two _).symm).trans (div_mul_cancel₀ _ pos.ne')

theorem exists_loss {a} (h : e.start = .inl a) (δ) {p : Fin 2 → ℕ} (l : ∀ j, w e.tip j ≤ p j * u) (k : ∀ j, t j ≤ p j * u) : ∃ c, ∀ᶠ i : σ in σ.𝒰, ∀ g z (y : Hs₂),
    (∀ j, spread (e.base δ z j) (y j) = 1) → spare w i g (update z e.tip y) * loss e δ t i z ≤ size c i * grown w (degrees e p) u i g z := by
  choose d move using fun j => Diag.exists_height_smul (unitMat δ j)
  refine ((IsCount.expo (σ := σ) u).pow_le_size (∏ j, ((ℓ : ℝ≥0) ^ (d j + 1)) ^ ((m + 3) * p j))).imp fun c big => ?_
  filter_upwards [big, eventually_all.2 fun j => (scaledExponent_mono (l j)).and ((scaledExponent_mono (k j)).and (eventually_exponent_nat_mul (p j) u))] with i big le g z y near
  let X (j) : ℝ≥0 := ℓ ^ (d j + 1) * (height (z a j) * height (z e.tip j)) ^ 2
  have top (j) : ℓ * (height (e.base δ z j) * height (z e.tip j)) ≤ X j := by
    simp only [Edge.base, h, Sum.elim_inl, Pi.smul_apply', X]; grw [move]
    exact (le_mul_of_one_le_right' (one_le_height (z e.tip j))).trans_eq (by ring)
  have top' (j) := (le_mul_of_one_le_left' one_lt_ell.le).trans (top j)
  have one (j) : 1 ≤ X j := (one_le_mul (one_le_height _) (one_le_height _)).trans (top' j)
  have x : spare w i g (update z e.tip y) ≤ spare w i g z * ∏ j, (X j ^ (m + 1)) ^ (p j * expo u i) := by
    simp only [spare, piWeight, ← prod_erase_mul univ _ (mem_univ e.tip), update_self, mul_assoc]
    refine mul_le_mul' (prod_congr rfl fun v n => by rw [update_of_ne (ne_of_mem_erase n)]).le ((Finset.prod_le_prod fun j _ => ?_).trans_eq prod_mul_distrib)
    grw [← (le j).2.2, ← pow_le_pow_right₀ (one_le_pow₀ (one j)) (le j).1, ← mul_pow, ← canon_congr (near j)]; gcongr
    grw [← top', mul_pow, ← canon_le, ← inv_canon_le, mul_left_comm, mul_inv_cancel₀ (canon_ne_zero _), mul_one]
  have y : loss e δ t i z ≤ ∏ j, (X j ^ 2) ^ (p j * expo u i) := Finset.prod_le_prod fun j _ => by
    grw [← (le j).2.2, ← pow_le_pow_right₀ (one_le_pow₀ (one j)) (le j).2.1]; gcongr
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul' (top j) ((le_mul_of_one_le_right' (one_le_height _)).trans (top' j))).trans (sq _).ge)
  have : tower (degrees e p) z = ∏ j, (height (z a j) * height (z e.tip j)) ^ (2 * (m + 3) * p j) := Finset.prod_comm.trans <| prod_congr rfl fun j _ => by
    simp only [degrees, pow_mul _ (e.deg _), prod_pow]; simp only [Edge.deg, pow_add, prod_mul_distrib]; simp [h]
  grw [x, y, ← big, grown, this]; simp only [X, Fin.prod_univ_two]; exact le_of_eq (by ring)

theorem jets_mem_tame {a} (h : e.start = .inl a) (n : e.start ≠ .inl e.tip) {p : Fin 2 → ℕ} (l : ∀ j, w e.tip j ≤ p j * u) (k : ∀ j, t j ≤ p j * u)
    {L : Label K (V → Hs₂) (V → Γ) (V → LeafGroup)} {s} (m : s ∈ L.sections (bundle w)) {Z} (z : MeasurableSet Z) :
    L.only Z (jets L.toCuts e δ t s) ∈ tame w (degrees e p) u L.toCuts := by
  obtain ⟨b, le⟩ := Label.exists_le_of_mem m (isMetric_spare w) (keeps_bundle w)
  obtain ⟨c, k⟩ := exists_loss (σ := σ) h δ l k
  refine mem_span_le.2 ⟨b + c, Le.only (le_jets n le ((IsMetric.size b).mul (isMetric_spare w)).1 fun _ => k.mono fun i k g _ z _ y near => ?_) z
    fun _ => .of_forall fun _ _ _ _ _ => le_rfl⟩
  grw [mul_assoc, k g z y near, size_add, mul_assoc]

theorem jets_times (h : e.start ≠ .inl e.tip) {f} (k : IsTimes f) (off : ∀ (i : σ) g z y, f i g (update z e.tip y) = f i g z) (s) :
    jets L e δ t (L.times f s) = L.times f (jets L e δ t s) := by
  have this (j s) : (e.slot j).along L (e.base δ · j) (t j) (L.times f s) = L.times f ((e.slot j).along L (e.base δ · j) (t j) s) := by
    refine (LinearMap.congr_fun (k.commute_times_app ((e.isAxis h δ j).isOper _) fun g => .of_forall fun i φ fn => funext fun z => ?_).eq s).symm
    obtain ⟨_, l, m, u⟩ := ((Coef.eventually_has (e.base δ z j)).and ((Coef.eventually_mem (f i g z)).and ((e.slot j).eventually_slice fn z))).exists
    exact .trans (congrArg (taylorPoly _ _ · _) (funext fun y => congrArg (· * _) (off ..))) (congrFun ((isLinear_taylorPoly l _).smul m u) _)
  simp only [jets, (Diag.isBox h δ).app_eq, this]

end

end SteinbergForms.Lam.Graphs
