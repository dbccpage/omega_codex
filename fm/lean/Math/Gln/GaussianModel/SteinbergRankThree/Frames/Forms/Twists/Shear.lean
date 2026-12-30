import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Twists.PoincareSeries

noncomputable section

namespace SteinbergRankThree.Lam.Twists
open GaussianFoundations Maass RankTwoForms Half Filter Function Wronskian IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝕜 : Coef} {φ φ' φ'' : Hs → Hs} {f : (Two → Hs) → Cl} {B r : ℝ≥0}

def shear (n : ℕ) (φ φ' : Hs → Hs) (f : (Two → Hs) → Cl) (z : Two → Hs) : Cl :=
  polyAt (φ' (z none)) (jetOf n (φ (z none)) fun y => f (update z leaf y)) (z leaf)

theorem shear_shear {m n} (l : m ≤ n) : shear m φ' φ'' (shear n φ φ' f) = shear m φ φ'' f := funext fun z => by
  simp only [shear, update_idem, update_self, update_of_ne (show none ≠ leaf from nofun)]
  exact congrArg (polyAt _ · _) (funext fun d => congrFun (jetOf_polyAt (n := n) ..) ⟨d.1, d.2.trans_le l⟩)

theorem isLinear_shear (h : IsFn 𝕜 φ) (h' : IsFn 𝕜 φ') (n) : IsLinear 𝕜 (shear n φ φ') where
  isFn {f} k := .sum fun d _ => (isFn_coeff_taylor (F := fun z y => f (update z leaf y)) (k.comp (isFn_update isFn_fst isFn_snd))
    (h.comp (isFn_apply none)) d.1).mul (.prod fun v _ => (((isFn_coord v).comp (isFn_apply leaf)).sub ((isFn_coord v).comp (h'.comp (isFn_apply none)))).pow _)
  add u v := funext fun z => by
    obtain ⟨_, u, v⟩ := ((u.eventually_slice z leaf).and (v.eventually_slice z leaf)).exists
    have := u.taylor_add v (φ (z none))
    rw [Pi.add_def] at this
    simp [shear, polyAt, jetOf, this, add_mul, Finset.sum_add_distrib]
  smul {c _} _ u := funext fun z => by
    obtain ⟨_, u⟩ := (u.eventually_slice z leaf).exists
    change polyAt _ (jetOf n _ (c • fun y => _)) _ = _
    simp only [polyAt, jetOf, u.taylor_smul]; simp [shear, polyAt, jetOf, mul_assoc, Finset.mul_sum]

theorem shear_le (h : IsFn 𝕜 f) {z} (b : ∀ y, spread (φ (z none)) y = 1 → ‖f (update z leaf y)‖₊ ≤ B) (l : height (φ (z none)) ≤ r)
    (l' : height (φ' (z none)) ≤ r) (k : height (z leaf) ≤ r) {m n} (o : m ≤ n) : ‖shear m φ φ' f z‖₊ ≤ B * (2 * r ^ 2) ^ n := by
  obtain ⟨_, a⟩ := (h.eventually_slice z leaf).exists
  have p := (one_le_height _).trans k
  have e : (2 * r)⁻¹ * height (φ (z none)) < 1 := by grw [l]; field_simp; norm_num
  refine nnnorm_sum_le_of_forall_le fun d _ => (nnnorm_monomial_le (r := (2 * r)⁻¹ * (2 * r ^ 2)) (fun v => ?_) _ d.1).trans ?_
  · exact (nnnorm_sub_le_of_le ((coord_le_height _ v).trans k) ((coord_le_height _ v).trans l')).trans_eq (by field_simp)
  rw [mul_pow, ← mul_assoc]
  refine mul_le_mul' ((a.cauchy e).1 (fun y m => b y (spread_eq_one_of_lt (lt_of_le_of_lt ?_ e))) _)
    (pow_le_pow_right₀ (one_le_mul one_le_two (one_le_pow₀ p)) (d.2.le.trans o))
  rw [mul_comm, ← nnnorm_coord_sub_eq]; gcongr; exact pi_nnnorm_le_iff.2 (disc_symm m)

theorem isOper_shear (h : IsFn 𝕜 φ) (h' : IsFn 𝕜 φ') (t) : IsOper fun i : σ => shear (expo t i) φ φ' := by
  refine ⟨⟨𝕜, .of_forall fun _ _ l => isLinear_shear (h.mono l) (h'.mono l) _⟩, fun R => ?_⟩
  obtain ⟨S, l⟩ := (h.prodMk h').exists_mapsTo R
  refine ⟨R ⊔ S, ((IsCount.expo t).pow_le_size (2 * (ℓ ^ (R ⊔ S)) ^ 2)).imp fun t h => h.mono fun i h 𝕜 f k z m => ?_⟩
  have q := region_mono (le_sup_left (b := S)) m
  have l := mem_region_prod.1 (region_mono (le_sup_right (a := R)) (l (mem_region_pi.1 m none)))
  simp only [mem_region_iff_height] at l
  exact (shear_le (B := 1) k.1 (fun y e => k.2 _ (update_mem_region q (mem_region_iff_height.2 (height_congr e ▸ l.1)))) l.1 l.2
    (mem_region_iff_height.1 (mem_region_pi.1 q _)) le_rfl).trans (by rwa [one_mul])

theorem shear_outer {f : Two → Hs → Cl} (h : IsFn 𝕜 (f leaf)) (n) :
    shear n φ φ' (outer f) = (shear n φ φ' fun z => f leaf (z leaf)) * fun z => f none (z none) := funext fun z => by
  have : (fun y => outer f (update z leaf y)) = f none (z none) • f leaf := by ext; simp [outer]
  simp only [shear, this, polyAt, jetOf, h.taylor_smul, Pi.mul_apply, update_self, Finset.sum_mul]
  simp [mul_comm (f none _), mul_right_comm _ (f none _)]

variable (L : Cuts K (Two → Hs) (Two → G)) {y : Hs} {t τ : ℝ}

def sheared (y : Hs) (t : ℝ) : L.End := L.app fun i => shear (expo t i) (fun z => z) fun _ => y

theorem isOper_sheared (y : Hs) (t) : IsOper fun i : σ => shear (expo t i) (fun z => z) fun _ => y :=
  let ⟨_, h⟩ := (Coef.eventually_has y).exists; isOper_shear isFn_id (isFn_point h) t

theorem app_shear_mul (h : IsFn 𝕜 φ) (h' : IsFn 𝕜 φ') (h'' : IsFn 𝕜 φ'') (l : τ ≤ t) :
    (L.app fun i => shear (expo τ i) φ' φ'') * (L.app fun i => shear (expo t i) φ φ') = L.app fun i => shear (expo τ i) φ φ'' := by
  rw [← L.app_comp (isOper_shear h' h'' τ) (isOper_shear h h' t)]
  exact L.app_congr ((isOper_shear h' h'' τ).comp (isOper_shear h h' t)) (isOper_shear h h'' τ) ((scaledExponent_mono l).mono fun _ l _ _ => shear_shear l)

theorem along_eq (φ : Hs → Hs) (t) : L.along leaf (fun z => φ (z none)) t = L.app fun i => shear (expo t i) φ φ := by
  unfold Cuts.along shear taylorAlong; simp only [taylorPoly_eq]

theorem sheared_mul_graph (y t) : sheared L y t * L.along leaf (· none) t = sheared L y t := by
  obtain ⟨_, h⟩ := (Coef.eventually_has y).exists
  rw [along_eq L fun z => z, sheared, app_shear_mul L isFn_id isFn_id (isFn_point h) le_rfl]

theorem mul_sheared (l : τ ≤ t) : L.along leaf (fun _ => y) τ * sheared L y t = sheared L y τ := by
  obtain ⟨_, h⟩ := (Coef.eventually_has y).exists
  rw [along_eq L fun _ => y, sheared, sheared, app_shear_mul L isFn_id (isFn_point h) (isFn_point h) l]

theorem sheared_dvd (y t) : ∃ A, L.along leaf (fun _ => y) t = sheared L y t * A := by
  obtain ⟨_, h⟩ := (Coef.eventually_has y).exists
  rw [along_eq L fun _ => y, ← app_shear_mul L (isFn_point h) isFn_id (isFn_point h) le_rfl, sheared]; exact ⟨_, rfl⟩

theorem root_mul_sheared (x y c t) :
    L.along none (fun _ => x) c * sheared L y t * L.along none (fun _ => x) c = L.along none (fun _ => x) c * sheared L y t := by
  have a := isOper_at (σ := σ) (none : Two) x c
  have b := isOper_sheared (σ := σ) y t
  obtain ⟨𝕜, h⟩ := (Coef.eventually_has y).exists
  rw [sheared, Cuts.along, ← L.app_comp a b, ← L.app_comp (a.comp b) a]
  refine app_ext ((a.comp b).comp a) (a.comp b) ((at_outer (none : Two) x c).mono fun i e f k => ?_)
  have F (a) : IsFn 𝕜 fun z : Two → Hs => f a (z a) := ((k a).mono bot_le).comp (isFn_apply a)
  rw [e _ _ (k _), shear_outer (k _), shear_outer (𝕜 := ⊥) (by simpa using k _),
    ← taylorAlong_mul (fun _ _ => rfl) ((isLinear_shear isFn_id (isFn_point h) _).isFn (F _)) (F none)]
  congr 2

theorem box_sheared {x : Two → Hs} {a b : Two → ℝ} (p : 0 ≤ a none) (q : 0 ≤ t) (l : a none ≤ b none) (k : a none + t ≤ b leaf) (s) :
    box L x a (sheared L y t (box L (fun _ => x none) b s)) = box L x a (sheared L y t s) := by
  have root : box L x a * sheared L y t * L.along none (fun _ => x none) (a none) = box L x a * sheared L y t := by
    rw [← box_mul_at none le_rfl, mul_assoc _ (L.along ..), mul_assoc, root_mul_sheared]
  have e := Cuts.graph_mul_box (L := L) (γ := 1) (y := x none) (a := none) (b := leaf) nofun p q
  simp only [one_smul] at e
  replace e := congrArg (box L x a * sheared L y t * ·) e
  simp only [← mul_assoc, root, mul_assoc _ (sheared ..) (L.along leaf (· none) t), sheared_mul_graph] at e
  have := mul_box (X := box L x a * sheared L y t) (y := fun _ => x none) (t := pair (a none) (a none + t)) (Option.rec root fun _ => e.symm)
  refine LinearMap.congr_fun (?_ : box L x a * sheared L y t * box L _ b = box L x a * sheared L y t) s
  rw [← this, mul_assoc, box_mul_box (t := pair (a none) (a none + t)) (Option.rec l fun _ => k)]

variable {L}

theorem box_mul_leaf : box L (fun _ => y) (pair t τ) * L.along leaf (fun _ => y) τ = box L (fun _ => y) (pair t τ) := box_mul_at (t := pair t τ) leaf le_rfl

theorem only_sheared (Z s) : L.only Z (sheared L y t s) = sheared L y t (L.only Z s) := L.only_app Z (isOper_sheared y t) s

theorem fills_sheared {Z s} (p : 0 ≤ t) (h : Fills L Z (box L (fun _ => y) (pair (2 * t) (2 * t))) s) :
    Fills L Z (box L (fun _ => y) (pair t t)) (sheared L y t s) := fun u => by
  obtain ⟨A, e⟩ := sheared_dvd L y t
  refine (h (A u)).imp fun c h => ?_
  have k := box_sheared L (x := fun _ => y) (y := y) (a := pair t t) (b := pair (2 * t) (2 * t)) p p (by simp; linarith) (two_mul t).ge
  simp only [← map_smul] at h ⊢
  rw [← k, only_box, only_sheared, h, ← only_sheared, ← only_box, k, ← Module.End.mul_apply _ A, ← e, ← Module.End.mul_apply (box ..),
    box_mul_leaf]

end SteinbergRankThree.Lam.Twists
