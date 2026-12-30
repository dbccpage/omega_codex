import Gln.GaussianModel.SteinbergForms.Local.RationalLines.RationalPeriodPoints
import Gln.GaussianModel.SteinbergForms.Local.RationalLines.Defs
import Gln.GaussianModel.SteinbergForms.Local.IdentityPrinciple

noncomputable section
namespace SteinbergForms.Local.Sections
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Theta
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {σ : Scale} {n : ℕ} {H Δ A S ι : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]}
  (𝒮 : Sections σ A toH mat) {k K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {T : Test k ι A} {g : ι → H} {o : Fin n} {R C η : ℝ} {c : ℕ → Cl}

variable {𝒮} in
abbrev Model.problem (M : 𝒮.Model S T g) (η : ℝ) : Local.Problem σ (Fin T.m) S := ⟨_, _, (M.mats · η)⟩

variable (R c) in
structure _root_.SteinbergForms.Local.Radii : Prop where
  le : (ℓ : ℝ)⁻¹ ≤ R
  lt : R < 1
  pow (k : ℕ) : ‖c k‖ ^ ℓ ^ k = R

theorem _root_.SteinbergForms.Local.exists_radii {Q : ℝ} (l : Q < 1) : ∃ R > Q, ∃ c, Radii R c := by
  obtain ⟨x, a, b⟩ := exists_norm_btwn Cl (lt_max_of_lt_right inv_p_pos) (max_lt l inv_p_lt)
  choose c e using fun k : ℕ => IsAlgClosed.exists_pow_nat_eq x (NeZero.pos (ℓ ^ k))
  exact ⟨_, (max_lt_iff.1 a).1, c, (max_lt_iff.1 a).2.le, b, fun k => by rw [← norm_pow, e]⟩

variable {𝒮} (R c C) in
structure OnLine (W : ℕ → Roots Cl → Tubes n) {g w} (M : ℕ → ℝ → 𝒮.Reader (A × ℝ) (Roots Cl) g w) : Prop where
  good (k D y) : ‖y‖ ≤ R → (M k D).Good y id (W k y) C D
  slow (k D j) : ∃ m, Sheets.IsSlowLine D m ∧ ∀ y, (M k D).mat y j = m ((root k y - 1) / c k)

theorem exists_onLine {U E r W} (h : Levels o U E r W) (ρ : Radii R c) : ∀ᶠ C in atTop, ∀ g w, ∃ M : ℕ → ℝ → 𝒮.Reader _ _ g w, OnLine R C c W M := by
  obtain ⟨C, C1, H⟩ := h.cut R ρ.lt
  have c0 (k) : (ℓ : ℝ)⁻¹ ≤ ‖c k‖ := le_of_pow_le_pow_left₀ (NeZero.ne (ℓ ^ k)) (norm_nonneg _)
    (ρ.pow k ▸ (pow_le_of_le_one inv_p_pos.le inv_p_lt.le (NeZero.ne _)).trans ρ.le)
  have p (k) := inv_p_pos.trans_le (c0 k)
  have I (k y) : ‖(root k y - 1) / c k‖ ≤ 1 ↔ ‖y‖ ≤ R := by
    rw [norm_div, div_le_one (p k), root, apply_le_iff (c0 k), ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne (ℓ ^ k)), norm_root_pow, ρ.pow]
  have onto (k) (w : Unit → Cl) (l : ∀ a, ‖w a‖ ≤ 1) : ∃ y : Roots Cl, ‖y‖ ≤ R ∧ ∀ a, (root k y - 1) / c k = w a := by
    obtain ⟨y, e⟩ := exists_apply_one (c := w () * c k + 1) (by
      grw [add_sub_cancel_right, norm_mul, l, one_mul]; exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (ℓ ^ k))).1 (ρ.pow k ▸ ρ.lt))
    have : (root k ((ℓ : ℚ_[ℓ]) ^ k • y) - 1) / c k = w () := by simp [root, NeZero.ne, e, norm_pos_iff.1 (p k)]
    exact ⟨_, (I k _).1 (this ▸ l ()), fun _ => this⟩
  have sat (k) : Saturated {y | ‖y‖ ≤ R} fun (_ : Unit) y => (root k y - 1) / c k := saturated_of_onto (fun _ y => (I k y).2) (onto k)
  filter_upwards [eventually_ge_atTop (2 * C + 1 + 1)] with C' l g w
  have X (k) := H k _ _ (sat k) (fun _ => id) (limits.congr (add_mem (limits.mul ((sat k).isMap.mem _ (Algebra.subset_adjoin ⟨(), rfl⟩)) (limits.const (toC (c k)))) (one_mem _))
    fun y _ => by simp [root, norm_pos_iff.1 (p k)])
  choose M sl G using fun k => (𝒮.readableOn (X k).1 (sat k) (X k).2 C1).mono l g w
  refine ⟨M, G, fun k D j => ?_⟩
  obtain ⟨-, t, a, i, s, e⟩ := sl k D j
  refine ⟨_, .of_slowOn i s fun w l => ?_, e⟩
  exact (onto k (fun _ => w) fun _ => l).imp fun y => .imp_right fun e => funext fun _ => e ()

variable {𝒮} [Finite ι] {U : ι → Roots Cl → Tubes n} {E : ι → ℚ_[ℓ] → GL (Fin n) ℚ_[ℓ]} {r : ι → ℝ} {W : ι → ℕ → Roots Cl → Tubes n}
  {M : ℕ → ℝ → 𝒮.Model (Roots Cl) T g} {F : ℚ_[ℓ] → 𝒮.Model Unit T g}

variable (o E r F) in
def AtGraphs : Prop := ∀ u ≠ 0, ∀ᶠ C in atTop, ∀ D, (F u).Good () (fun l => farTube (E l u).1 o (r l / ‖u‖)) C D

omit [Finite ι] in
variable (𝒮 T g o E) in
theorem exists_atGraphs (p : ∀ l, 0 < r l) : ∃ F : ℚ_[ℓ] → 𝒮.Model Unit T g, AtGraphs o E r F := by
  classical
  choose F G using fun (u : ℚ_[ℓ]) b => 𝒮.exists_far (g (T.label b)) (T.degree b) (E (T.label b) u) o (r := if u = 0 then 1 else r (T.label b) / ‖u‖)
    (by have := p (T.label b); split <;> positivity)
  refine ⟨F, fun u z => ?_⟩
  filter_upwards [eventually_all.2 fun b => eventually_ge_atTop (max 2 (r (T.label b) / ‖u‖))] with C l D b
  exact Reader.Good.mono (by simpa only [z, ite_false] using G u b D) (l b) le_rfl

def _root_.SteinbergForms.Local.clamp (h : ℝ) : ℝ := max (-(1 / 2)) (min h (1 / 2))

variable (K) in
theorem isLine (L : ∀ l, Levels o (U l) (E l) (r l) (W l)) (ρ : Radii R c) (h : ∀ b, OnLine R C c (W (T.label b)) (M · · b)) (f : AtGraphs o E r F) :
    ∀ᶠ i in atTop, ∀ η ∈ Icc (-(1 / 2) : ℝ) (1 / 2), IsLine K R i (fun k D => (M k D).problem η) fun u h => (F u).problem (η - clamp h) := by
  filter_upwards [eventually_all.2 fun l => (L l).graph,
    eventually_all.2 fun l => (tendsto_pow_atTop_nhds_zero_of_lt_one inv_p_pos.le inv_p_lt).eventually_le_const (L l).pos] with i gr sm η ⟨η0, η1⟩
  have big {u : ℚ_[ℓ]} (z : u ≠ 0) (a : ‖u‖ ≤ (ℓ : ℝ)⁻¹ ^ i) (l) : 1 ≤ r l / ‖u‖ := (one_le_div (norm_pos_iff.2 z)).2 (a.trans (sm l))
  have one := pow_le_one₀ (n := i) inv_p_pos.le inv_p_lt.le
  have cl {t : ℝ} (p : 0 < t) : 0 < clamp t ∧ clamp t ≤ 1 / 2 ∧ clamp (-t) = -clamp t := by unfold clamp; clear * - p; grind
  have G (k D y) (a : ‖y‖ ≤ R) : (M k D).Good y (W · k y) C D := fun b => (h b).good k D y a
  refine ⟨.of_forall fun k => ⟨c k, ρ.pow k, fun D j => ?_⟩, fun t p => ?_, fun t p u z a inn ε e => ?_⟩
  · obtain ⟨m, s, e⟩ := (h (T.factor j)).slow k D (T.site j, T.order j - η)
    have := s.onFactor (κ := fun b i => Fin (𝒮.dim (g (T.label b)) (T.degree b) (M k D b).level i)) (b := T.factor j)
    exact ⟨_, this, fun y => by simp only [Model.mats, tensor, e]⟩
  · obtain ⟨p, q, -⟩ := cl p
    obtain ⟨d, a, d0, d1⟩ := ((eventually_all.2 fun l => Ioo_mem_nhdsGT (L l).pos).and (Ioo_mem_nhdsGT one_pos)).exists
    refine ⟨d * clamp t / 8, by positivity, .of_forall fun k u lo hi ε e => ?_⟩
    have z : u ≠ 0 := fun z => (pow_pos inv_p_pos k).not_ge (by simpa [z] using lo)
    obtain ⟨C', gr, f, l⟩ := ((eventually_all.2 fun l => gr l u (hi.trans one) (big z hi l)).and ((f u z).and (eventually_ge_atTop C))).exists
    obtain ⟨V, m, N⟩ := 𝒮.compare K T e
    filter_upwards [N C', eventually_ge_atTop 0, eventually_ge_atTop (C' * clamp t / 4)] with θ N θ0 θC D θD y yR near Y
    have KD : 4 * θ / clamp t ≤ D := by
      have : 0 ≤ D := nonneg_of_mul_nonneg_right (θ0.trans θD) (by positivity)
      grw [div_le_iff₀ p, θD, d1]; nlinarith
    refine N (η := η - clamp t) (D := 4 * θ / clamp t) (by linarith) (by linarith) (by linarith) (by simp) (f _) ((G k D y yR).mono l KD)
      (fun l => (gr l k lo y _ (near.trans (p_rpow_le.2 (neg_le_neg ?_)))).1.covers m) Y
    have := (L l).pos
    grw [show C' ≤ 4 * θ / clamp t by rw [le_div_iff₀ p]; linarith, ← (a l).2.le]; apply le_of_eq; field_simp; ring
  obtain ⟨p, q, neg⟩ := cl p
  obtain ⟨C', nr, f, l⟩ := ((eventually_all.2 fun l => (L l).near u (a.trans one) (big z a l)).and ((f u z).and (eventually_ge_atTop C))).exists
  obtain ⟨V, m, N⟩ := 𝒮.compare K T e
  filter_upwards [N C', eventually_gt_atTop 0] with θ N θ0
  obtain ⟨δ, nr, δ0, δR⟩ := ((eventually_all.2 fun l => nr l (4 * θ / clamp t)).and (Ioo_mem_nhdsGT (inv_p_pos.trans_le ρ.le))).exists
  refine ⟨θ, θ0, δ, δ0, (eventually_all.2 nr).mono fun k nr => (eventually_ge_atTop (4 * θ / clamp t)).mono fun D KD y near => ?_⟩
  exact N (η' := η - clamp (-t)) (by linarith) (by linarith) (by linarith) (by simp [neg]) ((G k D y (by simpa using add_le (near.trans δR.le) inn.le)).mono l KD) (f _)
    fun l => (nr l y near).covers m

end SteinbergForms.Local.Sections
