import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.NearbyBuildingPoint
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.ApproximateCombinations

namespace SteinbergForms.Factor.Forms

open SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Finset Topology
open SteinbergRankThree (Jet jetOf monomialAt)
open scoped NNReal MatrixGroups Pointwise

noncomputable section

variable [SteinbergRankThree.Datum] {P : Type} [Leaf P] {𝕜 : Coef} {m k R R' : ℕ} {f : Hs m → Cl}

theorem eventually_maps {B : Set SL(m + 1, ℚ_[ℓ])} (c : IsCompact B) (R) : ∀ᶠ R' in atTop, ∀ h ∈ B, ∀ z ∈ region (Hs m) R, h • z ∈ region (Hs m) R' := by
  obtain ⟨K, k⟩ := exists_spread_le (c.image Matrix.SpecialLinearGroup.continuous_toGL) R
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_ell).eventually_ge_atTop (K * ℓ ^ R)] with R' l h i z r
  exact mem_region_iff_height.2 ((height_le_spread z _).trans ((mul_le_mul' (k _ ⟨h, i, rfl⟩ z r) (mem_region_iff_height.1 r)).trans l))

variable (m) in
theorem near_one (R) {ρ : ℝ≥0} (p : 0 < ρ) : ∀ᶠ ε : SL(m + 1, ℚ_[ℓ]) in 𝓝 1, ∀ z ∈ region (Hs m) R,
    ε • z ∈ disc z ρ ∧ ε • z ∈ region (Hs m) R ∧ ∀ k f, ‖slash k ε.toGL f z‖₊ = ‖f (ε • z)‖₊ := by
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt (lt_min p (pow_pos (inv_pos.2 ell_pos) (R + 1))) ((ℓ : ℝ≥0) ^ R * ℓ ^ R)
  have this (i) := (Continuous.tendsto' (f := fun ε : SL(m + 1, ℚ_[ℓ]) => ‖ε.1 i - (1 : Matrix _ _ ℚ_[ℓ]) i‖₊)
    (((continuous_apply i).comp (continuous_induced_dom (f := fun ε : SL(m + 1, ℚ_[ℓ]) => ε.1))).sub continuous_const).nnnorm 1 0 (by simp)).eventually_le_const p
  filter_upwards [eventually_all.2 this] with ε h z r
  have top := mem_region_iff_height.1 r
  have a (i) : ‖z.form (ε.toGL i) - z.vec i‖₊ ≤ ℓ ^ R * δ := by
    rw [← z.form_one, ← map_sub]; exact (z.form_le_height _).trans (mul_le_mul' top (h i))
  have b : ‖z.factor ε.toGL - 1‖₊ ≤ ℓ ^ R * δ := z.vec_last ▸ a _
  have c : (ℓ : ℝ≥0) ^ R * δ ≤ ℓ ^ R * ℓ ^ R * δ := by rw [mul_assoc]; exact le_mul_of_one_le_left' (one_le_pow₀ one_lt_ell.le)
  have one : ‖z.factor ε.toGL‖₊ = 1 := (nnnorm_eq_of_sub_lt (by
    simpa using ((b.trans c).trans_lt l).trans_le (inf_le_of_right_le (pow_le_one' inv_ell_le _)))).trans nnnorm_one
  have d : ε • z ∈ disc z _ := fun i => le_trans (by
    rw [Hs.coord_eq, Hs.coord_eq, Hs.sl_smul, Hs.vec_smul, inv_mul_eq_div, div_sub' (by simp), nnnorm_div, one, div_one, ← sub_sub_sub_cancel_right _ _ (z.vec i.castSucc),
      ← sub_one_mul]
    exact nnnorm_sub_le_of_le ((a _).trans c) (by grw [nnnorm_mul, b, z.vec_le_height, top, mul_right_comm])) l.le
  exact ⟨disc_mono inf_le_left d, disc_subset_region r (inv_pow_mul_height_lt r R.lt_add_one) (disc_mono inf_le_right d), by simp [slash, one, Hs.sl_smul]⟩

variable (m 𝕜) in
abbrev sect (k R : ℕ) := Sec 𝕜 (region (Hs m) R) fun z => canon z ^ k

theorem slashLin_eq (k γ) (f : Hs m → Cl) : slashLin k γ f = slash k γ f := funext fun _ => by simp

theorem slash_le {c} {h : SL(m + 1, ℚ_[ℓ])} {z} : ‖slash k h.toGL f z‖₊ ≤ c * canon z ^ k ↔ ‖f (h • z)‖₊ ≤ c * canon (h • z) ^ k := by
  rw [nnnorm_slash, mul_le_mul_iff_left₀ (by simp), div_le_iff₀ (by simp)]; rfl

theorem slash_mem {h : SL(m + 1, ℚ_[ℓ])} (a : f ∈ sect 𝕜 m k R') (b : ∀ z ∈ region (Hs m) R, h • z ∈ region (Hs m) R') : slash k h.toGL f ∈ sect 𝕜 m k R :=
  ⟨isFn_slash a.1 _ _, fun z r => by simpa using (slash_le (c := 1)).2 (by simpa using a.2 _ (b z r))⟩

theorem canon_le_pow {z} (r : z ∈ region (Hs m) R) : canon z ≤ ℓ ^ (R * (m + 1)) := by grw [canon_le, mem_region_iff_height.1 r, pow_mul]

theorem sect_le : sect 𝕜 m k R ≤ Sec 𝕜 (region _ R) fun _ => (ℓ ^ (R * (m + 1))) ^ k := Sec_mono le_rfl fun _ r => pow_le_pow_left' (canon_le_pow r) _

variable (m) in
theorem exists_orbit_bound (o : 1 ≤ R) : ∃ C : ℕ, ∀ y ∈ region (Hs m) R, ∀ M R₁ : ℕ, ∃ B : Set SL(m + 1, ℚ_[ℓ]), IsCompact B ∧ ∀ᶠ R₂ in atTop, ∀ 𝕜 k,
    ∀ f ∈ sect 𝕜 m k R₂, (∀ h ∈ B, ‖slash k h.toGL f y‖₊ ≤ ((ℓ : ℝ≥0)⁻¹ ^ (M + C)) ^ k) →
      ∀ z ∈ region (Hs m) R₁, ‖f z‖₊ ≤ ((ℓ : ℝ≥0)⁻¹ ^ M) ^ k * canon z ^ k := by
  obtain ⟨C, three⟩ := small_of_translates (Hs m) R one_pos
  obtain ⟨c, e⟩ : ∃ c, c = (R + 1) * (m + 1) := ⟨_, rfl⟩
  refine ⟨C * (2 * c + 1), fun y ry M => ?_⟩
  induction M with
  | zero => exact fun R₁ => ⟨∅, by simp, (eventually_ge_atTop R₁).mono fun _ l _ _ f h _ z r => by simpa using h.2 z (region_mono l r)⟩
  | succ M ih =>
    intro R₁
    obtain ⟨S, s, proper⟩ := exists_isCompact (m := m) (R₁ ⊔ 1)
    obtain ⟨R', maps⟩ := (eventually_maps s.inv (R + 1)).exists
    obtain ⟨B, b, ih⟩ := ih R'
    refine ⟨_, b.union (s.inv.mul isCompact_transl), ih.mono fun R₂ ih 𝕜 k f h small z r => ?_⟩
    obtain ⟨γ, ch⟩ := exists_smul_mem_chamber z
    replace ch := chamber_subset ch
    have i := Set.inv_mem_inv.2 (proper γ z (region_mono le_sup_left r) (region_mono le_sup_right ch))
    replace ih := ih 𝕜 k f h fun h i => (small h (.inl i)).trans (pow_le_pow_left' (pow_le_pow_right_of_le_one' inv_ell_le (by omega)) _)
    have := three y ry 𝕜 ((2 * c + 1) * k) (((ℓ : Cl) ^ c / ℓ ^ M) ^ k • slash k (γ⁻¹).toGL f)
      (smul_mem_sec (ρ := fun z => ((ℓ : ℝ≥0)⁻¹ ^ M) ^ k * canon z ^ k) (τ := 1) (pow_mem (div_mem (pow_mem (natCast_mem ..) _) (pow_mem (natCast_mem ..) _)) _) ⟨isFn_slash h.1 _ _, fun x r => slash_le.2 (ih _ (maps _ i x r))⟩ fun x r => by
        grw [canon_le_pow r, ← e, nnnorm_pow, ← mul_pow, ← mul_pow]
        exact pow_le_one' (le_of_eq (by simp; field_simp [ell_pos.ne'])) _)
      (fun a l x _ eq => ?_) _ (region_mono o ch)
    · rw [← inv_smul_smul γ z, ← slash_le]
      rw [Pi.smul_apply, nnnorm_smul, ← le_div_iff₀' (by have := ell_pos; simp; positivity)] at this
      have l : ((ℓ : ℝ≥0) ^ c)⁻¹ ≤ canon (γ • z) := inv_le_of_inv_le₀ (by simp) (by
        grw [inv_canon_le, mem_region_iff_height.1 (region_mono (Nat.le_add_left 1 R) ch), e, pow_mul])
      grw [this, ← l]; exact le_of_eq (by simp [div_pow]; field_simp [ell_pos.ne']; ring)
    obtain rfl : x = transl a • y := coord_injective (funext fun i => sub_left_inj.1 ((eq i).trans (coord_transl a y i).symm))
    have := small _ (.inr (Set.mul_mem_mul i ⟨a, mem_closedBall_zero_iff.2 l, rfl⟩))
    rw [map_mul, slash_mul, slash_transl] at this
    grw [Pi.smul_apply, nnnorm_smul, this]; exact le_trans (le_of_eq (by simp [div_pow]; field_simp [ell_pos.ne']; ring))
      (mul_le_of_le_one_left' (pow_le_one' inv_ell_le ((c + 1) * k)))

theorem exists_orbit_net {B : Set SL(m + 1, ℚ_[ℓ])} (c : IsCompact B) {y} (ry : y ∈ region (Hs m) R) (k) {δ : ℝ≥0} (p : 0 < δ) :
    ∃ S : Finset SL(m + 1, ℚ_[ℓ]), ↑S ⊆ B ∧ ∀ 𝕜 f, (∀ h ∈ S, slash k h.toGL f ∈ sect 𝕜 m k R ∧ ‖slash k h.toGL f y‖₊ ≤ δ) →
      ∀ h ∈ B, ‖slash k h.toGL f y‖₊ ≤ δ := by
  obtain ⟨s, ps, small⟩ := exists_pos_mul_lt p (((ℓ : ℝ≥0) ^ (R * (m + 1))) ^ k)
  obtain ⟨U, near, o, one⟩ := eventually_nhds_iff.1 (near_one m R (mul_pos (pow_pos (inv_pos.2 ell_pos) (R + 1)) (lt_min one_pos ps)))
  obtain ⟨S, sub, cover⟩ := c.elim_nhds_subcover (· • U) fun h _ => (o.smul h).mem_nhds ⟨1, one, mul_one h⟩
  refine ⟨S, sub, fun 𝕜 f l h i => ?_⟩
  obtain ⟨g, j, ε, n, eq : g * ε = h⟩ := Set.mem_iUnion₂.1 (cover i)
  obtain ⟨d, -, e⟩ := near ε n y ry
  obtain ⟨u, l⟩ := l g j
  have v := inv_pow_mul_height_lt ry R.lt_add_one
  rw [← eq, map_mul, slash_mul, e]
  generalize slash k g.toGL f = f at u l
  rw [← sub_add_cancel (f _) (f y)]
  exact nnnorm_add_le_of_le ((u.1.nnnorm_sub_le v (fun x i => (sect_le u).2 x (disc_subset_region ry v i)) inf_le_left d).trans
    ((mul_le_mul_right inf_le_right _).trans small.le)) l

variable (m) in
theorem exists_atoms (o : 1 ≤ R) : ∃ C > (0 : ℝ≥0), ∀ y ∈ region (Hs m) R, ∀ R₁, ∀ θ > (0 : ℝ≥0), ∃ B : Set SL(m + 1, ℚ_[ℓ]), IsCompact B ∧
    ∀ᶠ R₂ in atTop, ∀ (𝕜 : Coef) k, 𝕜.Has y → ∃ (S : Finset SL(m + 1, ℚ_[ℓ])) (b : _ → Hs m → Cl), ↑S ⊆ B ∧
      (∀ h, b h ∈ Sec 𝕜 (region _ R₁) fun z => C ^ k * canon z ^ k) ∧
        ∀ f ∈ sect 𝕜 m k R₂, f - ∑ h ∈ S, slash k h.toGL f y • b h ∈ Sec 𝕜 (region _ R₁) fun z => θ ^ k * canon z ^ k := by
  obtain ⟨C, bd⟩ := exists_orbit_bound m o
  refine ⟨ℓ ^ C, pow_pos ell_pos _, fun y ry R₁ θ p => ?_⟩
  obtain ⟨M, l⟩ := exists_pow_lt_of_lt_one p (inv_lt_one_of_one_lt₀ one_lt_ell)
  obtain ⟨B, c, bd⟩ := bd y ry M R₁
  refine ⟨B, c, (bd.and (eventually_maps c R)).mono fun R₂ ⟨bd, maps⟩ 𝕜 k has => ?_⟩
  obtain ⟨S, sub, net⟩ := exists_orbit_net c ry k (pow_pos (pow_pos (inv_pos.2 ell_pos) (M + C)) k)
  obtain ⟨ψ, e⟩ : ∃ ψ : SL(m + 1, ℚ_[ℓ]) → (Hs m → Cl) →ₗ[Cl] Cl, ∀ h f, ψ h f = slash k h.toGL f y :=
    ⟨fun h => slash k h.toGL 1 y • .proj (h.toGL • y), by simp [slash]⟩
  have pivot := @exists_pivots _ _ _ _ _ _ (sect 𝕜 m k R₂) S ψ ((ℓ ^ (M + C)) ^ k) (by simp [pow_mem])
  simp only [e] at pivot
  obtain ⟨b, x, z⟩ := pivot
    (fun h i => ⟨_, fun f a => have := slash_mem a (maps h (sub i)); ⟨this.1.apply_mem has, this.2 y ry⟩⟩)
    (N := Sec 𝕜 (region (Hs m) R₁) fun z => ((ℓ : ℝ≥0)⁻¹ ^ M) ^ k * canon z ^ k) fun f a l => ⟨a.1, bd 𝕜 k f a
      (net 𝕜 f fun h i => ⟨slash_mem a (maps h (sub i)), by simpa using l h i⟩)⟩
  refine ⟨S, b, sub, fun h => ?_, fun f a => Sec_mono le_rfl (fun _ _ => by grw [l]) (z f a)⟩
  rw [← inv_smul_smul₀ (pow_ne_zero k (pow_ne_zero (M + C) ell_ne_zero)) (b h)]
  exact smul_mem_sec (by simp [pow_mem]) (x h) fun _ _ => le_of_eq (by simp; field_simp [ell_pos.ne']; ring)

variable (𝕜) in
def fine (R : ℕ) (Y : Set P) (μ L : ℝ≥0) : Set (P → Cl) := {A | (A ∈ Sec 𝕜 (region P R) fun _ => L) ∧ ∀ z ∈ Y, ‖A z‖₊ ≤ μ}

theorem fine_mono {Y : Set P} {μ L μ' L'} (a : μ ≤ μ') (b : L ≤ L') : fine 𝕜 R Y μ L ⊆ fine 𝕜 R Y μ' L' := fun _ h =>
  ⟨Sec_mono le_rfl (fun _ _ => b) h.1, fun z r => (h.2 z r).trans a⟩

theorem mul_mem_fine {Y : Set P} {μ L c A B} (s : Y ⊆ region P R) (a : A ∈ Sec 𝕜 (region P R) fun _ => c) (b : B ∈ fine 𝕜 R Y μ L) :
    A * B ∈ fine 𝕜 R Y (c * μ) (c * L) := ⟨mul_mem_Sec a b.1, fun z r => (nnnorm_mul (A z) _).trans_le (mul_le_mul' (a.2 z (s r)) (b.2 z r))⟩

structure Params where
  (R R₁ : ℕ)
  (r κ C : ℝ≥0)

namespace Params

variable (p : Params) (𝕜) (y : Hs m) (k)

def ball : Set (Hs m) := {z ∈ region _ p.R | spread y z ≤ p.r}

theorem ball_subset : p.ball y ⊆ region _ (p.R + 1) := fun _ h => region_mono p.R.le_succ h.1

def bounded (R : ℕ) (μ L : ℝ≥0) : Set ((Hs m → Cl) → Hs m → Cl) := {E | IsLinearMap Cl E ∧ ∀ f ∈ sect 𝕜 m k R, E f ∈ fine 𝕜 (p.R + 1) (p.ball y) μ L}

def gens (B : Set SL(m + 1, ℚ_[ℓ])) : Set ((Hs m → Cl) → Hs m → Cl) :=
  .image2 (fun G h f => G (slash k h.toGL f)) (insert id (p.bounded 𝕜 k y p.R₁ (p.κ ^ k) 1)) B

variable (m) in
structure Reduces : Prop where
  le : p.R + 1 ≤ p.R₁
  one_lt : 1 < p.r
  pos : 0 < p.κ
  small : p.C * p.κ ≤ (ℓ : ℝ≥0)⁻¹
  out (𝕜 : Coef) : ∀ y ∈ region (Hs m) p.R, 𝕜.Has y → ∀ R, ∀ θ > (0 : ℝ≥0), ∃ B, IsCompact B ∧ ∀ᶠ R₂ in atTop, ∀ᶠ k in atTop, ∀ μ L,
    ∀ E ∈ p.bounded 𝕜 k y R μ L,
      Comb (fine 𝕜 (p.R + 1) (p.ball y) (p.C ^ k * μ) (p.C ^ k * L)) (p.gens 𝕜 k y B) (sect 𝕜 m k R₂) (p.ball y) (θ ^ k * μ) E

variable {p 𝕜 y k}

theorem scale {E μ L c} (h : E ∈ p.bounded 𝕜 k y R μ L) (n : k ≠ 0) (q : 0 < c) (a : f ∈ Sec 𝕜 (region _ R) fun z => c ^ k * canon z ^ k) :
    E f ∈ fine 𝕜 (p.R + 1) (p.ball y) ((ℓ * c) ^ k * μ) ((ℓ * c) ^ k * L) := by
  obtain ⟨d, i, -, l, g, b, rfl⟩ := exists_scale (pow_pos q k) a
  rw [h.1.map_smul]
  exact mul_mem_fine (p.ball_subset y) ⟨isFn_const i, fun _ _ => by dsimp only; grw [l, mul_pow, ← le_self_pow₀ one_lt_ell.le n]⟩ (h.2 g b)

variable (m) in
theorem exists_reduces (o : 1 ≤ R) : ∃ p : Params, p.R = R ∧ p.Reduces m := by
  obtain ⟨C₀, p₀, atoms⟩ := exists_atoms m o
  obtain ⟨r, big, hop⟩ := exists_approx_by_translate_values m R
  obtain ⟨Q, eQ⟩ : ∃ Q : ℝ≥0, Q = ℓ ^ ((R + 1) * (m + 1)) := ⟨_, rfl⟩
  have pl := ell_pos
  have pQ : 0 < Q := eQ ▸ pow_pos pl _
  obtain ⟨θ₁, p₁, small⟩ := exists_pos_mul_lt (inv_pos.2 pl) (ℓ * C₀ * (ℓ * Q))
  obtain ⟨C₁, hop⟩ := hop θ₁ p₁
  obtain ⟨c, mc, large⟩ := exists_norm_ge ((C₁ ⊔ 1) * (Q ⊔ 1))
  have pc : 0 < ‖c‖₊ := lt_of_lt_of_le (by positivity) large
  obtain ⟨R₁, le, maps⟩ := ((eventually_ge_atTop (R + 1)).and (eventually_maps (m := m) isCompact_transl (R + 1))).exists
  let p : Params := ⟨R, R₁, r, ℓ * Q * θ₁ / ‖c‖₊, ‖c‖₊ * (ℓ * C₀)⟩
  refine ⟨p, rfl, le, big, by positivity, le_trans (le_of_eq (by dsimp only [p]; field_simp)) small.le, fun 𝕜 y ry has R' θ pθ => ?_⟩
  obtain ⟨B, cB, atoms⟩ := atoms y ry R' (θ / ℓ) (by positivity)
  refine ⟨_, cB.mul (isCompact_transl.insert 1), (atoms.and (eventually_maps cB R₁)).mono fun R₂ ⟨atoms, into⟩ => ?_⟩
  filter_upwards [hop 𝕜 y ry has, eventually_ne_atTop 0] with k ⟨α, _, t, A, bd, near⟩ n μ L E e
  obtain ⟨S, b, sub, bb, deep⟩ := atoms 𝕜 k has
  let G (f : Hs m → Cl) (z) := c⁻¹ ^ k * (f y - ∑ a, A a z * slash k (t a).toGL f z)
  have tiny : G ∈ p.bounded 𝕜 k y R₁ (p.κ ^ k) 1 := by
    refine ⟨⟨fun f g => ?_, fun d f => ?_⟩, fun f h => ?_⟩
    · ext; simp only [G, slash_add, Pi.add_apply, mul_add, sum_add_distrib]; ring
    · ext; simp only [G, slash_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ d, ← mul_sum]; ring
    have u := eQ ▸ sect_le (Sec_mono (region_mono le) (fun _ _ => le_rfl) h)
    have v (a) := mul_mem_Sec (bd a).2 (eQ ▸ sect_le (slash_mem h (maps _ (bd a).1)))
    refine ⟨smul_mem_sec (ρ := fun _ => ‖c‖₊ ^ k) (pow_mem (inv_mem (mc _)) k) ⟨(isFn_const (h.1.apply_mem has)).sub (.sum fun a _ => (v a).1), fun z r =>
      nnnorm_sub_le_of_le ((u.2 y (region_mono R.le_succ ry)).trans ?_) (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun a _ => ((v a).2 z r).trans ?_)⟩
      fun _ _ => by simpa using inv_mul_le_one, fun z r => ?_⟩
    · exact pow_le_pow_left' ((le_mul_of_one_le_of_le le_sup_right le_sup_left).trans large) _
    · exact (mul_pow ..).ge.trans (pow_le_pow_left' ((mul_le_mul' le_sup_left le_sup_left).trans large) _)
    obtain ⟨d, -, -, l, g, i, rfl⟩ := exists_scale (ρ := 1) (pow_pos pQ k) (by simpa using u)
    simp only [G, slash_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (A _ _) d, ← mul_sum, ← mul_sub, nnnorm_mul]
    grw [near g i z r.1 r.2, l, le_self_pow₀ one_lt_ell.le n]; exact le_of_eq (by simp [p]; ring)
  refine Comb.trans (C := fine 𝕜 (R + 1) (p.ball y) ((ℓ * C₀) ^ k * μ) ((ℓ * C₀) ^ k * L)) (C' := Sec 𝕜 (region (Hs m) (R + 1)) fun _ => ‖c‖₊ ^ k) (δ' := 0)
    (Λ := (fun h f _ => slash k h.toGL f y) '' B) ⟨S, inferInstance, fun h => E (b h), _, fun h => ⟨scale e n p₀ (bb h), h, sub h.2, rfl⟩, fun f h z r => ?_⟩
    (Set.forall_mem_image.2 fun h i => ?_) fun A a => ⟨fun A' b => ?_, by simp⟩
  · have := (scale e n (by positivity) (deep f h)).2 z r
    change ‖e.1.mk' E _ z‖₊ ≤ _ at this
    rw [← sum_coe_sort, map_sub, map_sum, mul_div_cancel₀ _ pl.ne'] at this
    simpa [mul_comm (slash ..), -univ_eq_attach] using this
  · refine ((Comb.single (A := fun _ : Hs m => c ^ k) (SetLike.mem_coe.2 (mem_Sec.2 ⟨isFn_const (pow_mem (mc 𝕜) _), fun _ _ => (nnnorm_pow ..).le⟩))
      (Set.mem_image2_of_mem (Set.mem_insert_of_mem _ tiny) (Set.mul_mem_mul i (Set.mem_insert ..)))).add (.sum fun a => .single (A := A a) (Sec_mono le_rfl (fun _ _ => ?_) (bd a).2)
        (Set.mem_image2_of_mem (Set.mem_insert ..) (Set.mul_mem_mul i (Set.mem_insert_of_mem _ (bd a).1))))).congr fun f _ z => by simp [G, slash_mul, nnnorm_pos.1 pc]
    exact pow_le_pow_left' ((le_mul_of_le_of_one_le le_sup_left le_sup_right).trans large) _
  · simpa only [mul_comm A, p, mul_pow ‖c‖₊, mul_assoc] using mul_mem_fine (p.ball_subset y) b a

theorem Reduces.eventually_jet (h : p.Reduces m) (M : ℕ) : ∀ᶠ ε : SL(m + 1, ℚ_[ℓ]) in 𝓝 1, ∀ 𝕜 (y : Hs m) k K, k ≤ M * K →
    ∀ G ∈ insert id (p.bounded 𝕜 k y p.R₁ (p.κ ^ k) 1), ∃ A : Jet (Hs m) K → Hs m → Cl, (∀ d, A d ∈ Sec 𝕜 (region _ (p.R + 1)) 1) ∧
      (fun f => G (slash k ε.toGL f) - ∑ d, A d * hasse d.1 f) ∈ p.bounded 𝕜 k y p.R₁ (p.κ ^ k) 1 := by
  obtain ⟨θ, pθ, l⟩ := exists_pos_mul_lt (lt_min h.pos one_pos) ((ℓ : ℝ≥0) ^ (p.R₁ * (m + 1)))
  obtain ⟨ρ, pρ, small⟩ := exists_pos_mul_lt (pow_pos (lt_min pθ one_pos) M) ((ℓ : ℝ≥0) ^ (p.R₁ + 1))
  filter_upwards [near_one m p.R₁ (lt_min pρ one_pos)] with ε near 𝕜 y k K le G i
  obtain rfl | i := i; swap
  · refine ⟨0, fun _ => zero_mem _, ?_⟩
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, sub_zero]
    exact ⟨(i.1.mk' G ∘ₗ (slashLin k ε.toGL).1).isLinear, fun f a => i.2 _ (slash_mem a fun z r => (near z r).2.1)⟩
  let A (d : Jet (Hs m) K) (z : Hs m) := slash k ε.toGL 1 z * monomialAt z d.1 (ε • z)
  have fn (d) : IsFn 𝕜 (A d) := (isFn_slash isFn_one _ _).mul (.prod fun i _ => (((isFn_coord i).comp (Hs.isFn_sl_smul isFn_id _)).sub (isFn_coord i)).pow _)
  refine ⟨A, fun d => ⟨fn d, fun z r => ?_⟩, ?_, fun f a => ?_⟩
  · obtain ⟨x, -, e⟩ := near z (region_mono h.le r)
    exact (nnnorm_monomial_le (disc_mono inf_le_right x) ..).trans (by simp [e])
  · convert ((slashLin k ε.toGL).1 - ∑ d, .mulLeft Cl (A d) ∘ₗ hasse d.1).isLinear; simp [slashLin_eq]
  have (z) (r : z ∈ region _ (p.R + 1)) : ‖(slash k ε.toGL f - ∑ d, A d * hasse d.1 f) z‖₊ ≤ (p.κ ⊓ 1) ^ k := by
    replace r := region_mono h.le r
    obtain ⟨x, r', e⟩ := near z r
    rw [show (slash k ε.toGL f - ∑ d, A d * hasse d.1 f) z = slash k ε.toGL (f - taylorPoly K z f) z by
      simp [A, slash, Hs.sl_smul, hasse_eq a.1, taylorPoly, jetOf, mul_sub, mul_sum, mul_assoc, mul_comm (monomialAt ..)], e]
    grw [Pi.sub_apply, sub_taylorPoly_le (sect_le a) r r', show ‖coord (ε • z) - coord z‖₊ ≤ ρ from pi_nnnorm_le_iff.2 (disc_mono inf_le_left x), small,
      ← pow_mul _ M, pow_le_pow_right_of_le_one' inf_le_right le, ← mul_pow, inf_le_left (a := θ), l]
  exact ⟨⟨mem_Fn.1 (sub_mem (mem_Fn.2 (isFn_slash a.1 _ _)) (sum_mem fun d _ => mem_Fn.2 ((fn d).mul (hasse_mem (sect_le a) _).1))),
    fun z r => (this z r).trans (pow_le_one' inf_le_right _)⟩, fun z r => (this z (p.ball_subset y r)).trans (pow_le_pow_left' inf_le_left _)⟩

end Params

end

end SteinbergForms.Factor.Forms
