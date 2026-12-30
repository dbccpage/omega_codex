import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Main
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.FlatBoxes

namespace RankTwoForms.Heights.Complete.Near
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Member

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X Z K : Sys Ω} {ε η η' y D Λ : ℝ}

theorem tilt_sub (h : Height k F) (s : K.IsSub k X) (x : X.Over k F) (p : 0 ≤ D) (l : D ≤ Λ) :
    K.rank * h.tilt K Λ ≤ D * K.rank + X.rank * (h.tilt X Λ - h.tilt X D) := by
  obtain ⟨C, N, A, c, i, rfl, rfl⟩ := s
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 x
  have pieces := h.tilt_pieces n a c i (p.trans l)
  have move := h.tilt_move n a (Class.sup _ a (h.le c)) p
  have e : dist (N ⊓ A) (N ⊓ (A ⊔ C)) = exc C A := by
    have u := rk_sup_add_inf (N ⊓ A) C; have v := rk_sup_add_inf C A
    rw [inf_right_comm, inf_of_le_right i] at u
    rw [← inf_sup_assoc_of_le _ i, dist_of_le le_sup_left, exc]; linarith
  simp only [Sys.rank_sys]; rw [e] at move
  linear_combination pieces + move + mul_le_mul_of_nonneg_left (h.tilt_mono (sys N (A ⊔ C)) p l) (exc_nonneg N (A ⊔ C))

theorem block_mul {h : Height k F} {c D'} (x : h.Block X D (η * c) c η) (z : h.Block Z D' (η * c) c η) (l : η ≤ 1) :
    h.Block (X * Z) (D + D') (4 * η * c) c (4 * η) :=
  (x.mul z).mono (by nlinarith [x.nonneg]) le_rfl (by nlinarith [x.error_nonneg])

variable (S : GenericSurface Ω)

def Uniform (η : ℝ) (s : Multiset Member) : Prop := ∀ i, (S.height i).Even (S.prod s) (degree s i) (η * degree s i) η

structure Small (y : ℝ) (Z : Sys Ω) : Prop where
  «over» : Z.Over S.const ⊤
  tilt (u : Member) (i) : ∀ Λ ≥ 0, (S.height i).tilt ((S.act u).sysMap Z) Λ ≤ u.scale i * y

theorem Small.one : Small S 0 1 := ⟨.one, fun u i Λ l => by simp [Height.tilt_one _ l]⟩

theorem uniform_zero (p : 0 ≤ η) : Uniform S η 0 := fun i => by simpa using (S.height i).even_one le_rfl p

variable {S} in
theorem Uniform.add {s t} (x : Uniform S η s) (z : Uniform S η t) (p : 0 ≤ η) (l : η ≤ 1) (e : 4 * η ≤ η') : Uniform S η' (s + t) := fun i => by
  have a := degree_nonneg s i; have b := degree_nonneg t i
  rw [S.prod_add, degree_add]
  exact (Height.Even.mul (t := η * (degree s i + degree t i)) ((x i).mono (by nlinarith) le_rfl) ((z i).mono (by nlinarith) le_rfl) (S.over_prod s)
    (S.over_prod t) l).mono (by nlinarith) (by linarith)

theorem uniform_block (p : 0 < η) : ∀ᶠ n in atTop, ∀ i a b u, Uniform S η ((block i a b n).map (· * u)) :=
  (S.even_member p).mono fun n h j a b u i => by simpa [block] using h i (axis j (a / n) (b / n) * u)

theorem uniform_box (p : 0 < η) : ∀ᶠ n in atTop, ∀ a b u, Uniform S η ((block 0 a b n + block 1 a b n).map (· * u)) :=
  (uniform_block S (η := min 1 (η / 4)) (by positivity)).mono fun n h a b u =>
    Multiset.map_add .. ▸ (h 0 a b u).add (h 1 a b u) (by positivity) (by simp) (by linarith [min_le_right 1 (η / 4)])

variable [Complete Ω]

theorem hull_le (e : 0 < ε) : ∃ η > 0, ∀ {s Z} {a c : Fin 2 → ℝ}, Uniform S η s → Sys.Over Z S.const ⊤ → (∀ i, 0 < a i) → (∀ i, 0 < c i) →
    (∀ i, a i + degree s i ≤ (1 + η) * c i) → (∀ i, ∀ Λ ≥ 0, (S.height i).tilt Z Λ ≤ η * c i) → S.hull (Z * S.prod s) a (c 0 * c 1 / ε) < (1 + ε) * (c 0 * c 1) := by
  obtain ⟨σ, s0, small⟩ := Degree.exists_small (fun σ => max (4 * σ ^ 2) ((1 + σ ^ 2) ^ 2 * (1 + 50 * σ) ^ 2 + σ / ε - ε)) (b := 1) (by simpa)
  obtain ⟨s1, small⟩ := max_lt_iff.1 small
  refine ⟨σ ^ 2, by positivity, fun {s Z a c} x z a0 c0 le tilt => ?_⟩
  have o := Bases.over_family (V := S.variety) (z.mul (S.over_prod s))
  obtain ⟨T, κ, pad, h⟩ := exists_isPad (fun _ : Unit => o) a0
  have p := c0 0; have q := c0 1
  have l : 0 ≤ c 0 * c 1 / ε := by positivity
  have all := pad.box.even.over.mul o
  rw [← S.variety_hull, ← Bases.hullAt_family, ← (h ()).2 _ l]
  let d i := (1 + σ ^ 2) * c i
  have prod : ∏ i, (1 + 50 * σ) * d i = (1 + σ ^ 2) ^ 2 * (1 + 50 * σ) ^ 2 * (c 0 * c 1) := by simp only [Fin.prod_univ_two, d]; ring
  have pos : 0 ≤ ∏ i, (1 + 50 * σ) * d i := by rw [prod]; positivity
  suffices S.variety.family.hullIn (T * fun _ => Z * S.prod s) κ (c 0 * c 1 / ε) ≤ ∏ i, (1 + 50 * σ) * d i + σ * (c 0 * c 1 / ε) by
    linear_combination this + prod + mul_lt_mul_of_pos_right small (mul_pos p q)
  obtain lo | hi := le_total (c 0 * c 1 / ε) (∏ i, (1 + 50 * σ) * d i)
  · linarith [hullIn_le all pad.unit_pos l, mul_nonneg s0.le l]
  refine ((h ()).1.hullIn_le pad.unit_pos all s0 (fun K k => ?_) le_rfl hi pos).trans (by nlinarith [hullIn_le all pad.unit_pos pos])
  have ok := all.of_share s0 k
  refine ok.rational fun i Λ => ?_
  have d0 : 0 < d i := mul_pos (by positivity) (c0 i)
  have cd : c i ≤ d i := le_mul_of_one_le_left (c0 i).le (by nlinarith)
  replace le : a i + degree s i ≤ d i := le i
  generalize d i = b at d0 cd le
  have D0 := degree_nonneg s i; have A0 := a0 i; have e0 : 0 < σ ^ 2 := by positivity
  have tz (Λ) (l : 0 ≤ Λ) : (S.height i).tilt Z Λ ≤ σ ^ 2 * b := by grw [tilt i Λ l, cd]
  have const {X c} (x : Sys.Over X S.const ⊤) (h : ∀ Λ, 0 ≤ Λ → (S.height i).tilt X Λ ≤ c) (Λ : ℕ) : S.variety.family.tilt (fun _ => X) i Λ ≤ c :=
    (Bases.over_family (V := S.variety) x).tilt_le Λ.cast_nonneg (.of_forall fun _ => (h _ (by simp)).trans (by simp))
  have top := all.tilt_le_of_nat (pad.box.even.over.tilt_mul_le o (pad.box.even.tilt_le i) ((Bases.over_family (V := S.variety) z).tilt_mul_le
    (Bases.over_family (V := S.variety) (S.over_prod s)) (const z tz) (const (S.over_prod s) fun _ => S.tilt_prod s i))) (Λ := Λ + b) (by positivity)
  refine (ok.tilt_mono i Λ.cast_nonneg (le_add_of_nonneg_right d0.le)).trans (ok.tilt_le (by positivity) ?_)
  filter_upwards [all.eventually_tilt_le (by positivity) (top.trans_lt (lt_add_of_pos_right _ (mul_pos e0 d0))), k, ok,
    pad.box.even.block i (lt_min e0 (mul_pos e0 d0))] with n top k ok t
  simp only [Variety.family_unit, mul_one] at top t ⊢
  have t' : (S.height i).Block (T n) (a i) (4 * σ ^ 2 * b) b (4 * σ ^ 2) :=
    t.mono (min_le_of_right_le (by nlinarith)) (min_le_of_right_le (by nlinarith)) (min_le_of_left_le (by linarith))
  have B := block_mul t' (block_mul ((S.height i).block_of_tilt z d0 (tz b d0.le) (mul_comm ..).le)
    (((x i).block (S.over_prod s)).mono (by nlinarith) (by nlinarith) le_rfl) (by linarith)) s1.le
  have low := B.le_tilt (Λ := b) (by positivity) (by linarith) le_rfl
  have main := tilt_sub (S.height i) k.1 B.over d0.le (le_add_of_nonneg_left Λ.cast_nonneg)
  change (S.height i).tilt (T n * (Z * S.prod s)) _ ≤ _ at top
  have gap : (S.height i).tilt (T n * (Z * S.prod s)) (Λ + b) - (S.height i).tilt (T n * (Z * S.prod s)) b ≤ 50 * σ ^ 2 * b := by nlinarith
  have share : σ * (T n * (Z * S.prod s)).rank ≤ _ := k.2
  have := B.over.pos
  refine le_of_mul_le_mul_left (main.trans ?_) ok.pos
  linear_combination (T n * (Z * S.prod s)).rank * gap + 50 * σ * b * share

theorem exists_base {z : ℝ} (e : 0 < ε) (p : 0 < y) (q : 0 < z) : ∀ᶠ b in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ X : Sys Ω, X.Over S.const ⊤ → ∃ O, ∃ κ > 0, Small S y O ∧
    (1 - ε) * (z ^ 2 * κ) ≤ (O * S.prod (block 0 z b n + block 1 z b n)).hull S.const (z ^ 2 * κ) ∧
    ∀ Λ ≥ 0, (O * X).hull S.const (Λ * κ) ≤ (S.hull X (fun _ => y) Λ + ε * Λ) * κ := by
  obtain ⟨δ, d0, d1, de⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ ε / 2 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨x, x0, xy, xz⟩ : ∃ x > 0, x ≤ y ∧ x ≤ δ * z / 5 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨c, c0, H⟩ := S.hasBases δ d0
  have w0 : 0 < min (c * x) x := by positivity
  obtain ⟨η, h0, box⟩ := Bases.hull_box S.variety d0 d1 w0 z
  filter_upwards [Ioo_mem_nhdsGT (show 0 < η / 3 by positivity)] with b ⟨b0, b1⟩
  filter_upwards [S.isBox_block (lt_min h0 (div_pos h0 q))] with n B X o
  obtain ⟨s, s', ν, ν', κ, -, n0, n1, -, share, base⟩ := H x x0 {X}
  have k0 := base.pos
  refine ⟨_, κ, k0, ⟨base.over, fun u i Λ l => ?_⟩, ?_, fun Λ l => ?_⟩
  · have alg : S.spanning.Alg (layerOf S.const (S.prod s) ν ν' * S.prod s') := .mul (Bases.Spanning.alg_sys.2 ⟨(isMinimiser (S.over_prod s).source n0.le _).3,
      Class.sup _ (S.spanning.alg s).formula (S.formula_const (isMinimiser (S.over_prod s).source (n0.trans n1).le _).3),
      by simpa [layerOf] using (mul_pos c0 (S.over_prod s).pos).trans_le share⟩) (S.spanning.alg s')
    obtain ⟨N, A, E⟩ := (layerOf S.const (S.prod s) ν ν' * S.prod s').exists_rep
    have tilt : ∀ Λ ≥ 0, (S.height i).tilt (sys N A) Λ ≤ x := E ▸ base.tilt i
    obtain ⟨kn, fa, r⟩ := Bases.Spanning.alg_sys.1 (E ▸ alg)
    have f : S.Formula (N ⊓ A) := Class.inf _ (S.formula_const kn) fa
    have le : ht ((S.height i).emb (N ⊓ A)) ≤ x * exc N A := le_of_forall_sub_le fun γ g => by
      obtain ⟨Λ, l, t⟩ := ((eventually_ge_atTop 0).and (S.le_tilt_act f i g)).exists
      have := tilt Λ l
      rw [Height.tilt_sys _ trivial trivial, div_le_iff₀ r, ← (S.height i).emb.map_inf trivial trivial] at this
      exact le_trans (by simpa using t 1) this
    have := u.pos i
    rw [S.variety_const, ← E, SitedFieldEmbedding.sysMap_sys, Height.tilt_sys _ trivial trivial, ← (S.height i).emb.map_inf trivial trivial, ← Hom.map_inf]
    grw [tiltHt_le_ht l (S.bdl_height_emb_of_formula (S.formula_act u f) i), S.height_act f, le, xy]
    · simp [mul_div_assoc, r.ne']
    all_goals exact exc_nonneg ..
  · have b := (abs_le.1 (box _ _ ((B (fun _ => z) b η (fun _ => ⟨q, (le_div_iff₀ q).1 (min_le_right ..)⟩) b0 (by linarith)).mono le_rfl (min_le_left ..))
      (fun _ => ⟨by grw [min_le_right, xz]; field_simp; rfl, le_rfl⟩) _ (sq_nonneg z))).1
    simp only [Fin.prod_univ_two, ← sq, min_self, ← S.prod_add] at b
    rw [← mul_assoc, ← le_div_iff₀ k0]
    refine le_trans ?_ (sub_le_iff_le_add.2 (base.lower (a := fun _ => min (c * x) x) (S.over_prod _) (fun _ => ⟨w0, min_le_left ..⟩) (sq_nonneg z)))
    nlinarith [sq_nonneg z]
  · rw [← div_le_iff₀ k0]; exact (base.upper (by simp) o (fun _ => xy) l).trans (add_le_add le_rfl (by nlinarith))

end RankTwoForms.Heights.Complete.Near
