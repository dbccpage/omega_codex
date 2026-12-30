import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Twist.NearWallFamilies

namespace SteinbergRankThree.Descent.Walls.Twist
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf Pieces Filter Topology

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {A B R Z : (Fun K.k).Sub Unit} {ν ε L : ℝ}

theorem height_sup_add_inf (a : K.S.V.Subsheaf A) (b : K.S.V.Subsheaf B) : height K.S (A ⊔ B) + height K.S (A ⊓ B) ≤ height K.S A + height K.S B := by
  simpa only [dot_add_right] using (Chern.submodular a b).dot (K.S.nef_rulings zero_le_one)

theorem exists_gentle (a : K.S.V.Subsheaf A) (L) :
    ∃ Z, Gentle K.S Z L ∧ A ≤ Z ∧ height K.S Z + L * rk Z ≤ height K.S A + L * rk A ∧ ∀ B, Gentle K.S B L → A ≤ B → Z ≤ B := by
  obtain ⟨Z, z, l, -, h⟩ := exists_raise a.1 (Class.top _) le_top L
  refine ⟨Z, ⟨z, fun Y y u _ => by linarith [(h Y y (l.trans u) le_top).1]⟩, l, (h A a le_rfl le_top).1, fun B b u =>
    ((h _ (Class.inf _ z b.1) (le_inf l u) le_top).2 ?_).trans inf_le_right⟩
  linear_combination height_sup_add_inf z b.1 + b.2 (Class.sup _ z b.1) le_sup_right le_top + L * rk_sup_add_inf Z B

theorem degree_le (h : K.S.SlopeBound (1, 0) A B ν) (b : K.S.V.Subsheaf B) (z : K.S.V.Subsheaf Z) (l : A ≤ B) (u : A ≤ Z) :
    height K.S A + ν * rk A - (height K.S Z + ν * rk Z) ≤ height K.S B + ν * rk B - (height K.S (Z ⊔ B) + ν * rk (Z ⊔ B)) := by
  linear_combination height_sup_add_inf z b + h (Class.inf _ z b) (le_inf u l) inf_le_right + ν * rk_sup_add_inf Z B

theorem exists_gentle_near (h : K.S.SlopeBound (1, 0) A B ν) (a : K.S.V.Subsheaf A) (b : Gentle K.S B L) (l : A ≤ B) (r : K.S.V.const R) (p : 0 ≤ ν + ε)
    (big : ν ≤ L) : ∃ Z, Gentle K.S Z (ν + ε) ∧ ε * dist Z (R ⊓ A) ≤ (L - ν) * exc R B := by
  obtain ⟨Z, z, lo, min, hi⟩ := exists_gentle (Class.inf _ (subsheaf_const r) a) (ν + ε)
  replace hi := hi R (gentle_const r p) inf_le_left
  have h₁ := height_sup_add_inf z.1 a
  have h₂ := rk_sup_add_inf Z A
  have h₃ := degree_le h b.1 (Class.sup _ z.1 a) l le_sup_right
  rw [show Z ⊓ A = R ⊓ A from le_antisymm (by gcongr) (le_inf lo inf_le_right)] at h₁ h₂
  rw [sup_assoc, sup_of_le_right l] at h₃
  refine ⟨Z, z, ?_⟩
  rw [dist_comm, dist_of_le lo, exc]
  linear_combination min + h₁ + ν * h₂ + h₃ + b.2 (Class.sup _ z.1 b.1) le_sup_right le_top +
    mul_le_mul_of_nonneg_left (rk_mono (sup_le_sup_right hi B)) (sub_nonneg.2 big)

theorem exists_margin {β} (n : Nef β) (a : K.S.V.Subsheaf A) (ν) (p : 0 < ε) : ∃ δ > 0, ∀ Z, K.S.V.Subsheaf Z → A ≤ Z → rk Z ≤ rk A + δ →
    dot β (K.S.chern A) + ν * rk A ≤ dot β (K.S.chern Z) + ν * rk Z + ε := by
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (half_pos p) (dot β (1, 0))
  have t : Continuous fun Z : (Fun K.k).Sub Unit => ν * rk Z := by fun_prop
  obtain ⟨δ, d, h⟩ := Metric.eventually_nhds_iff.1 ((eventually_poles_le a q).and ((t.tendsto A).eventually_const_le (sub_lt_self _ (half_pos p))))
  refine ⟨_, half_pos d, fun Z z l r => ?_⟩
  have ⟨u, v⟩ := @h Z (by rw [dist_comm, dist_of_le l]; linarith)
  have := (u z).dot n
  simp only [poles_eq_chern, dot_add_right, dot_smul_right] at this
  linarith

theorem exists_gentle_le (a : K.S.V.Subsheaf A) (b : Gentle K.S B L) (l : A ≤ B) (p : 0 < ε) :
    ∃ Z M, Gentle K.S Z M ∧ A ≤ Z ∧ Z ≤ B ∧ rk Z ≤ rk A + ε ∧ height K.S Z ≤ height K.S A := by
  obtain ⟨M, m, big, c⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop L).and (eventually_ge_atTop (height K.S A / ε)))).exists
  obtain ⟨Z, z, lo, min, hi⟩ := exists_gentle a M
  rw [div_le_iff₀ p] at c
  exact ⟨Z, M, z, lo, hi B (b.mono big) l, le_of_mul_le_mul_left (by linarith [(K.S.nef_rulings zero_le_one).dot_nonneg (nef_chern Z)]) m,
    by nlinarith [rk_mono lo]⟩

theorem safe_of_gentle {β} (nef : Nef β) (opp : Nef ((2 : ℝ) • (1, 0) - β))
    (h : ∀ {A B Y ν L}, K.S.V.Subsheaf A → Gentle K.S B L → Gentle F.S Y L → A ≤ B → K.S.SlopeBound (1, 0) A B ν → Fun.map e.emb A ≤ Y →
      Y ≤ Fun.map e.emb B → 0 ≤ L → ν ≤ L → dot β (F.S.chern (Fun.map e.emb A)) - dot β (F.S.chern Y) ≤ ν * (rk Y - rk (Fun.map e.emb A))) : Safe e β := by
  have one {A B ν L} (a : K.S.V.Subsheaf A) (b : Gentle K.S B L) (l : A ≤ B) (s : K.S.SlopeBound (1, 0) A B ν) :
      F.S.SlopeBound β (Fun.map e.emb A) (Fun.map e.emb B) ν := fun Y y lo hi => le_of_forall_pos_le_add fun ε p => by
    obtain ⟨δ, d, near⟩ := exists_margin opp y (-ν) p
    obtain ⟨Z, M, z, u, v, r, low⟩ := exists_gentle_le y (gentle_map b) hi d
    have h₁ := near Z z.1 u r
    have h₂ := h (L := max (max L M) (max 0 ν)) a (b.mono (by simp)) (z.mono (by simp)) l s (lo.trans u) v (by simp) (by simp)
    simp only [dot_sub_left, dot_smul_left] at h₁
    linarith
  intro A B ν a b l s Y y lo hi
  refine Degree.le_of_small (fun ε => (ν + ε) * (rk Y - rk (Fun.map e.emb A)) + ε) fun ε p => ?_
  obtain ⟨δ, d, near⟩ := exists_margin nef (e.change.subsheaf a) (ν + ε) p
  obtain ⟨η, q, near'⟩ := exists_margin (K.S.nef_rulings zero_le_one) b ν (mul_pos p d)
  obtain ⟨C, L, c, u, -, r, -⟩ := exists_gentle_le b (gentle_const (Class.top _) le_rfl) le_top q
  obtain ⟨Z, z, az, zc, min⟩ := exists_raise a.1 c.1 (l.trans u) (ν + ε)
  have small : rk Z ≤ rk A + δ := le_of_mul_le_mul_left (by
    linarith [(min A a le_rfl (l.trans u)).1, degree_le s b z l az, near' _ (Class.sup _ z b) le_sup_right ((rk_mono (sup_le zc u)).trans r)]) p
  have z' := e.change.subsheaf z
  have h₁ := one (ν := ν + ε) z c zc (fun X x v w => by linarith [(min X x (az.trans v) w).1]) (Class.sup _ y z') le_sup_right
    (sup_le (hi.trans ((Fun.map e.emb).mono u)) ((Fun.map e.emb).mono zc))
  have h₂ := near _ (Class.inf _ y z') (le_inf lo ((Fun.map e.emb).mono az)) ((rk_mono inf_le_right).trans (by simpa))
  have h₃ := (Chern.submodular y z').dot nef
  simp only [dot_add_right] at h₃
  linear_combination h₁ + h₂ + h₃ + (ν + ε) * rk_sup_add_inf Y (Fun.map e.emb Z)

end SteinbergRankThree.Descent.Walls.Twist
