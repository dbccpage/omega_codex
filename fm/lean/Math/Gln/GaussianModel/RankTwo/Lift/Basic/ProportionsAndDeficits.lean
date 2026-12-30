import Gln.GaussianModel.RankTwo.Lift.Basic.Frame

noncomputable section

namespace RankTwoForms.Lift

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N M Q : Amb K P} {X Y Z J : K.Mod Unit} {θ s t : ℝ}

namespace Amb

def val (N : Amb K P) (θ : ℝ) (X : K.Mod Unit) (z : P) : ℝ := len X (twist θ N.source ⊔ sub (N.kernel z))

def deficit (N : Amb K P) (w : Weight P) (θ : ℝ) (X : K.Mod Unit) : ℝ := θ * w.mass - N.share w θ X

theorem share_eq (N : Amb K P) (w θ X) : N.share w θ X = (w fun z => N.val θ X z) / N.rank := rfl

theorem deficit_def (N : Amb K P) (w θ X) : N.deficit w θ X = θ * w.mass - N.share w θ X := rfl

theorem deficit_eq (N : Amb K P) (w : Weight P) [m : w.IsMean] (θ X) : N.deficit w θ X = θ - N.share w θ X := by rw [deficit, m.mass_eq, mul_one]

theorem bdd_val (θ : ℝ) (l : X ≤ N.source) : Bdd (N.val θ X) := bdd_len X (vanish N.source N.kernel fun _ => θ)

theorem Valid.val_source (n : N.Valid) (h : 0 ≤ θ) (z) : N.val θ N.source z = θ * N.rank := by
  rw [val, len_target _ _ h n.integral.within, n.rank_eq]

theorem Valid.excess_span_kernel_le_rank (n : N.Valid) (l : X ≤ N.source) (z) : exc (span X) (N.kernel z) ≤ N.rank := by rw [← n.rank_eq z]; gcongr

variable (w : Weight P)

theorem share_nonneg (N : Amb K P) (θ X) (n : N.Valid := by amb) (l : X ≤ N.source := by amb) : 0 ≤ N.share w θ X :=
  div_nonneg (w.lenShare_nonneg _ _) n.rank_pos.le

@[gcongr] theorem share_mono (h : s ≤ t) (i : X ≤ Y) (n : N.Valid := by amb) (l : Y ≤ N.source := by amb) : N.share w s X ≤ N.share w t Y :=
  div_le_div_of_nonneg_right (w.lenShare_vanish_mono i fun _ => h) n.rank_pos.le

theorem share_le_share (N : Amb K P) (θ) (i : X ≤ Y) (n : N.Valid := by amb) (l : Y ≤ N.source := by amb) : N.share w θ X ≤ N.share w θ Y :=
  share_mono w le_rfl i

theorem share_source (N : Amb K P) (θ) (n : N.Valid := by amb) (h : 0 ≤ θ := by degs) : N.share w θ N.source = θ * w.mass := by
  simp only [share_eq, n.val_source h, Weight.const]; field_simp [n.rank_pos.ne']

theorem share_le (N : Amb K P) (θ X) (n : N.Valid := by amb) (l : X ≤ N.source := by amb) (h : 0 ≤ θ := by degs) : N.share w θ X ≤ θ * w.mass :=
  (N.share_le_share w θ l).trans (N.share_source w θ).le

theorem share_le_depth [m : w.IsMean] (N : Amb K P) (θ X) (n : N.Valid := by amb) (l : X ≤ N.source := by amb) (h : 0 ≤ θ := by degs) :
    N.share w θ X ≤ θ := by simpa [m.mass_eq] using N.share_le w θ X

theorem share_eq_zero (l : X ≤ twist θ N.source) : N.share w θ X = 0 := by
  rw [share, w.lenShare_eq_zero fun z => l.trans (twist_le_vanish_const _ _ _ z), zero_div]

@[simp] theorem share_bot : N.share w θ ⊥ = 0 := share_eq_zero w bot_le

@[simp] theorem share_sup_twist (N : Amb K P) (θ X) : N.share w θ (X ⊔ twist θ N.source) = N.share w θ X := by
  rw [share, w.lenShare_sup_of_le fun _ => le_sup_left]; rfl

theorem share_submodular (N : Amb K P) (θ X Y) (n : N.Valid := by amb) (l : X ≤ N.source := by amb) (l' : Y ≤ N.source := by amb) :
    N.share w θ (X ⊔ Y) + N.share w θ (X ⊓ Y) ≤ N.share w θ X + N.share w θ Y := by
  simp only [share, ← add_div]
  exact div_le_div_of_nonneg_right (w.lenShare_submodular _ _ _) n.rank_pos.le

theorem share_sup_le (N : Amb K P) (θ X Y) (n : N.Valid := by amb) (l : X ≤ N.source := by amb) (l' : Y ≤ N.source := by amb) :
    N.share w θ (X ⊔ Y) ≤ N.share w θ X + N.share w θ Y := by linarith [N.share_submodular w θ X Y, N.share_nonneg w θ (X ⊓ Y)]

theorem share_le_of_le_sup (N : Amb K P) (θ) (i : Z ≤ X ⊔ Y) (n : N.Valid := by amb) (l : X ≤ N.source := by amb) (l' : Y ≤ N.source := by amb) :
    N.share w θ Z ≤ N.share w θ X + N.share w θ Y := (N.share_le_share w θ i).trans (N.share_sup_le w θ X Y)

theorem share_twist (N : Amb K P) (s t X) (l : X ≤ N.source := by amb) : N.share w (s + t) (twist s X) = N.share w t X := by
  simp only [share]; rw [w.lenShare_vanish_twist N.source _ _ _ X, add_sub_cancel_left]

theorem share_add_le (N : Amb K P) (s t X) (n : N.Valid := by amb) (l : X ≤ N.source := by amb) (h : 0 ≤ t := by degs) :
    N.share w (s + t) X ≤ N.share w s X + t * w.mass := by
  have := n.integral; have := n.rank_pos; have := bdd_val s l; have := bdd_val (s + t) l
  calc
    _ ≤ (w fun z => N.val s X z + t * N.rank) / N.rank := by
      rw [share_eq]; gcongr with z
      refine (len_target_le_add X N.source _ s _).trans ?_
      grw [n.excess_span_kernel_le_rank l z]; simp [h, val]
    _ = _ := by simp only [Weight.map_add, Weight.const, share_eq]; field_simp

theorem share_slice (N : Amb K P) (s t X) (n : N.Valid := by amb) (l : X ≤ N.source := by amb) (h : 0 ≤ t := by degs) :
    N.share w s X + N.share w t (twist (-s) X ⊓ N.source) ≤ N.share w (s + t) X := by
  have := n.rank_pos; have := bdd_val s l; have := bdd_val (s + t) l; have := bdd_val (N := N) t (inf_le_right (a := twist (-s) X))
  simp only [share_eq, ← add_div, ← Weight.map_add]
  gcongr with z
  have := len_twist_add_slice X (N.source ⊔ sub (N.kernel z)) s h
  simp only [Hom.map_sup, twist_sub] at this
  simp only [val, this]; gcongr; exact le_sup_left

theorem mul_share_le (N : Amb K P) (X) (h : s ≤ t) (n : N.Valid := by amb) (l : X ≤ N.source := by amb) (p : 0 < s := by degs) :
    t * N.share w s X ≤ s * N.share w t X := by
  have := w.shareAt_mono h le_rfl l N.kernel
  rw [Weight.shareAt, Weight.shareAt, div_le_div_iff₀ p (p.trans_le h)] at this
  simp only [share, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) n.rank_pos.le

theorem deficit_nonneg (N : Amb K P) (θ X) (n : N.Valid := by amb) (l : X ≤ N.source := by amb) (h : 0 ≤ θ := by degs) : 0 ≤ N.deficit w θ X :=
  sub_nonneg.2 (N.share_le w θ X)

@[gcongr] theorem deficit_mono (h : s ≤ t) (i : Y ≤ X) (n : N.Valid := by amb) (l : X ≤ N.source := by amb) : N.deficit w s X ≤ N.deficit w t Y := by
  have := N.share_add_le w s (t - s) X
  rw [add_sub_cancel] at this
  unfold deficit; linarith [N.share_le_share w t i]

theorem val_mul (N M : Amb K P) (θ X z) :
    (N * M).val θ X z = len X (twist θ (N.source * M.source) ⊔ sub (N.kernel z ⊔ M.kernel z)) := rfl

theorem share_mul_source (N M : Amb K P) (θ X) (n : N.Valid := by amb) (m : M.Valid := by amb) (d : Disjoint N.sites M.sites := by sites)
    (l : X ≤ N.source := by amb) (o : Lies M.sitesᶜ X := by sites) : (N * M).share w θ (X * M.source) = N.share w θ X := by
  have e (z) : (N * M).val θ (X * M.source) z = N.val θ X z * M.rank := by
    have := m.integral
    rw [val_mul, ← twist_mul, len_mul_target X (twist θ N.source) M.source (N.kernel z) (M.kernel z), m.rank_eq, val]
  simp only [share_eq, e, Weight.mul_const, mul_rank]
  exact mul_div_mul_right _ _ m.rank_pos.ne'

theorem share_source_mul (N M : Amb K P) (θ Y) (n : N.Valid := by amb) (m : M.Valid := by amb) (d : Disjoint N.sites M.sites := by sites)
    (l : Y ≤ M.source := by amb) (o : Lies N.sitesᶜ Y := by sites) : (N * M).share w θ (N.source * Y) = M.share w θ Y := by
  rw [mul_comm N, mul_comm _ Y, M.share_mul_source w N θ Y]

theorem share_mul_le_left (N M : Amb K P) (θ X Y) (n : N.Valid := by amb) (m : M.Valid := by amb) (d : Disjoint N.sites M.sites := by sites)
    (l : X ≤ N.source := by amb) (l' : Y ≤ M.source := by amb) (o : Lies M.sitesᶜ X := by sites) (a : Apart X Y := by sites) :
    (N * M).share w θ (X * Y) ≤ N.share w θ X := by rw [← N.share_mul_source w M θ X]; gcongr

theorem share_mul_le_right (N M : Amb K P) (θ X Y) (n : N.Valid := by amb) (m : M.Valid := by amb) (d : Disjoint N.sites M.sites := by sites)
    (l : X ≤ N.source := by amb) (l' : Y ≤ M.source := by amb) (o : Lies N.sitesᶜ Y := by sites) (a : Apart X Y := by sites) :
    (N * M).share w θ (X * Y) ≤ M.share w θ Y := by rw [mul_comm N, mul_comm X]; exact M.share_mul_le_left w N θ Y X

theorem share_mul_le_add (N M : Amb K P) (s t X Y) (n : N.Valid := by amb) (m : M.Valid := by amb) (d : Disjoint N.sites M.sites := by sites)
    (l : X ≤ N.source := by amb) (l' : Y ≤ M.source := by amb) (o : Lies M.sitesᶜ X := by sites) (o' : Lies N.sitesᶜ Y := by sites)
    (a : Apart X Y := by sites) : (N * M).share w (s + t) (X * Y) ≤ N.share w s X + M.share w t Y := by
  have i : X * Y ≤ (N * M).source := by amb
  have j : N.source * Y ≤ (N * M).source := by amb
  have := n.rank_pos; have := m.rank_pos; have := bdd_val s l; have := bdd_val t l'; have := bdd_val (s + t) i
  calc
    _ ≤ (w fun z => N.val s X z * M.rank + M.val t Y z * N.rank) / (N.rank * M.rank) := by
      rw [share_eq, mul_rank]; gcongr with z
      have := n.integral; have := m.integral
      have : X * Y ≤ N.source * Y := by gcongr
      have e := len_mul_target X (twist s N.source) Y (N.kernel z) (M.kernel z)
      have f := len_mul_target Y (twist t M.source) (twist s N.source) (M.kernel z) (N.kernel z)
      simp only [twist_mul, mul_twist, twist_twist, span_twist, n.rank_eq, mul_comm _ N.source, sup_comm (M.kernel z), mul_source] at e f i j
      rw [val_mul]
      refine (len_triangle _ (twist s (N.source * Y) ⊔ sub (N.kernel z ⊔ M.kernel z)) _).trans ?_
      rw [len_sup_of_le le_sup_right, e, f]
      exact add_le_add (mul_le_mul_of_nonneg_left (m.excess_span_kernel_le_rank l' z) (len_nonneg ..)) le_rfl
    _ = _ := by simp only [Weight.map_add, Weight.mul_const, share_eq]; field_simp

theorem deficit_mul_le (N M : Amb K P) (θ X Y) (n : N.Valid := by amb) (m : M.Valid := by amb) (d : Disjoint N.sites M.sites := by sites)
    (l : X ≤ N.source := by amb) (l' : Y ≤ M.source := by amb) (o : Lies M.sitesᶜ X := by sites) (o' : Lies N.sitesᶜ Y := by sites)
    (a : Apart X Y := by sites) (h : 0 ≤ θ := by degs) : (N * M).deficit w θ (X * Y) ≤ N.deficit w θ X + M.deficit w θ Y := by
  have i : X * Y ≤ X * M.source := by gcongr
  have j : X * M.source ≤ (N * M).source := by amb
  have r := n.rank_pos; have := m.rank_pos; have := bdd_val θ l'; have := bdd_val θ j; have := bdd_val θ (i.trans j)
  have : (w fun z => (N * M).val θ (X * M.source) z + M.val θ Y z * N.rank) / (N.rank * M.rank) ≤
      (w fun z => (N * M).val θ (X * Y) z + θ * M.rank * N.rank) / (N.rank * M.rank) := by
    refine div_le_div_of_nonneg_right (w.mono fun z => ?_) (by positivity)
    have := n.integral
    rw [mul_source] at j
    have e := len_mul_target M.source (Y ⊔ twist θ M.source) X (M.kernel z) (N.kernel z)
    rw [sup_mul_eq, twist_mul, mul_comm _ X, mul_comm _ X, sup_comm (M.kernel z), sup_assoc, sup_assoc] at e
    rw [← m.val_source h z, val_mul, val_mul, len_eq_of_le_left i _, val, val, len_eq_of_le_left l' _]
    have k := mul_le_mul_of_nonneg_left (n.excess_span_kernel_le_rank l z) (len_nonneg M.source (Y ⊔ (twist θ M.source ⊔ sub (M.kernel z))))
    have := len_mono_right (X * M.source) (sup_le_sup_left (sup_le_sup_right ((twist θ).mono j) (sub (N.kernel z ⊔ M.kernel z))) (X * Y))
    linarith
  simp only [deficit, ← N.share_mul_source w M θ X]
  simp only [Weight.map_add, Weight.const, Weight.mul_const, share_eq, mul_rank] at this ⊢
  field_simp at this ⊢
  linarith

theorem val_le_const (q : Q.IsConst) (i : N.source * Q.source ≤ N.source * M.source) (l : X ≤ N.source * Q.source) (θ z) :
    (N * M).val θ X z ≤ (N * Q).val θ X z := by rw [val_mul, val_mul, q.kernel]; gcongr len _ (twist θ ?_ ⊔ sub (_ ⊔ ?_)); exact bot_le

theorem share_le_const (N M Q : Amb K P) (θ X) (n : N.Valid := by amb) (m : M.Valid := by amb) (q : Q.IsConst := by amb)
    (d : Disjoint N.sites (M.sites ∪ Q.sites) := by sites) (i : Q.source ≤ M.source := by amb) (l : X ≤ (N * Q).source := by amb) :
    (N * M).share w θ X ≤ Q.rank / M.rank * (N * Q).share w θ X := by
  have j : (N * Q).source ≤ (N * M).source := by amb
  have := n.rank_pos; have := m.rank_pos; have := q.1.rank_pos; have := bdd_val θ l; have := bdd_val θ (l.trans j)
  calc
    _ ≤ (w fun z => (N * Q).val θ X z) / (N.rank * M.rank) := by rw [share_eq, mul_rank]; gcongr with z; exact val_le_const q j l θ z
    _ = _ := by rw [share_eq, mul_rank]; field_simp

theorem share_const_le (N M Q : Amb K P) (θ X) (r : Q.rank = M.rank) (n : N.Valid := by amb) (m : M.Valid := by amb) (q : Q.IsConst := by amb)
    (d : Disjoint N.sites (M.sites ∪ Q.sites) := by sites) (i : Q.source ≤ M.source := by amb) (l : X ≤ (N * Q).source := by amb)
    (h : 0 ≤ θ := by degs) : (N * Q).share w θ X ≤ (N * M).share w θ X + M.deficit w θ Q.source := by
  have j : (N * Q).source ≤ (N * M).source := by amb
  suffices (N * Q).share w θ X + (N * M).share w θ (N * Q).source ≤ (N * M).share w θ X + (N * Q).share w θ (N * Q).source by
    rw [(N * Q).share_source w θ, mul_source, N.share_source_mul w M θ Q.source] at this
    unfold deficit; linarith
  have := n.rank_pos; have := m.rank_pos; have := bdd_val θ l; have := bdd_val θ (l.trans j); have := bdd_val θ j
  have := bdd_val (N := N * Q) θ le_rfl
  simp only [share_eq, mul_rank, r, ← add_div, ← Weight.map_add]
  refine div_le_div_of_nonneg_right (w.mono fun z => ?_) (by positivity)
  have k : twist θ (N * Q).source ⊔ sub ((N * Q).kernel z) ≤ twist θ (N * M).source ⊔ sub ((N * M).kernel z) := by
    gcongr; simp [q.kernel]
  simp only [val]
  rw [len_eq_of_le_right X k, len_eq_of_le_right (N * Q).source k]
  linarith [len_mono_left (inf_le_inf_right (twist θ (N * M).source ⊔ sub ((N * M).kernel z)) l) (twist θ (N * Q).source ⊔ sub ((N * Q).kernel z))]

end Amb

namespace Kit.Data

variable (𝒦 : Kit.Data K P)

theorem page_add_page_not (i) (f : P → ℝ) : 𝒦.page i f + 𝒦.page (!i) f = 𝒦.w f := by
  simp only [page, Weight.restrict_apply, ← Weight.map_add]
  exact 𝒦.w.congr fun z => by cases i <;> cases h : 𝒦.side z <;> simp [h]

theorem mass_add (i) : (𝒦.page i).mass + (𝒦.page !i).mass = 1 := (𝒦.page_add_page_not i _).trans 𝒦.mean.mass_eq

theorem mass_le (i) : (𝒦.page i).mass ≤ 1 := by linarith [𝒦.mass_add i, (𝒦.page !i).mass_nonneg]

theorem share_page_add_share_page_not (i) (N : Amb K P) (θ X) : N.share (𝒦.page i) θ X + N.share (𝒦.page !i) θ X = N.share 𝒦.w θ X := by
  simp only [Amb.share_eq, ← add_div, page_add_page_not]

theorem deficit_part_add_deficit_part (i) (N : Amb K P) (θ X) : N.deficit (𝒦.page i) θ X + N.deficit (𝒦.page !i) θ X = N.deficit 𝒦.w θ X := by
  rw [N.deficit_eq 𝒦.w]; unfold Amb.deficit; linear_combination θ * 𝒦.mass_add i - 𝒦.share_page_add_share_page_not i N θ X

theorem proportion_part_le (i) (N : Amb K P) (θ X) (n : N.Valid := by amb) (l : X ≤ N.source := by amb) : N.share (𝒦.page i) θ X ≤ N.share 𝒦.w θ X := by
  linarith [𝒦.share_page_add_share_page_not i N θ X, N.share_nonneg (𝒦.page !i) θ X]

theorem deficit_part_le (i) (N : Amb K P) (θ X) (n : N.Valid := by amb) (l : X ≤ N.source := by amb) (h : 0 ≤ θ := by degs) :
    N.deficit (𝒦.page i) θ X ≤ N.deficit 𝒦.w θ X := by linarith [𝒦.deficit_part_add_deficit_part i N θ X, N.deficit_nonneg (𝒦.page !i) θ X]

end Kit.Data

end RankTwoForms.Lift
