import Gln.GaussianModel.SteinbergForms.Deformation.ColengthCost.Basic

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Matrix
open scoped Kronecker

attribute [-instance] NumberField.IsCMField.starRing

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {α β : Type} [Fintype α] [Fintype β] {S : Set Site}
  {X N : K.Mod Unit} {Y : α → K.Mod Unit} {Z Z' : α → K.Sub Unit} {θ ε : ℝ} {Q : K.Sub Unit}

theorem image_eq_inf {a : Bop K} (h : a.On S) (o : On Sᶜ Q) : a.val.image Q = a.val.range ⊓ Q := by
  simpa using congrArg (span ·) (act_eq_mul h (lies_lat.2 o))

theorem len_ball_sup (l : N ≤ ball 0) (p : 0 ≤ θ) : len (ball 0) (ball θ ⊔ N) = θ - len N (ball θ) := by
  have := len_eq_of_le_left l (ball θ)
  rw [len_ball_ball p, sup_comm] at this; simp at this; linarith

theorem mul_le_len_ball_sup (l : N ≤ ball 0) (p : 0 ≤ θ) : θ * (1 - rk (span N)) ≤ len (ball 0) (ball θ ⊔ N) := by
  linarith [len_ball_sup l p, len_ball_le l p]

theorem tendsto_len_ball_sup (l : N ≤ ball 0) : Tendsto (fun θ => len (ball 0) (ball θ ⊔ N) / θ) atTop (𝓝 (1 - rk (span N))) :=
  ((tendsto_len_div_atTop N).const_sub 1).congr' ((eventually_gt_atTop 0).mono fun _ p => by simp [len_ball_sup l p.le, sub_div, p.ne'])

theorem concaveOn_len_ball_sup (N : K.Mod Unit) : ConcaveOn ℝ (.Ici 0) fun θ => len (ball 0) (ball θ ⊔ N) := by
  simpa [sup_comm] using concaveOn_len_sup_twist (ball 0) N

theorem len_lat_sup (o : On Sᶜ Q) (n : Lies S N) (l : N ≤ ball 0) (w : ball 0 ≲ N) : len (ball 0) (N ⊔ lat Q) = (1 - rk Q) * len (ball 0) N := by
  have := len_inf_pow (lies_ball S 0) n w o
  rw [show ball 0 ⊓ (sub Q).pow Unit = lat Q by simp [lat, inf_comm]] at this
  rw [sup_comm]; linarith [len_eq_of_le_left (Y := lat Q) inf_le_right N w]

variable [SteinbergRankThree.Datum] [AdicField σ K]

namespace Fibre
variable (p : Fibre σ α) {R : Chart p.Row}

theorem Fits.ball (f : Fits R X Y) (θ) : Fits R (ball θ) Y := ⟨f.one, lies_ball .., f.marks⟩

def spanned (R : Chart p.Row) (Z : α → K.Sub Unit) : K.Sub Unit :=
  (Finset.univ.sup fun j => (ordMap K R (p.rel j)).range) ⊔ Finset.univ.sup fun a => (ordMap K R (p.gen a)).range ⊓ Z a

theorem span_sum (y : ∀ a, Lies (↑R.sites)ᶜ (Y a)) : span (p.sum R Y) = p.spanned R fun a => span (Y a) := by
  have := fun a => image_eq_inf (on_ordOp R (p.gen a)) (Lies.span (y a))
  simp only [val_ordOp] at this
  simp [sum, spanned, this]

theorem cost_tendsto_colength_div_of_fits (f : Fits R X Y) (y : ∀ a, Y a ≤ ball 0) :
    Tendsto (fun θ => p.cost (ball θ) Y / θ) atTop (𝓝 (p.size * (1 - rk (p.spanned R fun a => span (Y a))))) := by
  simpa only [p.cost_colength_eq_of_fits (f.ball p _) (within_of_le le_rfl), mul_div_assoc, p.span_sum f.marks] using
    (tendsto_len_ball_sup (p.sum_le_ball (R := R) y)).const_mul p.size

theorem corank_eq (e : ordOp K R (fun _ => 1) = 1) (o : ∀ a, On (↑R.sites)ᶜ (Z a)) : p.corank Z = p.size * (1 - rk (p.spanned R Z)) := by
  simpa [corank] using (p.cost_tendsto_colength_div_of_fits (Y := fun a => lat (Z a)) ⟨e, lies_ball _ 0, by simpa⟩ fun _ => inf_le_right).limUnder_eq

theorem cost_tendsto_colength_div (y : ∀ a, Y a ≤ ball 0) : Tendsto (fun θ => p.cost (ball θ) Y / θ) atTop (𝓝 (p.corank fun a => span (Y a))) := by
  obtain ⟨R, -, f⟩ := p.exists_fits (ball 0) Y
  rw [p.corank_eq f.one fun a => Lies.span (f.marks a)]; exact p.cost_tendsto_colength_div_of_fits f y

theorem mul_corank_le (y : ∀ a, Y a ≤ ball 0) (t : 0 ≤ θ) : θ * (p.corank fun a => span (Y a)) ≤ p.cost (ball θ) Y := by
  obtain ⟨R, -, f⟩ := p.exists_fits (ball θ) Y
  rw [p.corank_eq f.one fun a => Lies.span (f.marks a), p.cost_colength_eq_of_fits f, mul_left_comm, ← p.span_sum f.marks]
  exact mul_le_mul_of_nonneg_left (mul_le_len_ball_sup (p.sum_le_ball y) t) p.size_pos.le

theorem cost_concaveOn_colength (X : K.Mod Unit) (Y) : ConcaveOn ℝ (.Ici 0) fun θ => p.cost (ball θ ⊔ X) Y := by
  obtain ⟨R, -, f⟩ := p.exists_fits X Y
  refine ((concaveOn_len_ball_sup (X ⊔ p.sum R Y)).smul p.size_pos.le).congr fun θ _ => ?_
  simp only [p.cost_colength_eq_of_fits (X := ball θ ⊔ X) ⟨f.one, Class.sup _ (lies_ball ..) f.base, f.marks⟩, sup_assoc, smul_eq_mul]

theorem cost_colength_ball_sup_lattice (l : ∀ a, Lies S (Y a)) (y : ∀ a, Y a ≤ ball 0) (o : On Sᶜ Q) (t : 0 ≤ θ) :
    p.cost (ball θ ⊔ lat Q) Y = (1 - rk Q) * p.cost (ball θ) Y := by
  obtain ⟨R, -, f⟩ := p.exists_fits (lat Q) Y
  rw [p.cost_colength_eq_of_fits (X := ball θ ⊔ lat Q) ⟨f.one, Class.sup _ (lies_ball ..) f.base, f.marks⟩, p.cost_colength_eq_of_fits (f.ball p θ), sup_right_comm, mul_left_comm,
    len_lat_sup (S := S ∪ R.sites) (by simpa using On.inter o (lies_lat.1 f.base)) (Class.sup _ (lies_ball ..) (p.lies_sum (by simp) fun a => Lies.inl (l a)))
      (sup_le (by gcongr) (p.sum_le_ball y)) (by within)]

theorem exists_chart (Z : β → K.Sub Unit) : ∃ R : Chart p.Row, ordOp K R (fun _ => 1) = 1 ∧ ∀ a, On (↑R.sites)ᶜ (Z a) :=
  let ⟨R, _, f⟩ := p.exists_fits (ball 0) fun a => lat (Z a); ⟨R, f.one, fun a => lies_lat.1 (f.marks a)⟩

theorem corank_nonneg (Z : α → K.Sub Unit) : 0 ≤ p.corank Z := by
  obtain ⟨R, e, o⟩ := p.exists_chart Z
  rw [p.corank_eq e o]; exact mul_nonneg p.size_pos.le (sub_nonneg.2 (rk_le_one _))

theorem corank_anti (l : ∀ a, Z a ≤ Z' a) : p.corank Z' ≤ p.corank Z := by
  obtain ⟨R, e, o⟩ := p.exists_chart (Sum.elim Z Z')
  have := p.size_pos
  rw [p.corank_eq (Z := Z) e fun a => o (.inl a), p.corank_eq (Z := Z') e fun a => o (.inr a), spanned, spanned]
  gcongr; exact l _

theorem cost_colength_bot_of_isEmpty [IsEmpty p.Rel] (t : 0 ≤ θ) : p.cost (ball θ : K.Mod Unit) (fun _ => ⊥) = p.size * θ := by
  obtain ⟨R, -, f⟩ := p.exists_fits (ball θ : K.Mod Unit) fun _ : α => ⊥
  simp [p.cost_colength_eq_of_fits f, sum, len_ball_ball t]

abbrev tens (q : Fibre σ β) : Fibre σ (α ⊕ β) where
  toSpace := p.toSpace.tens q.toSpace
  gen := Sum.elim (fun a i => p.gen a i ⊗ₖ 1) fun b i => 1 ⊗ₖ q.gen b i
  Rel := p.Rel ⊕ q.Rel
  rel := Sum.elim (fun a i => p.rel a i ⊗ₖ 1) fun b i => 1 ⊗ₖ q.rel b i
  int_gen := Sum.rec (fun a => (p.int_gen a).kronecker .one) fun a => IsInt.one.kronecker (q.int_gen a)
  int_rel := Sum.rec (fun a => (p.int_rel a).kronecker .one) fun a => IsInt.one.kronecker (q.int_rel a)

variable (q : Fibre σ β) {R' : Chart q.Row} {Y : α ⊕ β → K.Mod Unit}

theorem sum_tens (e : ordOp K R (fun _ => 1) = 1) (e' : ordOp K R' (fun _ => 1) = 1) (d) :
    (p.tens q).sum (R.tens R' d) Y = p.sum R (fun a => Y (.inl a)) ⊔ q.sum R' fun b => Y (.inr b) := by
  have a {a} (h : IsInt a) := ordOp_kronecker_one (R := R) (ordOp_eq_one.1 e') d h.ordinary
  have b {a} (h : IsInt a) := ordOp_one_kronecker (R := R') (ordOp_eq_one.1 e) d h.ordinary
  refine eq_of_forall_ge_iff fun N => ?_
  simp only [sup_le_iff, sum_le, Sum.forall, Sum.elim_inl, Sum.elim_inr, a (p.int_gen _), a (p.int_rel _), b (q.int_gen _), b (q.int_rel _)]; tauto

theorem cost_colength_tensor_left (f : Fits R' X Y) (w : ball 0 ≲ X) :
    (p.tens q).cost X Y = q.size * p.cost (X ⊔ q.sum R' fun b => Y (.inr b)) fun a => Y (.inl a) := by
  obtain ⟨R, d, g⟩ := p.exists_fits X Y R'.sites
  rw [(p.tens q).cost_colength_eq_of_fits (g.tens f d.symm), p.sum_tens q g.one f.one, p.cost_colength_eq_of_fits (R := R) ⟨g.one, Class.sup _ g.base
    (q.lies_sum (Finset.disjoint_coe.2 d).subset_compl_right fun _ => g.marks _), fun _ => g.marks _⟩, sup_comm (p.sum ..), sup_assoc]
  dsimp only; ring

theorem cost_colength_tensor_right (f : Fits R X Y) (w : ball 0 ≲ X) :
    (p.tens q).cost X Y = p.size * q.cost (X ⊔ p.sum R fun a => Y (.inl a)) fun b => Y (.inr b) := by
  obtain ⟨R', d, g⟩ := q.exists_fits X Y R.sites
  rw [(p.tens q).cost_colength_eq_of_fits (f.tens g d), p.sum_tens q f.one g.one, q.cost_colength_eq_of_fits (R := R') ⟨g.one, Class.sup _ g.base
    (p.lies_sum (Finset.disjoint_coe.2 d).subset_compl_right fun _ => g.marks _), fun _ => g.marks _⟩, sup_assoc]
  exact mul_assoc ..

variable {p q} {p' : Fibre σ α} {q' : Fibre σ β}

theorem ThetaConfigurationLe.tens_left (h : p.ThetaConfigurationLe K p' θ ε) (e : 0 ≤ ε) (q : Fibre σ β) : (p.tens q).ThetaConfigurationLe K (p'.tens q) θ (q.size * ε) := fun X Y x b y => by
  obtain ⟨R, -, f⟩ := q.exists_fits X Y
  have := q.size_pos
  grw [p.cost_colength_tensor_left q f (within_of_le x), p'.cost_colength_tensor_left q f (within_of_le x),
    h (le_sup_of_le_left x) (sup_le b (q.sum_le_ball fun _ => y _)) fun _ => y _, gens_anti _ (le_sup_left (a := X)), mul_add, mul_assoc]

theorem ThetaConfigurationLe.tens_right (h : q.ThetaConfigurationLe K q' θ ε) (e : 0 ≤ ε) (p : Fibre σ α) : (p.tens q).ThetaConfigurationLe K (p.tens q') θ (p.size * ε) := fun X Y x b y => by
  obtain ⟨R, -, f⟩ := p.exists_fits X Y
  have := p.size_pos
  grw [p.cost_colength_tensor_right q f (within_of_le x), p.cost_colength_tensor_right q' f (within_of_le x),
    h (le_sup_of_le_left x) (sup_le b (p.sum_le_ball fun _ => y _)) fun _ => y _, gens_anti _ (le_sup_left (a := X)), mul_add, mul_assoc]

theorem ThetaConfigurationLe.square (h : p.ThetaConfigurationLe K p' θ ε) (e : 0 ≤ ε) : (p.tens p).ThetaConfigurationLe K (p'.tens p') θ ((p.size + p'.size) * ε) :=
  add_mul p.size .. ▸ (h.tens_left e p).trans (h.tens_right e p')

end Fibre
end SteinbergForms.Deform
