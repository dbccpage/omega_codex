import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Chains
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Embedding
import Gln.GaussianModel.RationalPoints.Construction.Restriction.DivisorIntegrals

set_option linter.dupNamespace false
noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Product Finset
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U U₁ U₂ I ι κ : Type} [Finite ι] [Finite κ]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁]
  [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] [c.spectrum.Growth] {f₁ : ShiftEquivariantMap U U₁} {f₂ : ShiftEquivariantMap U U₂}

structure Stages.Frame (W : Stages c U I) where
  (bot lo hi top : W.Family Unit)
  inside (n j x) : Inside (W n j).vars ((W n j).probe x) W.sites (bot n j) (lo n j) (hi n j) (top n j)
  le_lo (n j) : (W n j).lo ≤ lo n j
  hi_eq (n j) : hi n j = (W n j).hi ⊔ lo n j
  rk_eq (n j) : rk (hi n j) - rk (lo n j) = (W n j).size
  deg_eq (n j x) : (W n j).vars.deg ((W n j).probe x) (hi n j) - (W n j).vars.deg ((W n j).probe x) (lo n j) =
    (W n j).vars.deg ((W n j).probe x) (W n j).hi - (W n j).vars.deg ((W n j).probe x) (W n j).lo

variable {W : Stages c U I} {W₁ : Stages c U₁ I} {W₂ : Stages c U₂ I} {𝒰 : Ultrafilter I}

@[reducible] def Stages.Frame.stages (φ : W.Frame) : Stages c U I where
  stage n := ⟨(W n).J, fun j => ⟨(W n j).vars, (W n j).probe, φ.lo n j, φ.hi n j, (W n j).form, fun x => (φ.inside n j x).inner⟩, (W n).weight, (W n).nonneg⟩
  sites := W.sites
  countable := W.countable
  subset := W.subset
  on_lo n j := (φ.inside n j 0).on_lo
  on_hi n j := (φ.inside n j 0).on_hi

namespace Stages
variable (W₁ W₂) (d : Disjoint W₁.sites W₂.sites) (f₁ f₂)

theorem inside (W : Stages c U I) (n j x) : Inside (W n j).vars ((W n j).probe x) W.sites (W n j).lo (W n j).lo (W n j).hi (W n j).hi :=
  ⟨(W n j).subq x, (W n j).subq x, le_rfl, le_rfl, W.on_lo n j, W.on_lo n j, W.on_hi n j, W.on_hi n j⟩

@[reducible] def prod : Stages c U I :=
  have h (n) (j : (W₁ n).J × (W₂ n).J) (x) := (W₁.inside n j.1 (f₁ x)).prod (W₂.inside n j.2 (f₂ x))
    (joins_union (W₁.subset ..) ((W₂.subset ..).trans d.subset_compl_left) ..) d.subset_compl_left Set.subset_union_left Set.subset_union_right
  { stage n := ⟨(W₁ n).J × (W₂ n).J, fun j => ⟨(W₁ n j.1).vars.union (W₂ n j.2).vars (d.mono (W₁.subset ..) (W₂.subset ..)),
      (W₁ n j.1).vars.keep.comp ((W₁ n j.1).probe.comp f₁) + (W₂ n j.2).vars.keep.comp ((W₂ n j.2).probe.comp f₂), _, _,
      Form.comap f₁ (W₁ n j.1).form + Form.comap f₂ (W₂ n j.2).form, fun x => (h n j x).outer⟩,
      fun j => (W₁ n).weight j.1 * (W₂ n).weight j.2, fun _ => mul_nonneg ((W₁ n).nonneg _) ((W₂ n).nonneg _)⟩
    sites := W₁.sites ∪ W₂.sites
    countable := W₁.countable.union W₂.countable
    subset n j := (Vars.union_sites (d.mono (W₁.subset n j.1) (W₂.subset n j.2))).trans_subset (Set.union_subset_union (W₁.subset ..) (W₂.subset ..))
    on_lo n j := (h n j 0).on_bot
    on_hi n j := (h n j 0).on_top }

def toProd : (prod f₁ f₂ W₁ W₂ d).Prod W₁ W₂ f₁ f₂ :=
  ⟨fun _ => (·.1), fun _ => (·.2), fun _ => Function.bijective_id, d, Set.subset_union_left, Set.subset_union_right, fun n j =>
    have e := d.mono (W₁.subset n j.1) (W₂.subset n j.2)
    ⟨Vars.le_union_left e, Vars.le_union_right e, rfl, axes_disjoint e, fun _ => rfl, fun _ => rfl, le_rfl,
      sup_le_sup inf_le_left inf_le_right, left_eq_sup.2 (prod f₁ f₂ W₁ W₂ d n j).lo_le_hi⟩, fun _ _ => rfl⟩

theorem plain_toProd : (toProd f₁ f₂ W₁ W₂ d).Plain := fun _ _ => rfl

end Stages

namespace Stages.Prod
variable {p : W.Prod W₁ W₂ f₁ f₂} (h : p.Plain) (φ₁ : W₁.Frame) (φ₂ : W₂.Frame)

def Plain.frame : W.Frame where
  bot n j := φ₁.bot n (p.fst n j) ⊓ φ₂.top n (p.snd n j) ⊔ φ₁.top n (p.fst n j) ⊓ φ₂.bot n (p.snd n j)
  lo n j := cell (φ₁.bot n (p.fst n j)) (φ₁.top n (p.fst n j)) (φ₂.lo n (p.snd n j)) (φ₂.hi n (p.snd n j)) (φ₂.top n (p.snd n j)) (φ₁.lo n (p.fst n j))
  hi n j := cell (φ₁.bot n (p.fst n j)) (φ₁.top n (p.fst n j)) (φ₂.lo n (p.snd n j)) (φ₂.hi n (p.snd n j)) (φ₂.top n (p.snd n j)) (φ₁.hi n (p.fst n j))
  top n j := φ₁.top n (p.fst n j) ⊓ φ₂.top n (p.snd n j)
  inside n j x := (φ₁.inside ..).prod (φ₂.inside ..) ((p.piece n j).joins (W₁.lies ..) (p.lies ..) x) p.disjoint.subset_compl_left p.left p.right
  le_lo n j := (le_inf ((W n j).lo_le_hi.trans (h n j).le) (p.piece n j).lo_le).trans <| (corner (Piece.lo_le_hi _) (Piece.lo_le_hi _)).le.trans <|
    (sup_le_sup (inf_le_inf (φ₁.le_lo ..) (le_sup_left.trans (φ₂.hi_eq ..).ge)) (inf_le_inf (le_sup_left.trans (φ₁.hi_eq ..).ge) (φ₂.le_lo ..))).trans
      ((φ₁.inside n _ 0).cell_spec (φ₂.inside n _ 0)).1
  hi_eq n j := by
    have a := φ₁.inside n (p.fst n j) 0
    have b := φ₂.inside n (p.snd n j) 0
    obtain ⟨l, -, e⟩ := a.cell_spec b
    have u := (On.indep (W₁.on_hi n (p.fst n j)) b.on_hi p.disjoint).sup_inf (On.indep a.on_lo b.on_hi p.disjoint)
    have v := (On.indep (W₁.on_hi n (p.fst n j)) (W₂.on_hi n (p.snd n j)) p.disjoint).inf_sup (On.indep (W₁.on_hi n (p.fst n j)) b.on_lo p.disjoint)
    rw [← φ₁.hi_eq] at u; rw [← φ₂.hi_eq] at v
    rw [e, u, v, h n j, sup_assoc, sup_assoc, sup_eq_right.2 (le_sup_left.trans l),
      sup_eq_right.2 ((inf_le_inf_right _ (le_sup_left.trans (φ₁.hi_eq ..).ge)).trans (le_sup_right.trans l))]
  rk_eq n j := by
    have s := (p.piece n j).joins (W₁.lies ..) (p.lies ..) 0
    rw [((φ₁.inside ..).slopes (φ₂.inside ..) s p.disjoint.subset_compl_left).2.1, φ₁.rk_eq, φ₂.rk_eq, Piece.size.eq_1 (W n j), (p.piece n j).hi]
    exact (s.deg_unit (Piece.subq ..) (Piece.subq ..) (W₁.on_lo ..) (W₁.on_hi ..) (p.lies ..).lo (p.lies ..).hi ((p.piece n j).hi ▸ (W n j).subq 0)
      (p.piece n j).le_lo (p.piece n j).lo_le).1.symm
  deg_eq n j x := by
    have s := (p.piece n j).joins (W₁.lies ..) (p.lies ..) x
    rw [((φ₁.inside ..).slopes (φ₂.inside ..) s p.disjoint.subset_compl_left).2.2, φ₁.rk_eq, φ₂.rk_eq, φ₁.deg_eq, φ₂.deg_eq, (p.piece n j).hi]
    exact (s.deg_unit (Piece.subq ..) (Piece.subq ..) (W₁.on_lo ..) (W₁.on_hi ..) (p.lies ..).lo (p.lies ..).hi ((p.piece n j).hi ▸ (W n j).subq x)
      (p.piece n j).le_lo (p.piece n j).lo_le).2.symm

@[simps] def Plain.lex : (h.frame φ₁ φ₂).stages.Prod φ₁.stages φ₂.stages f₁ f₂ :=
  ⟨p.fst, p.snd, p.bijective, p.disjoint, p.left, p.right, fun n j =>
    have s := (φ₁.inside n (p.fst n j) 0).cell_spec (φ₂.inside n (p.snd n j) 0)
    have q := p.piece n j
    ⟨q.left, q.right, q.axes, q.disjoint, q.probe, q.form, s.1, s.2.1, s.2.2⟩, p.weight⟩

end Stages.Prod

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ U₁] [FiniteDimensional ℝ U₂]

theorem Product.exists_small {q : Form U} (p : q.PosDef) (f : ShiftEquivariantMap U U₁) {δ : ℝ} (d : 0 < δ) : ∃ r : Form U₁, r.PosDef ∧ ∀ x, r (f x) ≤ δ * q x := by
  obtain ⟨r, s⟩ := Form.exists_posDef (S := c.spectrum) U₁
  obtain ⟨C, l⟩ := Cut.exists_form_le p (Form.comap f r)
  obtain ⟨ε, e, b⟩ := exists_pos_mul_lt d C
  refine ⟨ε • r, fun x n => mul_pos e (s x n), fun x => ?_⟩
  have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (l x)) e.le
  simp only [Form.comap_apply, Form.smul_apply] at this ⊢
  nlinarith [p.nonneg x]

theorem Product.exists_large (g h : Form U) : ∃ r : Form U, ∀ x, g x ^ 4 ≤ r x ^ 4 ∧ h x ^ 4 ≤ r x ^ 4 := by
  obtain ⟨r, s⟩ := Form.exists_posDef (S := c.spectrum) U
  obtain ⟨A, a⟩ := Cut.exists_form_le s g
  obtain ⟨B, b⟩ := Cut.exists_form_le s h
  have k {x t C} (l : |t| ≤ C * r x) (m : C ≤ max A B) : t ^ 4 ≤ (max A B * r x) ^ 4 :=
    (Even.pow_abs ⟨2, rfl⟩ t).ge.trans (pow_le_pow_left₀ (abs_nonneg t) (l.trans (mul_le_mul_of_nonneg_right m (s.nonneg x))) 4)
  exact ⟨max A B • r, fun x => ⟨k (a x) (le_max_left ..), k (b x) (le_max_right ..)⟩⟩

theorem Ensemble.size_nonneg' (E : Ensemble c U Unit) : 0 ≤ E.size :=
  sum_nonneg fun m _ => mul_nonneg (E.nonneg m) (sum_nonneg fun t _ => sub_nonneg.2 (rk_mono ((E m).subq t 0).3))

namespace Ensemble
variable {E₁ : Ensemble c U₁ Unit} {E₂ : Ensemble c U₂ Unit} {S : Set Site} (f₁ f₂) (p : ∀ m : E₁.M × E₂.M, Member.Pair S (E₁ m.1) (E₂ m.2))

@[reducible] def prod : Ensemble c U Unit :=
  ⟨E₁.M × E₂.M, fun m => (p m).prod f₁ f₂, fun m => E₁.weight m.1 * E₂.weight m.2, fun _ => mul_nonneg (E₁.nonneg _) (E₂.nonneg _)⟩

private theorem sum_prod (f : E₁.M → ℝ) (g : E₂.M → ℝ) :
    (∑ m, E₁.weight m * f m) * ∑ m, E₂.weight m * g m = ∑ m : E₁.M × E₂.M, E₁.weight m.1 * E₂.weight m.2 * (f m.1 * g m.2) := by
  rw [sum_mul_sum, Fintype.sum_prod_type]; simp only [mul_mul_mul_comm]

theorem size_prod : (prod f₁ f₂ p).size = E₁.size * E₂.size := by simp only [size, sum_prod, Member.Pair.sum_size]

theorem var_prod (x) : (prod f₁ f₂ p).var x ≤ 2 * (E₁.var (f₁ x) * E₂.size + E₁.size * E₂.var (f₂ x)) := by
  simp only [var, size, sum_prod, ← sum_add_distrib]
  rw [mul_sum]
  exact sum_le_sum fun m _ => (mul_le_mul_of_nonneg_left ((p m).var_le f₁ f₂ x) ((prod f₁ f₂ p).nonneg m)).trans_eq (by ring)

theorem disc_prod (x v) : (prod f₁ f₂ p).disc x v = E₁.disc (f₁ x) (f₁ v) * E₂.size + E₁.size * E₂.disc (f₂ x) (f₂ v) := by
  simp only [disc, size, sum_prod, ← sum_add_distrib, Member.Pair.disc_eq]
  exact sum_congr rfl fun m _ => by ring

end Ensemble

namespace Stages

protected structure Frame.Flat (φ : W.Frame) (𝒰 : Ultrafilter I) (B : ℝ) : Prop where
  size : Tendsto (fun n => (φ.stages n).size) 𝒰 (𝓝 1)
  moments : ∃ g, ∀ q : Form U, q.PosDef → ∀ᶠ n in 𝒰, ∃ E : (φ.stages n).Cover, E.Good W.sites q ∧ E.size ≤ B ∧ E.Moments g ∧
    ∀ j, (E.member (E.index j).1).bot = φ.bot n j ∧ (E.member (E.index j).1).top = φ.top n j

theorem Frame.Flat.isFlat {φ : W.Frame} {B} (h : φ.Flat 𝒰 B) : φ.stages.IsFlat 𝒰 (.ofReal B) :=
  ⟨h.size, h.moments.imp fun _ h q p => (h q p).mono fun _ ⟨E, g, b, m, _⟩ => ⟨E, g, ENNReal.ofReal_le_ofReal b, m⟩⟩

@[reducible] def frame (W : Stages c U I) (bot top : W.Family Unit)
    (h : ∀ n j x, Inside (W n j).vars ((W n j).probe x) W.sites (bot n j) (W n j).lo (W n j).hi (top n j)) : W.Frame :=
  ⟨bot, fun n j => (W n j).lo, fun n j => (W n j).hi, top, h, fun _ _ => le_rfl, fun n j => left_eq_sup.2 (W n j).lo_le_hi, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem IsFlat.exists_frame [Unbounded (𝒰 : Filter I)] {B} (h : W.IsFlat 𝒰 B) (b : B ≠ ∞) : ∃ bot top i, (W.frame bot top i).Flat 𝒰 B.toReal := by
  obtain ⟨r, s⟩ := Form.exists_posDef (S := c.spectrum) U
  obtain ⟨m, cover⟩ := h.moments
  obtain ⟨ε, e, t, g⟩ := exists_slow_pos fun ε e => cover (ε • r) fun x n => mul_pos e (s x n)
  have this (n) : ∃ bot top : (W n).J → L.Sub Unit, (∀ j x, Inside (W n j).vars ((W n j).probe x) W.sites (bot j) (W n j).lo (W n j).hi (top j)) ∧
      ((∃ E : (W n).Cover, E.Good W.sites (ε n • r) ∧ .ofReal E.size ≤ B ∧ E.Moments m) → ∃ E : (W n).Cover, E.Good W.sites (ε n • r) ∧
        E.size ≤ B.toReal ∧ E.Moments m ∧ ∀ j, (E.member (E.index j).1).bot = bot j ∧ (E.member (E.index j).1).top = top j) := by
    by_cases k : ∃ E : (W n).Cover, E.Good W.sites (ε n • r) ∧ .ofReal E.size ≤ B ∧ E.Moments m
    · obtain ⟨E, g, l, m⟩ := k
      exact ⟨_, _, fun j x => by rw [E.piece_eq j]; exact (g.regular _).inside (g.on _) _ x,
        fun _ => ⟨E, g, (ENNReal.ofReal_le_iff_le_toReal b).1 l, m, fun _ => ⟨rfl, rfl⟩⟩⟩
    · exact ⟨_, _, W.inside n, k.elim⟩
  choose bot top i k using this
  refine ⟨bot, top, i, h.size, m, fun q p => ?_⟩
  filter_upwards [g, Cut.eventually_form_le (g := fun n => ε n • r) p (fun x => by simpa using t.mul_const (r x)) one_pos] with n g l
  obtain ⟨E, g, f⟩ := k n g
  have l (x) : (ε n • r) x ≤ q x := by linarith [l x, le_abs_self ((ε n • r) x)]
  have z (x) : 0 ≤ (ε n • r) x := mul_nonneg (e n).le (s.nonneg x)
  exact ⟨E, ⟨⟨fun x => (g.var x).trans (pow_le_pow_left₀ (z x) (l x) 2), fun x v => (g.disc x v).trans (mul_le_mul (l x) (l v) (z v) (p.nonneg x))⟩,
    g.regular, g.on, fun x => (g.centre x).trans (pow_le_pow_left₀ (z x) (l x) 2)⟩, f⟩

namespace Prod
variable (p : W.Prod W₁ W₂ f₁ f₂)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ U₁] [FiniteDimensional ℝ U₂] in
theorem size_piece (n j) : (W n j).size = (W₁ n (p.fst n j)).size * (W₂ n (p.snd n j)).size := by
  rw [Piece.size.eq_1 (W n j), (p.piece n j).hi]
  exact (((p.piece n j).joins (W₁.lies ..) (p.lies ..) 0).deg_unit (Piece.subq ..) (Piece.subq ..) (W₁.on_lo ..) (W₁.on_hi ..) (p.lies ..).lo (p.lies ..).hi
    ((p.piece n j).hi ▸ (W n j).subq 0) (p.piece n j).le_lo (p.piece n j).lo_le).1

include p in
omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ U₁] [FiniteDimensional ℝ U₂] in
theorem size_eq (n) : (W n).size = (W₁ n).size * (W₂ n).size :=
  ((W n).sum_congr (p.size_piece n)).trans (p.sum_mul n (fun j => (W₁ n j).size) fun j => (W₂ n j).size)

theorem mean_le {n} {f : (W n).J → ℝ} {g : (W₁ n).J → ℝ} {h : (W₂ n).J → ℝ} {C a : ℝ} (s₁ : (W₁ n).size ≤ 2) (s₂ : (W₂ n).size ≤ 2)
    (l₁ : (W₁ n).sum (fun j => (W₁ n j).size * g j) ≤ a) (l₂ : (W₂ n).sum (fun j => (W₂ n j).size * h j) ≤ a) (z : 0 ≤ a) (z' : 0 ≤ C)
    (l : ∀ j, f j ≤ C * (g (p.fst n j) + h (p.snd n j))) : (W n).sum (fun j => (W n j).size * f j) ≤ C * (a * 2 + 2 * a) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul l₁ s₂ (W₂ n).size_nonneg z) (mul_le_mul_of_nonneg s₁ l₂ (W₁ n).size_nonneg z)) z')
  rw [Stage.size, Stage.size, ← p.sum_mul, ← p.sum_mul, ← Stage.sum_add, ← Stage.sum_const_mul]
  exact (W n).sum_le fun j => (mul_le_mul_of_nonneg_left (l j) (W n j).size_nonneg).trans_eq (by rw [p.size_piece]; ring)

variable {p} (h : p.Plain) {φ₁ : W₁.Frame} {φ₂ : W₂.Frame} {B₁ B₂ : ℝ}

set_option maxHeartbeats 400000 in
theorem Plain.flat (a : φ₁.Flat 𝒰 B₁) (b : φ₂.Flat 𝒰 B₂) : (h.frame φ₁ φ₂).Flat 𝒰 (B₁ * B₂) where
  size := by simpa only [(h.lex φ₁ φ₂).size_eq, mul_one] using a.size.mul b.size
  moments := by
    obtain ⟨r₁, cover₁⟩ := a.moments
    obtain ⟨r₂, cover₂⟩ := b.moments
    obtain ⟨r, large⟩ := exists_large (Form.comap f₁ r₁) (Form.comap f₂ r₂)
    refine ⟨(3 : ℝ) • r, fun q s => ?_⟩
    obtain ⟨δ, d, small⟩ : ∃ δ > 0, δ ^ 2 * 8 ≤ 1 ∧ δ ^ 2 * (2 * (B₁ + B₂)) ≤ 1 :=
      have t (C : ℝ) : ∀ᶠ δ : ℝ in 𝓝 0, δ ^ 2 * C ≤ 1 := (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const one_pos
      ((t _).and (t _)).exists_gt
    obtain ⟨q₁, p₁, l₁⟩ := exists_small s f₁ d
    obtain ⟨q₂, p₂, l₂⟩ := exists_small s f₂ d
    filter_upwards [cover₁ q₁ p₁, cover₂ q₂ p₂, a.size.eventually_le_const one_lt_two, b.size.eventually_le_const one_lt_two]
      with n ⟨E₁, g₁, b₁, ⟨o₁, m₁⟩, e₁⟩ ⟨E₂, g₂, b₂, ⟨o₂, m₂⟩, e₂⟩ s₁ s₂
    have mono {U' : Type} [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule c.spectrum U'] {m : Member c U' Unit} {S T} (o : m.IsChainOnSites S) (l : S ⊆ T) : m.IsChainOnSites T :=
      ⟨o.1.trans l, On.mono o.2 l, On.mono o.3 l, fun t => On.mono (o.4 t) l, fun t => On.mono (o.5 t) l⟩
    have pair (m : E₁.M × E₂.M) : Member.Pair W₁.sites (E₁.member m.1) (E₂.member m.2) :=
      ⟨g₁.regular _, g₂.regular _, g₁.on _, mono (g₂.on _) p.disjoint.subset_compl_left⟩
    have v₁ (j) := Piece.mk.inj (E₁.piece_eq j)
    have v₂ (j) := Piece.mk.inj (E₂.piece_eq j)
    let E := Ensemble.prod f₁ f₂ pair
    have z (x v) : 0 ≤ δ * q x * (δ * q v) := by have := s.nonneg x; have := s.nonneg v; positivity
    have k₁ (x v) : q₁ (f₁ x) * q₁ (f₁ v) ≤ δ * q x * (δ * q v) := mul_le_mul (l₁ x) (l₁ v) (p₁.nonneg _) (mul_nonneg d.le (s.nonneg x))
    have k₂ (x v) : q₂ (f₂ x) * q₂ (f₂ v) ≤ δ * q x * (δ * q v) := mul_le_mul (l₂ x) (l₂ v) (p₂.nonneg _) (mul_nonneg d.le (s.nonneg x))
    have bound {x v A A'} (l : A ≤ q₁ (f₁ x) * q₁ (f₁ v)) (l' : A' ≤ q₂ (f₂ x) * q₂ (f₂ v)) : 2 * (A * E₂.size + E₁.size * A') ≤ q x * q v := by
      linarith only [mul_le_mul (l.trans (k₁ x v)) b₂ E₂.size_nonneg' (z x v), mul_le_mul_of_nonneg b₁ (l'.trans (k₂ x v)) E₁.size_nonneg' (z x v),
        mul_le_mul_of_nonneg_right small.2 (mul_nonneg (s.nonneg x) (s.nonneg v))]
    refine ⟨⟨E, ⟨fun j => ⟨((E₁.index (p.fst n j)).1, (E₂.index (p.snd n j)).1), (E₂.index (p.snd n j)).2, (E₁.index (p.fst n j)).2⟩, fun i j e => ?_⟩,
      fun j => ?_, fun j => ?_⟩, ⟨⟨fun x => ?_, fun x v => ?_⟩, fun m => (pair m).regular .., fun m => (pair m).prod_on _ _ (mono (g₁.on _) p.left)
        (mono (g₂.on _) p.right), fun x => ?_⟩, ?_, ⟨fun m => Form.comap f₁ (o₁ m.1) + Form.comap f₂ (o₂ m.2), fun x => ?_⟩, fun j => ?_⟩
    · exact (p.bijective n).1 (congrArg₂ _ (E₁.index.injective (congrArg (fun t : Σ m, (E.member m).T => (⟨t.1.1, t.2.2⟩ : Σ m, (E₁.member m).T)) e))
        (E₂.index.injective (congrArg (fun t : Σ m, (E.member m).T => (⟨t.1.2, t.2.1⟩ : Σ m, (E₂.member m).T)) e)))
    · obtain ⟨a₁, a₂, a₃, a₄, -⟩ := v₁ (p.fst n j)
      obtain ⟨c₁, c₂, c₃, c₄, -⟩ := v₂ (p.snd n j)
      have r := p.piece n j
      have u := p.disjoint.mono (g₁.on (E₁.index (p.fst n j)).1).1 (g₂.on (E₂.index (p.snd n j)).1).1
      refine (Piece.mk.injEq ..).mpr ⟨Vars.ext (r.axes.trans (congrArg₂ (·.axes ∪ ·.axes) a₁ c₁)) fun F m => ?_, ShiftEquivariantMap.ext fun x => ?_, ?_, ?_, rfl⟩
      · rcases mem_union.1 (r.axes ▸ m) with m | m
        · exact (r.left m).2.trans ((congrArg (·.w F) a₁).trans (Vars.le_union_left u (a₁ ▸ m)).2.symm)
        · exact (r.right m).2.trans ((congrArg (·.w F) c₁).trans (Vars.le_union_right u (c₁ ▸ m)).2.symm)
      · rw [r.probe, a₁, a₂, c₁, c₂]; rfl
      all_goals simp only [Plain.frame, a₃, a₄, c₃, c₄, ← (e₁ _).1, ← (e₁ _).2, ← (e₂ _).2]; rfl
    · rcases E₁.weight_eq (p.fst n j) with u | u
      · exact .inl ((p.weight n j).trans (mul_eq_zero_of_left u _))
      · exact (E₂.weight_eq (p.snd n j)).imp (fun v => (p.weight n j).trans (mul_eq_zero_of_right _ v)) fun v => (p.weight n j).trans (congrArg₂ _ u v)
    · exact (Ensemble.var_prod f₁ f₂ pair x).trans ((bound ((g₁.var (f₁ x)).trans_eq (sq _)) ((g₂.var (f₂ x)).trans_eq (sq _))).trans (sq _).ge)
    · exact (Ensemble.disc_prod f₁ f₂ pair x v).trans_le
        (by linarith only [bound (g₁.disc (f₁ x) (f₁ v)) (g₂.disc (f₂ x) (f₂ v)), mul_nonneg (s.nonneg x) (s.nonneg v)])
    · refine ((h.lex φ₁ φ₂).mean_le (C := 2) s₁ s₂ ((g₁.centre (f₁ x)).trans ((sq _).trans_le (k₁ x x)))
        ((g₂.centre (f₂ x)).trans ((sq _).trans_le (k₂ x x))) (z x x) zero_le_two fun j => le_trans (le_of_eq ?_) (add_sq_le ..)).trans ?_
      · exact congrArg (· ^ 2) ((congrArg (· - _) ((p.piece n j).form x)).trans (add_sub_add_comm ..))
      · linarith only [mul_le_mul_of_nonneg_right small.1 (sq_nonneg (q x))]
    · exact (Ensemble.size_prod f₁ f₂ pair).trans_le (mul_le_mul b₁ b₂ E₂.size_nonneg' (E₁.size_nonneg'.trans b₁))
    · refine ((h.lex φ₁ φ₂).mean_le (C := 2 ^ 3) s₁ s₂ ((m₁ (f₁ x)).trans (large x).1) ((m₂ (f₂ x)).trans (large x).2) (by positivity) (by norm_num)
        fun j => le_trans (le_of_eq ?_) (Even.add_pow_le (n := 4) ⟨2, rfl⟩)).trans ?_
      · exact congrArg (· ^ 4) ((congrArg (· - _) ((p.piece n j).form x)).trans (add_sub_add_comm ..))
      · rw [Form.smul_apply]; linarith only [sq_nonneg (r x ^ 2)]
    · simp only [Plain.frame, ← (e₁ _).1, ← (e₁ _).2, ← (e₂ _).1, ← (e₂ _).2]; exact ⟨rfl, rfl⟩

end Prod
end Stages
end GaussianFoundations.Points.Construction.Flat
