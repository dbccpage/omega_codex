import Gln.GaussianModel.RationalPoints.Construction.Reading.LinearDegree
import Gln.GaussianModel.RationalPoints.Construction.Reading.ExactFunctor

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι κ σ τ E U X : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] [Variety k X]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

def onAxis (i : Fin 2) : (σ → GaussianInt) →ₗ[GaussianInt] Fin 2 × σ → GaussianInt where
  toFun a j := if j.1 = i then a j.2 else 0
  map_add' _ _ := by ext1; simp [ite_add_ite]
  map_smul' _ _ := by ext1; simp

theorem row_onAxis (i a) (p : Fin 2 × σ → M k) : M.row (onAxis i a) p = M.row a fun j => p (i, j) := by simp [M.row, onAxis, Fintype.sum_prod_type_right]

variable (E) in
def axisMap (i : Fin 2) : ShiftEquivariantMap E (Fin 2 → E) := ⟨.single ℝ (fun _ => E) i, fun z u => by ext j; by_cases h : j = i <;> simp [h]⟩

@[simp] theorem axisMap_apply (i u) : axisMap E i u = Pi.single i u := rfl

namespace FlatSheafReading
open Herm
variable {W : FlatSheaf k (Fin 2 → E) K} (y : FlatSheafReading σ W) {G G' : K.Sub Unit} {H : ℕ+} {i j : Fin 2} {a b : σ → GaussianInt} {x : Fin 2 → E} {u : E}
  {A : M k → Submodule k (ι → k)}

theorem point_apply (b : Subbundle A) : y.point H i a A = y.div H fun p => A (M.row (onAxis i a) p) := by
  simp only [row_onAxis]; exact (y.div H).point_apply b

theorem fin_point : W.Fin x (y.point H i a A) := (y.fin H x).point _ A

theorem neutral_point (h : x i = 0) : W.Neutral x (y.point H i a A) := by
  rw [point, ← (y.div H).point_map (ψ := fun p j => p (i, j)) (φ := M.row a) (by fun_prop)]
  exact LPoint.In.point ⟨by simp, fun j => by rw [LPoint.map_lines]; exact y.axis H i j h⟩ _ A

theorem neutral_diag (h : x 0 = x 1) : W.Neutral x (y.div H fun p => pencil (M.row (onAxis 0 a - onAxis 1 a) p)) := by
  have : ((y.div H).map fun p j => p (0, j) - p (1, j)).In (W.Neutral x) := ⟨by simp, fun j => by rw [LPoint.map_lines]; exact y.diag H j h⟩
  convert this.mem fun p => pencil (M.row a p) using 1
  simp only [LPoint.map_apply _ _ (rowBundle k a), M.sub_row, row_onAxis]; simp [M.row, smul_sub]

theorem point_mul (n : ℕ+) : y.point (H * n) i ((n : ℕ) • a) = y.point H i a := by
  rw [point, point, ← y.mul H n, LPoint.point_map _ _]; simp [M.row, smul_comm (M := GaussianInt) (N := ℕ), -nsmul_eq_mul]

def eta (H : ℕ+) (a : σ → GaussianInt) (G : K.Sub Unit) : Form E := .comap (axisMap E 0) (W.form (y.point H 0 a pencil ⊓ G.pow _))

theorem eta_nonneg : 0 ≤ y.eta H a G u := W.form_nonneg _ _

@[simp] theorem eta_bot : y.eta H a ⊥ = 0 := by ext; simp [eta, W.form_eq]

variable {y} [Uncountable k]

namespace Invariant
variable (h : y.Invariant G)

def degree (H : ℕ+) (x : Fin 2 → E) : Herm (Fin 2 × σ) →+ ℝ := (h.exact H x).degree (h.neutral x)

theorem degree_square (c) : h.degree H x (square c) = W.ht x ((y.div H fun p => pencil (M.row c p)) ⊓ G.pow _) := (h.exact H x).degree_square _ c

theorem degree_null {c} (n : W.Neutral x (y.div H fun p => pencil (M.row c p))) (d) : h.degree H x (square (d + c)) = h.degree H x (square d) :=
  square_add_null (fun c => h.degree_square c ▸ W.ht_nonneg ((h.exact H x).fin.mem _))
    ((h.degree_square c).trans (W.ht_of_neutral (Class.inf _ n (Class.pow _ (h.1 x))))) d

include h

theorem fin_inf : W.Fin x (y.point H i a A ⊓ G.pow ι) := Class.inf _ y.fin_point (Class.pow _ (h.fin x))

theorem ht_pencil : W.ht x (y.point H i a pencil ⊓ G.pow _) = y.eta H a G (x i) := by
  have e i x v (e : x i = v i) : W.ht x (y.point H i a pencil ⊓ G.pow _) = W.ht v (y.point H i a pencil ⊓ G.pow _) := by
    rw [← W.ht_add_neutral (v := v - x) h.fin_inf (Class.inf _ (y.neutral_point (by simp [e])) (Class.pow _ (h.1 _))), add_sub_cancel]
  rw [eta, Form.comap_apply, W.form_eq h.fin_inf, e i x (fun _ => x i) rfl, e 0 (axisMap E 0 _) (fun _ => x i) (by simp)]
  fin_cases i; rfl
  simpa [y.point_apply, degree_square] using (h.degree_null (y.neutral_diag (H := H) (a := a) (x := fun _ => x 1) rfl) (onAxis 1 a)).symm

theorem degree_onAxis : h.degree H x (square (onAxis i a)) = y.eta H a G (x i) := by rw [degree_square, ← y.point_apply .pencil, h.ht_pencil]

theorem ht_line : W.ht x (y.point H i a line ⊓ G.pow _) = 2 * y.eta H a G (x i) := by
  rw [← h.ht_pencil, y.point_apply .line, y.point_apply .pencil]; exact (h.exact H x).ht_line (h.neutral x) _

theorem degree_diff : h.degree H x (square (onAxis 0 a - onAxis 1 a)) = y.eta H a G (x 0 - x 1) := by
  have := h.degree_null (H := H) (x := x - fun _ => x 1) (y.point_apply .pencil ▸ y.neutral_point (i := 1) (a := -a) (by simp)) (onAxis 0 a)
  rwa [h.degree_onAxis, map_neg, ← sub_eq_add_neg, degree_square, ← W.ht_add_neutral (v := fun _ => x 1) (Class.inf _ ((y.fin H _).mem _) (Class.pow _ (h.fin _)))
    (Class.inf _ (y.neutral_diag rfl) (Class.pow _ (h.1 _))), sub_add_cancel, ← h.degree_square] at this

theorem degree_comb (d : i ≠ j) (m n : ℤ) : h.degree H x (square (m • onAxis i a + n • onAxis j a)) = y.eta H a G ((m : ℝ) • x i + (n : ℝ) • x j) := by
  have key (m n : ℤ) : h.degree H x (square (m • onAxis 0 a + n • onAxis 1 a)) = y.eta H a G ((m : ℝ) • x 0 + (n : ℝ) • x 1) := by
    have e (b c : Fin 2 × σ → _) : square (m • b + n • c) = (m * (m + n)) • square b + (n * (m + n)) • square c - (m * n) • square (b - c) :=
      Herm.ext' fun _ _ => by simp; ring
    simp only [e, map_sub, map_add, map_zsmul, h.degree_onAxis, h.degree_diff]; simp [Form.apply_add, Form.apply_sub]; ring
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  exacts [key m n, by rw [add_comm, key, add_comm]]

theorem exists_hom (H u) : ∃ d : Herm σ →+ ℝ, ∀ a, y.eta H a G u = d (square a) := by
  classical
  refine ⟨(h.degree H fun _ => u).comp (Herm.pull fun j => onAxis 0 (Pi.single j 1)), fun a => ?_⟩
  simp only [AddMonoidHom.comp_apply, pull_sq, ← map_smul, ← map_sum, h.degree_onAxis, ← pi_eq_sum_univ']

theorem eta_smul (c : GaussianInt) : y.eta H (c • a) G u = c.norm * y.eta H a G u := by obtain ⟨d, e⟩ := h.exists_hom H u; simp [e, sq_smul, -GaussianInt.intCast_real_norm]

theorem parallelogram : y.eta H (a + b) G u + y.eta H (a - b) G u = 2 * y.eta H a G u + 2 * y.eta H b G u := by
  obtain ⟨d, e⟩ := h.exists_hom H u; simpa [e] using congrArg d (sq_add_sq a b)

theorem eta_one (H : ℕ+) : y.eta 1 a G u = (H : ℝ) ^ 2 * y.eta H a G u := by
  rw [eta, ← y.point_mul H, one_mul, ← eta, ← Nat.cast_smul_eq_nsmul GaussianInt, h.eta_smul]; simp [sq]

theorem eta_mono (h' : y.Invariant G') (l : G ≤ G') : y.eta H a G u ≤ y.eta H a G' u := by
  have := W.ht_inf_neutral (h'.fin_inf (H := H) (i := 0) (a := a) (A := pencil)) (Class.pow _ (h.1 fun _ => u))
  rwa [inf_assoc, inf_of_le_right (pow_mono (κ := Fin 2) l), h.ht_pencil, h'.ht_pencil] at this

theorem ht_piece (h' : y.Invariant G') (l : G ≤ G') : W.ht x (y.point H i a pencil ⊓ G'.pow _ ⊔ G.pow _) = y.eta H a G' (x i) - y.eta H a G (x i) := by
  rw [← h.ht_pencil, ← h'.ht_pencil, y.point_apply .pencil]; exact eq_sub_of_add_eq (h.ht_subquot h' l (rowBundle k _) H x)

theorem rk_pencil : rk (y.point H i a pencil ⊓ G.pow _) = rk G := by
  rw [y.point_apply .pencil, (h.2 H).rk_eq, ← y.point_apply .pencil, Point.rk_pencil_eq, one_mul]

theorem rk_piece (h' : y.Invariant G') (l : G ≤ G') : rk (y.point H i a pencil ⊓ G'.pow _ ⊔ G.pow _) = rk G' + rk G := by
  rw [eq_sub_of_add_eq (rk_sup_add_inf ..), inf_assoc, inf_of_le_right (pow_mono (κ := Fin 2) l), h.rk_pencil, h'.rk_pencil]; simp; ring

theorem eta_modular (h' : y.Invariant G') : y.eta H a (G ⊔ G') u + y.eta H a (G ⊓ G') u = y.eta H a G u + y.eta H a G' u := by
  have l : G ⊓ G' ≤ G := inf_le_left
  have l' : G' ≤ G ⊔ G' := le_sup_right
  have p := (h.inf h').ht_piece (H := H) (a := a) (x := fun _ => u) (i := 0) h l
  have q := h'.ht_piece (H := H) (a := a) (x := fun _ => u) (i := 0) (h.sup h') l'
  have e : y.point H 0 a pencil ⊓ G.pow _ ⊔ G'.pow _ = y.point H 0 a pencil ⊓ (G ⊔ G').pow _ ⊔ G'.pow _ := eq_of_le_of_rk_le (by gcongr; simp) <| by
    rw [h'.rk_piece (h.sup h') l', eq_sub_of_add_eq (rk_sup_add_inf (_ ⊓ _) _), inf_assoc, ← pow_inf, h.rk_pencil, (h.inf h').rk_pencil]
    simp; linarith [rk_sup_add_inf G G']
  have f := h.fin_inf (H := H) (a := a) (x := fun _ => u) (i := 0) (A := pencil)
  have r := W.ht_sup_neutral (Class.sup _ f (Class.pow _ ((h.inf h').fin _))) (Class.pow _ (h'.1 _))
  have s := W.ht_inf_neutral (Class.sup _ f (Class.pow _ (h'.fin _))) (Class.pow _ (h.1 _))
  rw [sup_assoc, sup_of_le_right (pow_mono (κ := Fin 2) inf_le_right), e] at r
  rw [sup_inf_assoc_of_le _ inf_le_right, ← pow_inf, inf_comm G', e] at s; linarith

end Invariant

variable (y)

theorem embeds {A B : QuotientVectorBundle (Fin 2 × σ → M k)} (h : Injects A B) (H) : W.Embeds (y.div H A.bot) (y.div H A.top) (y.div H B.bot) := by
  obtain ⟨ι, _, C, f, g, b, o, i⟩ := h
  have c := QuotientVectorBundle.comap_bundle b A o
  have m x := y.fin H x
  refine ⟨fun x => ⟨(m x).mem _, (m x).mem _, (m x).mem _⟩, ι, ‹_›, _, y.div H C, f, g, fun x => (m x).mem _, ?_,
    ((y.div H).inter f b A.bot_bundle c fun _ _ => .rfl).symm, ((y.div H).inter g b B.bot_bundle c fun p v => and_congr_right fun m => (i p v m).2).symm, fun x => ?_⟩
  · rw [← (y.div H).image f b A.top_bundle o, sup_eq_left]; exact (y.div H).mono A.bot_bundle A.top_bundle A.le
  · obtain ⟨χ, -, e, -⟩ := Vect.exists_adds (fun A => W.ht x (y.div H A)) fun f _ _ _ => (y.exact H x).ht_eq' f
    exact ((e ⟨b, c, fun _ => inf_le_left⟩).symm.trans ((congrArg χ (QuotientVectorBundle.Covers.cls_eq (f := f) ⟨o, fun _ _ => .rfl⟩)).trans (e A))).le

theorem exists_embeds (d : i ≠ j) (H a) (n : ℕ+) : ∃ (κ : Type) (_ : Finite κ) (X : K.Sub κ),
    W.Embeds ((y.point H j a pencil).right _) ((y.point H i a pencil).left _ ⊔ (y.point H j a pencil).right _) X ∧
      ∀ x, W.form X x = y.eta H a ⊤ ((2 - n ^ 2 : ℝ) • x i + (2 + n ^ 2 : ℝ) • x j) / (n : ℝ) ^ 2 := by
  obtain ⟨B, top, cls, inj⟩ := exists_injects k (onAxis i a) (onAxis j a) n
  refine ⟨_, inferInstance, y.div (H * (2 * n)) B.bot, ?_, fun x => ?_⟩
  · have := y.embeds inj (H * (2 * n))
    dsimp only at this
    rw [LPoint.sup_eq _ (.tensor (rowBundle k _) (.const ⊤)) (opposite k 0 _).bot_bundle (opposite k _ _).top_bundle, LPoint.tensor_eq _ (rowBundle k _) (.const ⊤),
      LPoint.tensor_eq _ (.const ⊤) (rowBundle k _)] at this
    rw [← y.point_mul (2 * n), ← y.point_mul (i := i) (2 * n), y.point_apply .pencil, y.point_apply .pencil, map_nsmul, map_nsmul]
    simp only [LPoint.top, LPoint.base_eq_top, pow_top, tens_top, top_tens] at this; exact this
  · have h : y.Invariant ⊤ := .top
    have e : _ = _ * h.degree (H * (2 * n)) x _ := (h.exact _ x).degree_eq (r := 4) _ cls
    rw [h.degree_comb d, show B.top = _ from funext top] at e
    have s := (h.eta_one (a := a) (u := (2 - n ^ 2 : ℝ) • x i + (2 + n ^ 2 : ℝ) • x j) H).symm.trans (h.eta_one (H * (2 * n)))
    rw [W.form_eq ((y.fin _ x).mem _)]; simp [mul_pow, mul_assoc] at e s
    rw [e, s]; field

end FlatSheafReading
end GaussianFoundations.Points.Construction
