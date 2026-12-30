import Gln.GaussianModel.SteinbergForms.Deformation.ColengthCost.Corank
import Gln.GaussianModel.SteinbergForms.Theta.Adic.MatrixConfigurations

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Matrix Theta Lin.Sub
open Fintype (card)

variable {K : Lin} [Tensor K] {α : Type} [Fintype α] [DecidableEq α]

theorem Sections.sup_blocks {E : α → K.Map Unit Unit} (s : ∑ a, E a = 1) {Z : α → K.Sub Unit} (h : ∀ a b, ∀ x ∈ Z b, E a x = if a = b then x else 0) :
    (∀ x, x ∈ Finset.univ.sup Z ↔ ∀ a, E a x ∈ Z a) ∧ rk (Finset.univ.sup Z) = ∑ a, rk (Z a) := by
  refine ⟨fun x => ⟨fun m a => Lin.Map.mem_preimage.1 (Finset.sup_le (f := Z) (a := (E a).preimage (Z a)) (fun b _ y n => ?_) m), fun m => ?_⟩, ?_⟩
  · by_cases e : a = b <;> simp [h _ b y n, e, n]
  · simpa [← Lin.Map.sum_apply, s] using sum_mem (t := .univ) fun a i => Finset.le_sup (f := Z) i (m a)
  induction (Finset.univ : Finset α) using Finset.induction with
  | empty => simp
  | insert a t n i =>
    have k : t.sup Z ≤ (E a).ker := Finset.sup_le fun b m x z => by simp [h a b x z, (ne_of_mem_of_not_mem m n).symm]
    have : Z a ⊓ t.sup Z = ⊥ := bot_unique fun x m => by simpa [h a a x (inf_le_left (a := Z a) m)] using k (inf_le_right (a := Z a) m)
    simpa [n, ← i, this] using rk_sup_add_inf (Z a) (t.sup Z)

variable [SteinbergRankThree.Datum] {σ : Scale} {ι κ μ : σ → Type} [∀ i, Fintype (κ i)] {𝕜 : Coef} [ValuedField K] [AdicField σ K]

theorem Sections.exists_factor {a : ∀ i, Matrix (ι i) (μ i) Cl} {b : ∀ i, Matrix (ι i) (κ i) Cl} (h : ∀ᶠ i in σ.𝒰, 𝕜.columns (a i) ≤ 𝕜.columns (b i)) :
    ∃ v : ∀ i, Matrix (κ i) (μ i) Cl, IsInt v ∧ ∀ᶠ i in σ.𝒰, a i = b i * v i :=
  let ⟨v, e⟩ := skolem.1 (h.mono fun _ h => exists_sum_of_columns_le (β := Unit) (h.trans iSup_const.ge))
  ⟨(v · ()), ⟨𝕜, e.mono fun _ h => h.1 _⟩, e.mono fun _ h => by simpa using h.2⟩

namespace Fibre
variable {p : Fibre σ (Option α)} {c c' : Config K α}

omit [DecidableEq α] in
theorem Computes.equiv (h : p.Computes c) (e : c.Equiv c') : p.Computes c' := fun Y => by simpa only [e.rk_ker, show c.count Y = c'.count Y from e id Y] using h Y

def mask (s : ∀ i, p.Row i → α) (a : α) : p.End := fun i => diagonal fun j => if a = s i j then 1 else 0

omit [Fintype α] in
theorem isInt_mask (s a) : IsInt (p.mask s a) := ⟨⊥, .of_forall fun i u v => by simp only [mask, diagonal_apply]; split_ifs <;> simp⟩

theorem corank_square [IsEmpty p.Rel] {R : Chart p.Row} (f : Theta.Full K R) (s)
    (h : ∀ a, (ordMap K R (p.gen (some a))).range = (ordMap K R fun i => p.mask s a i * p.gen none i).range) {Y : α → K.Sub Unit}
    (o : ∀ a, On (↑R.sites)ᶜ (Y a)) : let c := Config.ofRows K R fun a i => p.mask s a i * p.gen none i
    (p.corank fun a => a.elim ⊥ Y) = p.size * (1 - ∑ a, (1 - rk (c.ker a)) * rk (Y a)) ∧
      (p.corank fun a => a.elim ⊥ Y) - (p.corank fun a => a.elim ⊤ Y) = p.size * (1 - c.count Y) := by
  intro c
  let E (a) := ordMap K R (p.mask s a)
  let T (a) := ordMap K R fun i => p.mask s a i * p.gen none i
  have mul (a) {b} (h : IsInt b) : (ordMap K R fun i => p.mask s a i * b i) = E a * ordMap K R b :=
    congr($(ordOp_mul (K := K) R (isInt_mask s a).ordinary h.ordinary).val)
  have k (a) : c.ker a = (T a).ker := f.rowKer_square ((isInt_mask s a).mul (p.int_gen none)).ordinary
  obtain ⟨m, r⟩ := Sections.sup_blocks (E := E) (Z := fun a => (T a).image (Y a)) (by
      have := congr($(ordOp_sum (K := K) R (s := .univ) fun a _ => (isInt_mask s a).ordinary).val)
      rw [map_sum] at this
      exact this.symm.trans (.trans (congrArg (ordMap K R) (by ext i u v; simp [mask, Matrix.sum_apply, diagonal_apply, one_apply])) f.one)) fun a b x m => by
    obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 m
    rw [← Lin.Map.mul_apply, ← mul a ((isInt_mask s b).mul (p.int_gen none))]
    split_ifs with e
    · exact congrArg (ordMap K R · y) (by ext; simp +contextual [mask, e])
    · exact (congrArg (ordMap K R · y) (by ext; simp [mask]; grind)).trans congr($(ordOp_zero (K := K) R).val y)
  have e (X) (x : On (↑R.sites)ᶜ X) : (p.corank fun a => a.elim X Y) =
      p.size * (1 - rk ((ordMap K R (p.gen none)).range ⊓ X ⊔ Finset.univ.sup fun a => (T a).image (Y a))) := by
    rw [p.corank_eq (ordOp_eq_one.2 f.one) (Option.rec x o), spanned]
    simp only [Finset.sup_univ_eq_iSup, iSup_of_empty, bot_sup_eq, iSup_option, h]
    congr 5; ext1 a; exact (image_eq_inf (on_ordOp R _) (o a)).symm
  have : c.sol Y = (ordMap K R (p.gen none)).preimage (Finset.univ.sup fun a => (T a).image (Y a)) := by
    ext x
    rw [Config.mem_sol, Lin.Map.mem_preimage, m]
    exact forall_congr' fun a => by rw [k, sup_comm, ← Lin.Map.preimage_image, Lin.Map.mem_preimage, ← Lin.Map.mul_apply, ← mul a (p.int_gen none)]
  rw [e ⊥ (Class.bot _), e ⊤ (Class.top _), Config.count_eq (c := c) o, this, Lin.Map.rk_preimage, inf_bot_eq, bot_sup_eq, inf_top_eq]
  refine ⟨?_, by rw [exc]; simp; ring⟩
  rw [r]; congr 3; ext a
  have := (Config.Off.indep (c := c) o a a).rk_inf
  rw [k, inf_comm] at this
  rw [k]; linarith [(T a).rk_exact (Y a)]

theorem computes_ofRows [IsEmpty p.Rel] [∀ i, DecidableEq (κ i)] {R : Chart κ} (f : Theta.Full K R) (s) {B : ∀ i, Matrix (p.Row i) (κ i) Cl}
    (h : ∀ᶠ i in σ.𝒰, 𝕜.columns (p.gen none i) = 𝕜.columns (B i) ∧ ∀ a, 𝕜.columns (p.gen (some a) i) = 𝕜.columns (p.mask s a i * B i))
    (size : Tendsto (fun i => (card (p.Row i) / card (κ i) : ℝ)) σ.𝒰 (𝓝 p.size)) {Q : α → ∀ i, Matrix (μ i) (κ i) Cl} (q : ∀ a, IsRows (Q a))
    (c : ∀ a, Controls (Q a) (fun i => p.mask s a i * B i) ∧ Controls (fun i => p.mask s a i * B i) (Q a)) : p.Computes (.ofRows K R Q) := fun Y => by
  obtain ⟨R', e, o⟩ := p.exists_chart Y
  have f' : Theta.Full K R' := ⟨p.poly, ordOp_eq_one.1 e⟩
  obtain ⟨U, ui, u⟩ := Sections.exists_factor (h.mono fun _ h => h.1.le)
  obtain ⟨V, vi, v⟩ := Sections.exists_factor (h.mono fun _ h => h.1.ge)
  have int (a) := (isInt_mask s a).mul (p.int_gen none)
  obtain ⟨x, y⟩ := corank_square f' s (fun a => by
    have k {a b v : p.End} (i : IsInt b) (j : IsInt v) (e : ∀ᶠ i in σ.𝒰, a i = b i * v i) : (ordMap K R' a).range ≤ (ordMap K R' b).range := by
      rw [← val_ordOp, ordOp_congr R' e, ordOp_mul R' i.ordinary j.ordinary, map_mul, Lin.Map.mul_eq_comp, Lin.Map.range, Lin.Map.image_comp]
      exact Lin.Map.image_mono _ le_top
    obtain ⟨X, xi, x⟩ := Sections.exists_factor (h.mono fun _ h => (h.2 a).le)
    obtain ⟨Z, zi, z⟩ := Sections.exists_factor (h.mono fun _ h => (h.2 a).ge)
    exact (k (int a) (vi.mul xi) (by filter_upwards [x, v] with i x v; simp only [x, v, Matrix.mul_assoc])).antisymm
      (k (p.int_gen _) (zi.mul ui) (by filter_upwards [z, u] with i z u; simp only [u, ← Matrix.mul_assoc, z]))) o
  have k {β : Type} [Finite β] (j : β → α) (Y) : p.size * (1 - ((Config.ofRows K R' fun a i => p.mask s a i * p.gen none i).comap j).count Y) =
      1 - ((Config.ofRows K R Q).comap j).count Y := by
    have r (b) := isRows_square (int (j b)).ordinary
    have a := f'.le_count f ui.ordinary size r (q <| j ·) (fun b => ((c (j b)).1.mul U).congr (.of_forall fun _ => rfl)
      (u.mono fun _ e => by rw [e, Matrix.mul_assoc])) Y
    have b := f.le_count f' vi.ordinary (by simpa only [inv_div] using size.inv₀ p.size_pos.ne') (q <| j ·) r (fun b => (c (j b)).2.congr
      (v.mono fun _ e => by rw [e, Matrix.mul_assoc]) (.of_forall fun _ => rfl)) Y
    replace b := mul_le_mul_of_nonneg_left b p.size_pos.le
    rw [mul_add, mul_sub, ← mul_assoc, mul_inv_cancel₀ p.size_pos.ne'] at b
    change p.size * (1 - (Config.ofRows K R' fun a i => p.mask s (j a) i * p.gen none i).count Y) = 1 - (Config.ofRows K R (Q <| j ·)).count Y
    linarith
  refine ⟨?_, by linarith [y.trans (c := 1 - (Config.ofRows K R Q).count Y) (k id Y)]⟩
  simp only [x, mul_one_sub p.size (Finset.sum ..), Finset.mul_sum, ← mul_assoc, Config.rk_ker, k]

end Fibre
end SteinbergForms.Deform
