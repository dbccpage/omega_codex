import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.PolynomialMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.LocalRing
import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.BoundedDepth

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Matrix FormsAsCovers.Tuples Filter Topology
open Fintype (card)

section
variable {K : Type} [OpField K] {R : Set K} {m n : ℕ} {p q : K → K → Prop} {a b : K}

def Defines (R : Set K) (n : ℕ) (p : K → K → Prop) : Prop := ∃ (α : Type) (_ : Fintype α) (A B : α → K) (Z : Matrix α α K), card α ≤ n ∧
  (∀ i, A i ∈ R ∧ B i ∈ R ∧ ∀ j, Z i j ∈ R) ∧ ∀ x y, p x y ↔ ∃ v : α → K, ∀ i, A i * x + B i * y + ∑ j, Z i j * v j = 0

namespace Defines

theorem mono (l : m ≤ n) : Defines R m p → Defines R n p | ⟨α, f, A, B, Z, k, h⟩ => ⟨α, f, A, B, Z, k.trans l, h⟩

theorem congr (h : Defines R n p) (e : ∀ x y, p x y ↔ q x y) : Defines R n q := funext₂ (propext <| e · ·) ▸ h

variable (sign : ∀ s : SignType, (s : K) ∈ R)
include sign

theorem of_mem (h : a ∈ R) : Defines R 1 (a * · = ·) :=
  ⟨Unit, inferInstance, fun _ => a, -1, 0, le_rfl, fun _ => ⟨h, by simpa using sign (-1), fun _ => sign 0⟩, by simp [add_neg_eq_zero]⟩

theorem join (A B : Fin 4 → SignType) (C : Fin 4 → Fin 4 → SignType) : Defines R n p → Defines R n q → Defines R (2 * n + 4) fun x y =>
    ∃ s t u v, p s t ∧ q u v ∧ ∀ i, A i * x + B i * y + (C i 0 * s + C i 1 * t + C i 2 * u + C i 3 * v) = 0 := by
  rintro ⟨α, _, A₁, B₁, Z₁, l, h, e⟩ ⟨β, _, A₂, B₂, Z₂, m, k, f⟩
  have z : (0 : K) ∈ R := sign 0
  refine ⟨α ⊕ β ⊕ Fin 4, inferInstance, Sum.elim 0 (Sum.elim 0 (A ·)), Sum.elim 0 (Sum.elim 0 (B ·)), .of <| Sum.elim (fun i => Sum.elim (Z₁ i) (Sum.elim 0 ![A₁ i, B₁ i, 0, 0])) <|
    Sum.elim (fun i => Sum.elim 0 (Sum.elim (Z₂ i) ![0, 0, A₂ i, B₂ i])) fun i => Sum.elim 0 (Sum.elim 0 (C i ·)), by simp; omega, by simp [Fin.forall_fin_succ, h, k, z, sign], fun x y => ?_⟩
  simp [e, f, Fin.sum_univ_four]
  constructor
  · rintro ⟨s, t, ⟨a, e⟩, u, v, ⟨b, f⟩, h⟩
    exact ⟨Sum.elim a (Sum.elim b ![s, t, u, v]), fun i => (add_comm ..).trans (e i), fun i => (add_comm ..).trans (f i), h⟩
  · exact fun ⟨v, e, f, h⟩ => ⟨_, _, ⟨_, fun i => (add_comm ..).trans (e i)⟩, _, _, ⟨_, fun i => (add_comm ..).trans (f i)⟩, h⟩

omit sign in
theorem flip : Defines R n p → Defines R n fun x y => p y x | ⟨α, f, A, B, Z, l, h, e⟩ => ⟨α, f, B, A, Z, l, (and_left_comm.1 <| h ·), fun x y => by simp only [e, add_comm (B _ * _)]⟩

theorem comp (h : Defines R n p) (k : Defines R n q) : Defines R (2 * n + 4) fun x y => ∃ t, p x t ∧ q t y :=
  (join sign ![1, 0, 0, 0] ![0, 1, 0, 0] ![![-1, 0, 0, 0], ![0, 0, 0, -1], ![0, 1, -1, 0], 0] h k).congr fun x y => by simp [Fin.forall_fin_succ, add_neg_eq_zero]

theorem and (h : Defines R n p) (k : Defines R n q) : Defines R (2 * n + 4) fun x y => p x y ∧ q x y :=
  (join sign ![1, 0, 1, 0] ![0, 1, 0, 1] ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]] h k).congr fun x y => by simp [Fin.forall_fin_succ, add_neg_eq_zero]

theorem diff (h : Defines R n p) (k : Defines R n q) : Defines R (2 * n + 4) fun x y => ∃ t v, p x t ∧ q x v ∧ t - v = y :=
  (join sign ![1, 1, 0, 0] ![0, 0, -1, 0] ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, -1], 0] h k).congr fun x y => by
    simp [Fin.forall_fin_succ, add_neg_eq_zero, neg_add_eq_zero, sub_eq_add_neg, @eq_comm _ y]

theorem mul (h : Defines R n (a * · = ·)) (k : Defines R n (b * · = ·)) : Defines R (2 * n + 4) (a * b * · = ·) := (k.comp sign h).congr (by simp [mul_assoc])

theorem sub (h : Defines R n (a * · = ·)) (k : Defines R n (b * · = ·)) : Defines R (2 * n + 4) ((a - b) * · = ·) := (h.diff sign k).congr (by simp [sub_mul])

end Defines

def words (G : Set K) : ℕ → Set K | 0 => G | m + 1 => words G m ∪ .image2 (· - ·) (words G m) (words G m) ∪ .image2 (· * ·) (words G m) (words G m)

theorem words_defines (sign : ∀ s : SignType, (s : K) ∈ R) {G} (h : G ⊆ closure {a | Defines R n (a * · = ·)}) (m) : words G m ⊆ closure {a | Defines R ((n + 4) * 2 ^ m - 4) (a * · = ·)} := by
  induction m with
  | zero => simpa [words]
  | succ m ih =>
  rw [show (n + 4) * 2 ^ (m + 1) - 4 = 2 * ((n + 4) * 2 ^ m - 4) + 4 by have := Nat.le_mul_of_pos_right (n + 4) m.two_pow_pos; rw [pow_succ, ← mul_assoc]; omega]
  rintro _ ((k | ⟨a, i, b, j, rfl⟩) | ⟨a, i, b, j, rfl⟩)
  exacts [closure_mono (fun _ => Defines.mono (by omega)) (ih k), map_mem_closure₂ continuous_sub (ih i) (ih j) fun _ h _ => Defines.sub sign h,
    map_mem_closure₂ continuous_mul (ih i) (ih j) fun _ h _ => Defines.mul sign h]

theorem rk_corner {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (M : Matrix α β K) (f : γ → α) (g : δ → β) (z : ∀ i j, M (f i) (g j) = 0) :
    Mx.rk (M.submatrix f id) + Mx.rk (M.submatrix id g) ≤ Mx.rk M := by
  classical
  have a : (1 : Matrix α α K).submatrix f id * M = M.submatrix f id := by ext; simp [Matrix.mul_apply, Matrix.one_apply]
  refine le_trans (add_le_add (congrArg Mx.rk a).ge (le_trans (le_of_eq (congrArg _ ?_)) (Mx.rk_submatrix_le _ id g))) (rk_add_rk_le (p := diagonal fun j => if j ∈ Set.range g then 1 else 0) ?_)
  · ext; simp
  · rw [← Matrix.mul_assoc, a]; ext i j; simpa using fun k (e : g k = j) => e ▸ z i k

theorem rk_triangular (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, j < i → M i j = 0) : ∑ i, ‖M i i‖ ≤ Mx.rk M := by
  induction n with
  | zero => exact Mx.rk_nonneg M
  | succ n ih =>
  rw [Fin.sum_univ_succ, add_comm]
  exact (add_le_add ((ih (M.submatrix .succ .succ) fun _ _ l => h _ _ (by simpa)).trans (Mx.rk_submatrix_le (M.submatrix .succ id) id .succ))
    (Mx.rkOf_le_rk (M.submatrix id fun _ : Unit => 0) 0 ())).trans (rk_corner M _ _ fun i _ => h _ _ i.succ_pos)

theorem dvd_of_rk (l : Mx.rk !![a, b; 0, a] ≤ 2 * ‖a‖) {x} (z : a * x = 0) : a ∣ b * x := by
  obtain ⟨w, h⟩ := exists_equation a
  have k := (rk_triangular (!![1, 0; w, 0; 0, 1] * !![a, b; 0, a] * !![1, 0, 0; 0, x, 1]) (by simp [Fin.forall_fin_succ, z, (h a).1])).trans ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..))
  simp [Fin.sum_univ_three, mul_assoc] at k
  exact (h _).2 (norm_le_zero_iff.1 (by linarith))

end

open Lin.Sub

variable {L : Lin} [Tensor L] [Complete L] [Products L] {X Y : L.Sub Unit} {a y : Op L} {R A : Set (Op L)} {c n : ℕ}

theorem range_le_iff : y.range ≤ a.range ↔ a ∣ y := by
  refine ⟨fun l => ?_, fun ⟨x, e⟩ => e ▸ img_range.ge.trans img_le_range⟩
  obtain ⟨b, e⟩ := OpField.regular a
  have k := img_mono (a := 1 - a * b) l
  rw [img_range, img_range, one_sub_mul _ a, e, sub_self] at k
  exact ⟨b * y, by simpa [sub_mul, sub_eq_zero, mul_assoc] using norm_le_zero_iff.1 (show ‖(1 - a * b) * y‖ ≤ 0 by simpa [Op.rk_range] using rk_mono k)⟩

theorem le_img : y.range ≤ img a X ↔ ∃ x : Op L, x.range ≤ X ∧ a * x = y := by
  obtain ⟨p, -, rfl⟩ := exists_idem X
  simp only [img_range, range_le_iff]
  exact ⟨fun ⟨t, e⟩ => ⟨p * t, ⟨t, rfl⟩, by rw [e, mul_assoc]⟩, fun ⟨_, d, e⟩ => e ▸ mul_dvd_mul_left a d⟩

theorem le_pre : y.range ≤ pre a X ↔ (a * y).range ≤ X := by rw [← img_le_iff, img_range]

def inside (X : L.Sub Unit) : Submodule (Op L)ᵐᵒᵖ (Op L) := ((Op L)ᵐᵒᵖ ∙ (exists_idem X).choose).copy {y | y.range ≤ X} <| Set.ext fun y => by
  nth_rw 1 [← (exists_idem X).choose_spec.2]; simp [range_le_iff, Submodule.mem_span_singleton, dvd_def, eq_comm]

theorem Rk_inside (X : L.Sub Unit) : Rk (inside X) ⊥ = .ofReal (rk X) := by
  obtain ⟨p, -, rfl⟩ := exists_idem X
  rw [Op.rk_range, ← show Mx.rk (.of fun _ _ : Unit => p) = ‖p‖ from Mx.rk_unit _, ← Mx.Rk_img,
    ← Rk.map_eq (f := (.proj () : (Unit → Op L) →ₗ[(Op L)ᵐᵒᵖ] Op L)) (fun _ _ e => funext fun _ => e) (Mx.img (.of fun _ _ : Unit => p)), Submodule.map_bot]
  exact congrArg (Rk · ⊥) (SetLike.ext fun y => range_le_iff.trans ⟨fun ⟨t, e⟩ => ⟨_, ⟨fun _ => t, rfl⟩, by simp [e, mulVec, dotProduct]⟩, by rintro ⟨_, ⟨t, rfl⟩, rfl⟩; simp [mulVec, dotProduct]⟩)

theorem inside_sup (X Y : L.Sub Unit) : inside (X ⊔ Y) = inside X ⊔ inside Y := by
  obtain ⟨⟨p, -, rfl⟩, q, -, rfl⟩ := And.intro (exists_idem X) (exists_idem Y)
  obtain ⟨w, e, -⟩ := Mx.regular !![p, q]
  have k (j) : p * w 0 0 + q * w 1 0 ∣ ![p, q] j := ⟨![p, q] j, by simpa [mul_apply, -cons_mul] using (congrFun₂ e 0 j).symm⟩
  refine le_antisymm (fun y m => ?_) (sup_le (fun y (m : y.range ≤ _) => m.trans le_sup_left) fun y (m : y.range ≤ _) => m.trans le_sup_right)
  obtain ⟨t, rfl⟩ := range_le_iff.1 (le_trans m (sup_le (range_le_iff.2 (k 0)) (range_le_iff.2 (k 1))))
  rw [add_mul, mul_assoc, mul_assoc]; exact Submodule.add_mem_sup (range_le_iff.2 ⟨_, rfl⟩) (range_le_iff.2 ⟨_, rfl⟩)

theorem inside_img (a : Op L) (X) : inside (img a X) = (inside X).map (DistribSMul.toLinearMap _ _ a) := SetLike.ext fun _ => le_img

theorem inside_le : inside X ≤ inside Y ↔ X ≤ Y := ⟨fun l => let ⟨_, _, e⟩ := exists_idem X; e.ge.trans (l e.le), fun l _ m => le_trans m l⟩

theorem saturated_inside (X : L.Sub Unit) : Saturated (inside X) := by
  obtain ⟨p, -, rfl⟩ := exists_idem X
  obtain ⟨w, h⟩ := exists_equation p
  convert saturated_bot_pi.comap (LinearMap.pi fun _ : Unit => DistribSMul.toLinearMap (Op L)ᵐᵒᵖ (Op L) w)
  exact SetLike.ext fun y => range_le_iff.trans ((h y).trans (by simp [funext_iff]))

theorem exists_hull {ι : Type} (X : ι → L.Sub Unit) : ∃ V : L.Sub Unit, (∀ N, V ≤ N ↔ ∀ i, X i ≤ N) ∧ ∀ a, (Rk (⨆ i, inside (img a (X i))) ⊥).toReal = rk (img a V) := by
  obtain ⟨P, -, e⟩ := Mx.saturated_iff_img.1 ((Rk.closed_closure (⨆ i, inside (X i))).comap (.proj () : (Unit → Op L) →ₗ[(Op L)ᵐᵒᵖ] Op L))
  replace e : inside (P () ()).range = Rk.closure (⨆ i, inside (X i)) := SetLike.ext fun y => range_le_iff.trans <| .trans
    ⟨fun ⟨t, e⟩ => ⟨fun _ => t, funext (by simp [e, mulVec, dotProduct])⟩, fun ⟨t, e⟩ => ⟨t (), by simpa [mulVec, dotProduct] using (congrFun e ()).symm⟩⟩ (SetLike.ext_iff.1 e fun _ => y).symm
  have least (N) : (P () ()).range ≤ N ↔ ∀ i, X i ≤ N := by
    simp only [← inside_le, e, ← iSup_le_iff]
    exact ⟨(Rk.le_closure _).trans, fun l => saturated_inside N (bot_unique ((Rk.anti_right l).trans (Rk.le_closure_iff.1 le_rfl).le))⟩
  refine ⟨_, least, fun a => ?_⟩
  rw [← ENNReal.toReal_ofReal (rk_nonneg (img a _)), ← Rk_inside, ← Rk.add_of_le (iSup_le fun i => inside_le.2 (img_mono ((least _).1 le_rfl i))) bot_le]
  simp only [inside_img, ← Submodule.map_iSup]; rw [bot_unique ((Rk.map_le ..).trans (Rk.le_closure_iff.1 e.le).le)]; simp

theorem dist_img (a b : Op L) (X Y) : dist (img a X) (img b Y) ≤ 2 * ‖a - b‖ + dist X Y := by unfold Tuples.img; grw [dist_map_le, dist_inf_inf, dist_comap_le, Op.dist_graph]

theorem dist_pre (a b : Op L) (X Y) : dist (pre a X) (pre b Y) ≤ 2 * ‖a - b‖ + dist X Y := by grw [pre, pre, dist_map_le, dist_inf_inf, dist_comap_le, Op.dist_graph]

theorem dist_between (V) {Z} (l : X ≤ Y) (k : Y ≤ Z) : dist V Y ≤ dist V X + dist V Z := by
  simp only [dist_eq_excess_add_excess]; linarith [excess_mono₃ (le_refl V) l, excess_mono₃ k (le_refl V), exc_nonneg X V, exc_nonneg V Z]

theorem built_closure (l : A ⊆ closure R) : FormsAsCovers.Labels.Built A c X → X ∈ closure {Y | FormsAsCovers.Labels.Built R c Y} := by
  rintro ⟨a, m, rfl⟩
  choose b mem t using fun w i => mem_closure_iff_seq_limit.1 (l (m w i))
  refine mem_closure_of_tendsto (b := atTop) (f := fun n => FormsAsCovers.Labels.formula c (b · · n)) ?_ (.of_forall fun _ => ⟨_, fun _ _ => mem .., rfl⟩)
  clear m mem
  have k {f : Op L → L.Sub Unit → L.Sub Unit} (h : ∀ a b X Y, dist (f a X) (f b Y) ≤ 2 * ‖a - b‖ + dist X Y) {a : ℕ → _} {X : ℕ → _} {b Y} (s : Tendsto a atTop (𝓝 b))
      (t : Tendsto X atTop (𝓝 Y)) : Tendsto (fun n => f (a n) (X n)) atTop (𝓝 (f b Y)) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun _ => h ..) <| by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 s).const_mul 2).add (tendsto_iff_dist_tendsto_zero.1 t)
  induction c generalizing a b with
  | zero => exact tendsto_const_nhds
  | succ c ih =>
  replace ih (i) := ih (fun w => a (i :: w)) _ fun _ => t _
  exact (k dist_img (t [] 0) (ih 0)).sup_nhds (k dist_img (t [] 1) ((ih 1).inf_nhds (k dist_pre (t [] 2) (ih 2))))

def size (n : ℕ) : ℕ → ℕ | 0 => n | c + 1 => 16 * size n c + 60

theorem le_size (n c) : n ≤ size n c := by induction c <;> simp [size]; omega

theorem defines_built (sign : ∀ s : SignType, (s : Op L) ∈ R) (h : ∀ a ∈ A, Defines R n (a * · = ·)) : FormsAsCovers.Labels.Built A c X → Defines R (size n c) fun _ y => y.range ≤ X := by
  rintro ⟨a, m, rfl⟩
  induction c generalizing a with
  | zero => exact ⟨Empty, inferInstance, 0, 0, 0, by simp [FormsAsCovers.Labels.formula]⟩
  | succ c ih =>
  replace ih (i) := ih (fun w => a (i :: w)) fun _ => m _
  replace h (i) := (h _ (m [] i)).mono (le_size n c)
  have k := (((ih 1).mono (by omega)).and sign ((ih 2).comp sign (h 2).flip)).comp sign ((h 1).mono (by omega))
  refine (((((ih 0).comp sign (h 0)).mono (by omega)).diff sign k).mono (by rw [size]; omega)).congr fun _ y => ?_
  simp only [exists_eq_right', ← le_pre, ← le_inf_iff, ← le_img]
  refine .trans ?_ (SetLike.ext_iff.1 (inside_sup ..) y).symm
  exact ⟨fun ⟨_, _, a, b, e⟩ => e ▸ Submodule.sub_mem_sup a b, fun m => let ⟨t, a, v, b, e⟩ := Submodule.mem_sup.1 m; ⟨t, -v, a, (inside _).neg_mem b, by rwa [sub_neg_eq_add]⟩⟩

end FormsAsCovers.Summit.Prime.Yoneda
