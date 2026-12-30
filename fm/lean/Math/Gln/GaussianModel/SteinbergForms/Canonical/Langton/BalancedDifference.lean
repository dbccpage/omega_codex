import Gln.GaussianModel.SteinbergForms.Canonical.Langton.NullityGauge
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.TowersOnFactors

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Finset
open Theory hiding h_tensor rank
open Lifting (Nets)
open Lifting.Nets (window mem_window within)
open RamanujanBound (rank)
open scoped NNReal

variable {n N V : ℕ} {r : ℝ}

theorem exists_socle (n : ℕ) (f : Fin 2 → ℕ) : ∃ (ι : Type) (_ : Fintype ι) (C : ℕ), ∀ A : Nets (Fin 2) n, ∃ y : ι → A.B, (∀ i, y i ∈ A.sec f) ∧
    ∀ {D : RamanujanBound.LenCat ℚ} (M : A.Mod D) {a X m} (g : X ⟶ M.obj a), (∀ b ≤ a + f, ∀ k, M.homology (fun j => b + Pi.single k j) (A.x k) ≤ m) →
      rank g ≤ ∑ i, rank (g ≫ M.act a (a + f) (y i)) + C * m := by
  induction f using Lifting.degree_induction with
  | zero => exact ⟨Unit, inferInstance, 0, fun A => ⟨1, fun _ => A.one_mem, fun M a _ _ g _ => by rw [add_zero a]; simp⟩⟩
  | step f k h =>
    obtain ⟨ι, _, C, h⟩ := h
    refine ⟨ι × Fin n, inferInstance, Fintype.card ι + C, fun A => ?_⟩
    obtain ⟨y, p, h⟩ := h A
    have q i j : A.x k j * y i ∈ A.sec (f + Pi.single k 1) := add_comm f _ ▸ A.mul_mem (A.x_mem k j) (p i)
    refine ⟨_, fun i => q i.1 i.2, fun M a X m g l => ?_⟩
    have t (i : ι) : rank (g ≫ M.act a (a + f) (y i)) ≤ ∑ j, rank (g ≫ M.act a (a + (f + Pi.single k 1)) (A.x k j * y i)) + m := by
      have (g : X ⟶ _) := (M.rank_le_sum (A.isChain (a + f) k) g).trans (add_le_add le_rfl (l _ (by simp) k))
      rw [Pi.single_zero, add_zero, add_assoc] at this
      simpa only [Category.assoc, ← M.act_mul (Lifting.Forms.mem_hom (A.x_mem k _) (add_assoc a f _)) (Lifting.Forms.mem_hom (p i) rfl)] using this (g ≫ M.act a _ (y i))
    grw [h M g fun b u => l b (u.trans (by simp)), sum_le_sum fun i _ => t i]; simp [Fintype.sum_prod_type, sum_add_distrib, add_mul, add_assoc]

theorem exists_step (z : 0 < r) (k : ℕ) : ∃ (p : ℕ) (ρ : ℝ), p * ρ = 1 ∧ 0 < ρ ∧ k * ρ ≤ r :=
  have ⟨i, l⟩ := (tendsto_η.const_mul (k : ℝ) |>.eventually_le_const (u := r) (by simpa)).exists; ⟨_, _, mul_η i, η_pos i, l⟩

theorem Scale.d_mono (c : Scale) : Monotone c.d := fun _ _ l s => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l _)) (c.pos s).le
theorem Scale.d_nonneg (c : Scale) (a s) : 0 ≤ c.d a s := mul_nonneg (by simp) (c.pos s).le

namespace Fibre
variable {𝔅 : Bundles (Fin 2)} {K : Theory 𝔅} {S : Sides 𝔅 r} {c : Scale} {ν : Nets.Sides Unit (Fin 2)} (Y : Fibre K S n V c ν) {F G : Cx 𝔅} {W : Window (Fin 2)}

theorem twist_emb (j w) (f : F ⟶ G) : (Y.L.twist j w).ρ (Y.emb.map f) = (K.twist j w).ρ f := by
  rw [twist.eq_1 K, tensor_ρ, ← Y.ρ_eq, ← Y.emb.ρ_tensor, Y.emb.map_id, ← tensor_ρ, tensor_pure (w := w) (n := -j) _ ⟨by simp [Y.emb.width], by simp⟩]; simp

@[simp] theorem h_emb (j w) : (Y.L.twist j w).ρ (𝟙 (Y.emb.obj F)) = (K.twist j w).h F := by simpa using Y.twist_emb j w (𝟙 F)
@[simp] theorem size_emb : size Y.L W (𝟙 (Y.emb.obj F)) = size K W (𝟙 F) := by simp only [size, h_emb]
theorem defect_emb : defect Y.L W (Y.emb.obj F) = defect K W F := Y.size_emb

theorem rank_fill (L : Theory Y.𝔉) (F) {p d f y s} (m : y ∈ Y.A.sec f) (h : s ∈ Y.ideal p d) (a) :
    rank ((beside F ⋙ Y.Φ L).map (arrow₁ (c.d a) (c.d (a + d)) s) ≫ ((Y.M L).obj F).act (a + d) (a + d + f) y) =
      (L.twist 0 (c.d (a + d + f))).ρ (𝟙 F ⊡ arrow₁ (-c.d (f + d)) 0 (Y.ψ y * s)) := by
  have k v w (e : v + c.d d + c.d f = w) := Y.𝔉.comp_mem (Y.form m _ _ e) (Y.ideal_mem h v _ rfl)
  have u := k (c.d a) (c.d (a + d + f)) (by simp)
  rw [twist_arrow Y.scalar _ _ (v' := fun _ => c.d a) (fun _ => by simp only [map_add]; abel) (fun _ => zero_add _) (fun _ _ => k _ _ (by simp only [map_add]; abel)) fun _ _ => u,
    ← Y.rank_Φ]
  refine congrArg rank (((beside F ⋙ Y.Φ L).map_comp ..).symm.trans (congrArg (beside F ⋙ Y.Φ L).map ?_))
  ext; rw [mat_arrow fun _ _ => u, mat_comp, Matrix.mul_apply, Fintype.sum_unique, Y.mat_act (Lifting.Forms.mem_hom m rfl)]
  exact congrArg (_ * ·) (mat_arrow (fun _ _ => Y.ideal_mem h _ _ (map_add ..).symm) ..)

theorem _root_.SteinbergForms.Canonical.Langton.Gauge.exists_sup {ι : Type} [Nonempty ι] {U C θ} {ψ : ι → Invariant 𝔅} (h : ∀ i, Gauge K W U C θ (ψ i)) :
    ∃ φ, Gauge K W U C θ φ ∧ ∀ {F x}, φ F ≤ x ↔ ∀ i, ψ i F ≤ x := by
  have iff {F x} : ⨆ i, ψ i F ≤ x ↔ ∀ i, ψ i F ≤ x := ciSup_le_iff ⟨_, Set.forall_mem_range.2 fun i => le_of_abs_le ((h i).abs_le F)⟩
  have le F := (@iff F _).1 le_rfl
  obtain ⟨o⟩ := ‹Nonempty ι›
  exact ⟨⟨fun F => ⨆ i, ψ i F, fun e => iSup_congr (ψ · |>.iso e), fun g F => iSup_congr (ψ · |>.move g F), fun F a _ _ =>
    (iSup_congr (ψ · |>.copies F a)).trans (Real.mul_iSup_of_nonneg (by simp) _).symm⟩,
    ⟨fun F => _root_.abs_le.2 ⟨(_root_.abs_le.1 ((h o).abs_le F)).1.trans (le F o), iff.2 fun i => le_of_abs_le ((h i).abs_le F)⟩,
      fun f => iff.2 fun i => by grw [(h i).sub f, le _ i], fun f => iff.2 fun i => by grw [(h i).quot f, le _ i]⟩, iff⟩

theorem controls_fill (one : r < 1) {C : ℝ≥0} (lip : ∀ F {w : Fin 2 → ℝ} {δ i}, (∀ s, |w s| ≤ r) → |δ| ≤ η i →
      (Y.L.twist 0 w).h F ≤ ((Y.L.twist 0 w).tw 0 δ).h F + η i * C * size Y.L W (𝟙 F))
    (p d) {f y e q} (m : y ∈ Y.A.sec f) (o : c.d (f + d) = e) (thin : ∀ s, c.d d s < r / 2) (l : ∀ s, e s ∈ Set.Ioc (r / 2) r) (w : (0, q) ∈ W) (a : ∀ s, q s ∈ Set.Icc (r / 2) r) :
    S.Controls K W p fun F => ⨆ s : Y.ideal p d, (Y.L.twist 0 q).ρ (𝟙 (Y.emb.obj F) ⊡ arrow₁ (-e) 0 (Y.ψ y * s)) := fun R ε z => by
  have pos : 0 < r / 2 := by have := l 0; grind
  obtain ⟨k, small⟩ := (tendsto_η.mul_const (C : ℝ) |>.eventually_le_const (u := (ε : ℝ)) (by rwa [zero_mul])).exists
  have := Y.fill p d m; rw [o] at this
  obtain ⟨δ, d, b, h⟩ := this (fun s => ⟨thin s, l s⟩) (R + r) _ (lt_min (show (0 : ℝ) < ε from z) (lt_min (η_pos k) pos))
  choose z u v eq h using Subtype.forall'.1 h
  simp only [Set.mem_Icc, le_min_iff] at d
  let x := q + fun s => -e s - δ
  have x₁ s : |x s| ≤ r := by rw [abs_le]; dsimp [x]; constructor <;> linarith [(l s).1, (l s).2, (a s).1, (a s).2]
  have x₂ s : |(q + -e) s| ≤ r := by rw [abs_le]; dsimp; constructor <;> linarith [(l s).1, (l s).2, (a s).1, (a s).2]
  choose φ g s t using fun i => exists_gauge (K := Y.L) (W := W) (U := {(0, x), (0, q + -e)}) (q := q) (u := x) (v := q + -e) (θ := ε) (z i)
    (by simp [tensor_pure _ (pure_cells _), x]) (by simp [tensor_pure _ (pure_cells _)]) (by simp) (by simp) fun F => by
      have a := lip F (δ := δ) (i := k) x₁ (by simp [abs_of_nonneg, d])
      have b := lip F (δ := -δ) (i := k) x₂ (by simp [abs_of_nonneg, d])
      have := size_nonneg Y.L W (𝟙 F)
      grw [abs_sub_le_iff, ← small]; simpa [x, tw, Pi.add_def, sub_eq_add_neg, add_assoc, add_comm (η k * _ * _)] using And.intro a b
  obtain ⟨ψ, g, sup⟩ := Gauge.exists_sup g
  refine ⟨b, {(0, x), (0, q + -e)}, 1, Y.emb.pull ψ, by simpa [-Fin.forall_fin_two] using ⟨x₁, x₂⟩, ⟨fun F => ?_, fun f => ?_, fun f => ?_⟩,
    fun F w => sup.2 fun o => (s o _).trans (h_le_card fun i => ?_), fun F => ?_⟩
  · simpa only [level, h_emb, Embedding.pull_val] using g.abs_le (Y.emb.obj F)
  · simpa only [level, ← h_like _ (Y.emb.coneLike f), h_emb, Embedding.pull_val] using g.sub (Y.emb.map f)
  · simpa only [level, size, ← h_like _ (Y.emb.coneLike f), h_emb, Embedding.pull_val, ψ.like (Y.emb.coneLike f)] using g.quot (Y.emb.map f)
  · rw [← twist_tensor, Theory.h_tensor, tensor_unit, ← twist_eq, twist_twist, Y.emb.width]
    by_cases j : -1 + -F.deg i ∈ Icc (-1) 0
    · exact (h o _ j (q + 𝔅.width (F.line i)) fun s => by constructor <;> dsimp <;> linarith [(w i s).1, (w i s).2, (a s).1, (a s).2, (l s).2]).trans inf_le_left
    refine (h_le_cells _ fun t => ?_).trans ε.2
    rw [twist_twist]; rw [mem_Icc] at j
    cases t <;> exact Y.acyclic (by simp; omega) fun s => by simp; linarith [(w i s).1, (a s).1, (l s).2]
  · refine ciSup_le fun o => ?_
    grw [t o, sup.1 le_rfl o, eq, le_right₂, le_left₂, size_emb, ← Y.emb.map_id, Y.emb.ρ_tensor, twist_emb, ← le_level K w, ← defect_nonneg]; simp

end Fibre

variable (n N V) in
theorem exists_controls (z : r ∈ Set.Ioc 0 (1 / 2)) : ∃ U : ℕ, ∀ c : Scale, (∀ s, U * c.step s ≤ r / 2) → ∃ (W₀ : Window _) (C : ℝ≥0), W₀.Within r ∧ ∀ W ⊇ W₀,
    ∀ {𝔅 K S ν} (Y : @Fibre 𝔅 K r S n V c ν), Y.L.Dim N → Adds (C • K) W (Y.emb.pull (Y.number Y.L)) ∧
      ∀ p, S.Controls K W p fun F => |Y.number Y.L (Y.emb.obj F) - ν (fun _ => p) fun a => (K.twist 0 (c.d a)).h F| := by
  obtain ⟨U, -, C, -, adds⟩ := Fibre.exists_adds n V
  obtain ⟨_, ρ, o, pos, le⟩ := exists_step z.1 N
  obtain ⟨k, M, lip⟩ := exists_markov (Fin 2) N o
  refine ⟨U + V + n + 2, fun c small => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, ∀ s, c.d f s ∈ Set.Ioc (r / 2) (r / 2 + c.step s) := ⟨fun k => ⌊r / 2 / c.step (c.swap.symm k)⌋₊ + 1, fun s => by
    have p := c.pos s; have := z.1
    simpa [add_mul] using And.intro ((div_lt_iff₀ p).1 (Nat.lt_floor_add_one (r / 2 / _))) ((le_div_iff₀ p).1 (Nat.floor_le (a := r / 2 / _) (by positivity)))⟩
  have lt {a} (l : a ≤ (fun _ => U + V + n) + f) s : c.d a s ≤ r := by
    grw [c.d_mono l s, map_add, Pi.add_apply, (hf s).2]; have := small s; simp at this ⊢; linarith [c.pos s]
  refine ⟨Icc (-(k + n + 2) : ℤ) (k + n + 2) ×ˢ ((Iic ((fun _ => U + V + n) + f)).image c.d ∪ (Iic N).image fun (k : ℕ) _ => k * ρ), C, ?_, fun W sub 𝔅 K S ν Y d => ?_⟩
  · intro q m s
    obtain ⟨a, l, e⟩ | ⟨a, l, e⟩ := (mem_union.1 (mem_product.1 m).2).imp mem_image.1 mem_image.1 <;> rw [← e, abs_of_nonneg]
    exacts [lt (mem_Iic.1 l) s, c.d_nonneg .., by dsimp only; grw [mem_Iic.1 l, le], by positivity]
  have mem {j a} (x : Int.natAbs j ≤ n + 2) (l : ∀ s, a s ≤ U + V + n + f s) : (j, c.d a) ∈ W :=
    sub (mk_mem_product (by rw [mem_Icc]; omega) (mem_union_left _ (mem_image_of_mem _ (mem_Iic.2 l))))
  obtain ⟨reg, A⟩ := adds Y fun j x a m => mem x fun s => by have := mem_window.1 m s; omega
  refine ⟨⟨fun F => by simpa using A.abs_le (Y.emb.obj F), fun g => ?_⟩, fun p => ?_⟩
  · have := A.cone (Y.emb.map g)
    simp only [defect_smul] at this ⊢
    simpa only [defect, size, ← h_like _ (Y.emb.coneLike g), Y.h_emb, Embedding.pull_val, Invariant.like _ (Y.emb.coneLike g)] using this
  let g (F : Cx 𝔅) (a : _ × _) (s : Y.ideal p a.2) := rank ((beside (Y.emb.obj F) ⋙ Y.Φ Y.L).map (arrow₁ (c.d a.1) (c.d (a.1 + a.2)) s))
  refine (((Sides.Controls.of_le fun F => Y.defect_emb ▸ reg (Y.emb.obj F)).add (.sum (s := {a ∈ window _ V ×ˢ window _ V | a.1 + a.2 ∈ window _ V})
    (g := fun a F => ⨆ s, g F a s) ?_)).mul V).mono fun F => le_of_eq_of_le (by simp only [← Y.h_emb, ← Y.len_M, Y.number_eq]) <|
      Y.side p (beside (Y.emb.obj F) ⋙ Y.Φ Y.L) Y.mem (Y.tors Y.L ()) fun a b m s h =>
        (le_ciSup (f := g F (a, b)) ⟨_, Set.forall_mem_range.2 fun _ => RamanujanBound.rank_le_src _⟩ ⟨s, h⟩).trans <|
          single_le_sum (f := fun a => ⨆ s, g F a s) (fun _ _ => Real.iSup_nonneg fun _ => RamanujanBound.rank_nonneg _) <|
            mem_filter.2 ⟨mk_mem_product (mem_Iic.2 (le_self_add.trans (mem_Iic.1 m))) (mem_Iic.2 (le_add_self.trans (mem_Iic.1 m))), m⟩
  rintro ⟨a, b⟩ m
  obtain ⟨ι, _, E, h⟩ := exists_socle n f
  obtain ⟨y, x, h⟩ := h Y.A
  replace m s : a s + b s ≤ V := mem_window.1 (mem_filter.1 m).2 s
  have w s : (a + b + f) s ≤ U + V + n + f s := by have := m s; dsimp; omega
  refine ((Sides.Controls.sum (s := univ) fun j _ => Y.controls_fill (by linarith [z.2]) (fun F _ _ _ a => lip d (fun j _ k l => le_size Y.L (sub (mk_mem_product
    (by rw [mem_Icc]; omega) (mem_union_right _ (mem_image_of_mem _ (mem_Iic.2 l))))) F) fun s => by linarith [a s, z.2]) p b (x j) rfl (fun s => ?_)
    (fun s => ⟨(hf s).1.trans_le (c.d_mono le_self_add s), lt (fun s => by have := m s; dsimp; omega) s⟩) (mem (by simp) w)
    fun s => ⟨(hf s).1.le.trans (c.d_mono le_add_self s), lt w s⟩).add (.of_le (C := E * ((n + 1 : ℕ) * (2 * ((n + 1 : ℕ) * 2 ^ n)))) fun _ => le_rfl)).mono fun F =>
      ciSup_le fun s => (h ((Y.M Y.L).obj (Y.emb.obj F)) (a := a + b) _ fun b l k => Y.homology_le (tensor_unit _) (defect_nonneg Y.L W (Y.emb.obj F)) fun j _ i u v =>
        le_defect _ (mem v fun s => by have := m s; have := l s; simp [Pi.single_apply] at this ⊢; split <;> omega) u _).trans <|
          add_le_add (sum_le_sum fun j _ => (Y.rank_fill _ _ (x j) s.2 a).trans_le ?_) (by simp only [mul_assoc, Y.defect_emb, le_rfl])
  · exact (mul_lt_mul_of_pos_right (Nat.cast_lt.2 (by have := m (c.swap s); omega)) (c.pos s)).trans_le (small s)
  · exact le_ciSup_of_le ⟨_, Set.forall_mem_range.2 fun _ => le_source ..⟩ s le_rfl

def Agree (n : ℕ) (c₁ c₂ : Scale) (ν₁ ν₂ : Nets.Sides Unit (Fin 2)) : Prop :=
  ∀ p, ∀ i < n, ∀ j < n, (ν₁ p fun a => c₁.d a 0 ^ i * c₁.d a 1 ^ j) = ν₂ p fun a => c₂.d a 0 ^ i * c₂.d a 1 ^ j

theorem exists_norm {ν : Nets.Sides Unit (Fin 2)} (h : ∀ p, ν p ∈ within _ V) : ∃ C, ∀ p f m, (∀ a ∈ window _ V, |f a| ≤ m) → |ν p f| ≤ C * m := by
  obtain ⟨C, l⟩ := Finite.exists_le fun p => ∑ a ∈ window _ V, |ν p (Pi.single a 1)|
  refine ⟨C, fun p f m b => ?_⟩
  have e := h p (f - ∑ a ∈ window _ V, f a • Pi.single a 1) fun a m => by simp [Pi.single_apply, -mem_Iic, m]
  have := (abs_nonneg _).trans (b 0 (by simp))
  rw [map_sub, sub_eq_zero] at e
  grw [e, _root_.map_sum, abs_sum_le_sum_abs, ← l p, sum_mul]; gcongr with a x; grw [← b a x]; simp [mul_comm]

theorem Agree.exists_le {c₁ c₂ ν₁ ν₂} (h : Agree n c₁ c₂ ν₁ ν₂) (w₁ : ∀ p, ν₁ p ∈ within _ V) (w₂ : ∀ p, ν₂ p ∈ within _ V) : ∃ C, ∀ p (f : _ → ℝ) m, ∀ G ∈ polys n,
    (∀ a ∈ window _ V, |f (c₁.d a) - G (c₁.d a)| ≤ m) → (∀ a ∈ window _ V, |f (c₂.d a) - G (c₂.d a)| ≤ m) → |ν₁ p (f <| c₁.d ·) - ν₂ p (f <| c₂.d ·)| ≤ C * m := by
  obtain ⟨B₁, b₁⟩ := exists_norm w₁
  obtain ⟨B₂, b₂⟩ := exists_norm w₂
  refine ⟨B₁ + B₂, fun p f m G g x y => ?_⟩
  have e : ν₁ p (G <| c₁.d ·) = ν₂ p (G <| c₂.d ·) := LinearMap.eqOn_span' (f := ν₁ p ∘ₗ LinearMap.funLeft ℝ ℝ c₁.d)
    (g := ν₂ p ∘ₗ LinearMap.funLeft ℝ ℝ c₂.d) (by rintro _ ⟨i, a, j, b, rfl⟩; exact h _ i a j b) g
  grw [add_mul, ← b₁ p ((f <| c₁.d ·) - (G <| c₁.d ·)) m x, ← b₂ p ((f <| c₂.d ·) - (G <| c₂.d ·)) m y, map_sub, map_sub, e, abs_sub_comm (ν₂ p _), ← abs_sub_le]

theorem Adds.mix {𝔅 : Bundles (Fin 2)} {K : Theory 𝔅} {W δ ψ} {C₁ C₂ : ℝ≥0} (A₁ : Adds (C₁ • K) W δ) (A₂ : Adds (C₂ • K) W ψ) :
    Adds K W ((C₁ + C₂ + 1)⁻¹ • δ.mix ψ (-1)) := by
  have mix {a b m : ℝ} (x : |a| ≤ C₁ * m) (y : |b| ≤ C₂ * m) (p : 0 ≤ m) : |((C₁ + C₂ + 1)⁻¹ : ℝ≥0) * (a + -1 * b)| ≤ m := by
    grw [abs_mul, NNReal.abs_eq, NNReal.coe_inv, inv_mul_le_iff₀ (by positivity), abs_add_le]; simp; linarith
  refine ⟨fun F => mix ((A₁.1 F).trans_eq (size_smul ..)) ((A₂.1 F).trans_eq (size_smul ..)) (size_nonneg ..), fun f => ?_⟩
  have a := A₁.2 f; have b := A₂.2 f
  simp only [defect_smul, ← mul_add] at a b
  refine le_of_eq_of_le (congrArg abs ?_) (mix a b (add_nonneg (add_nonneg (defect_nonneg ..) (defect_nonneg ..)) (defect_nonneg ..)))
  simp only [Invariant.smul_val, Invariant.mix_val]; ring

variable (n N V) in
theorem exists_balanced [NeZero n] (z : r ∈ Set.Ioc 0 (1 / 2)) : ∃ r₀ > 0, ∀ {c₁ c₂ ν₁ ν₂}, Agree n c₁ c₂ ν₁ ν₂ → (∀ s, c₁.step s ≤ r₀) → (∀ s, c₂.step s ≤ r₀) →
    (∀ p, ν₁ p ∈ within _ V) → (∀ p, ν₂ p ∈ within _ V) → ∃ (W : Window _) (C : ℝ≥0), 0 < C ∧ W.Within r ∧
      ∀ {𝔅 K S} (Y₁ : @Fibre 𝔅 K r S n V c₁ ν₁) (Y₂ : Fibre K S n V c₂ ν₂), Y₁.L.Dim N → Y₂.L.Dim N →
        Balanced K W (C • (Y₁.emb.pull (Y₁.number Y₁.L)).mix (Y₂.emb.pull (Y₂.number Y₂.L)) (-1)) S := by
  obtain ⟨U, h⟩ := exists_controls n N V z
  obtain ⟨-, ρ, -, pos, le⟩ := exists_step z.1 (2 * (2 * N + 1))
  obtain ⟨-, r₀, -, p₀, l₀⟩ := exists_step (lt_min (half_pos z.1) pos) (U + V)
  obtain ⟨P, poly⟩ := Fibre.exists_poly n (W := Icc (-1 : ℤ) 1 ×ˢ ({0} : Finset (Fin 2 → ℝ))) (k := 1) pos
    (fun q m => by simp [mem_singleton.1 (mem_product.1 m).2, pos.le]) fun q m => by have := mem_Icc.1 (mem_product.1 m).1; omega
  refine ⟨r₀, p₀, fun {c₁ c₂ ν₁ ν₂} agree s₁ s₂ w₁ w₂ => ?_⟩
  have u {c : Scale} (h : ∀ s, c.step s ≤ r₀) {k} (l : k ≤ U + V) (s) : k * c.step s ≤ r / 2 ∧ k * c.step s ≤ ρ := by grw [← le_min_iff, h, l, l₀]
  obtain ⟨W₁, C₁, a₁, h₁⟩ := h c₁ fun s => (u s₁ (by simp) s).1
  obtain ⟨W₂, C₂, a₂, h₂⟩ := h c₂ fun s => (u s₂ (by simp) s).1
  obtain ⟨B, near⟩ := agree.exists_le w₁ w₂
  let W : Window (Fin 2) := W₁ ∪ W₂ ∪ Icc (-(n + N + 2) : ℤ) (n + N + 2) ×ˢ (Icc (-(2 * N + 1) : ℤ) (2 * N + 1)).image fun (k : ℤ) _ => k * (2 * ρ)
  refine ⟨W, (C₁ + C₂ + 1)⁻¹, by positivity, forall_mem_union.2 ⟨forall_mem_union.2 ⟨a₁, a₂⟩, fun q m s => ?_⟩, fun {𝔅 K S} Y₁ Y₂ d d₂ => ?_⟩
  · obtain ⟨k, l, e⟩ := mem_image.1 (mem_product.1 m).2
    grw [← e, abs_mul, abs_of_pos (mul_pos two_pos pos), ← Int.cast_abs, abs_le.2 (mem_Icc.1 l), ← le]; push_cast; linarith
  obtain ⟨A₁, x₁⟩ := h₁ W (subset_union_left.trans subset_union_left) Y₁ d
  obtain ⟨A₂, x₂⟩ := h₂ W (subset_union_right.trans subset_union_left) Y₂ d₂
  refine ⟨A₁.mix A₂, fun p => ?_⟩
  refine (((x₁ p).add (.of_le (C := B * (P * 3 ^ N)) (g := fun F => |(ν₁ (fun _ => p) fun a => (K.twist 0 (c₁.d a)).h F) -
    ν₂ (fun _ => p) fun a => (K.twist 0 (c₂.d a)).h F|) fun F => ?_)).add (x₂ p)).mono fun F => ?_
  · have o := defect_nonneg K W F
    have f : Flat Y₁.L (Y₁.emb.obj F) (1 + n + 1) (2 * ρ) (3 ^ N * defect K W F) := flat d o fun j a _ k _ => by
      have : (j, fun _ => k * (2 * ρ)) ∈ W := mem_union_right _ (mk_mem_product (by rw [mem_Icc]; omega) (mem_image.2 ⟨k, by rw [mem_Icc]; omega, rfl⟩))
      rw [tw, Theory.h, Y₁.h_emb]; exact le_defect K this a F
    obtain ⟨G, m, g⟩ := poly Y₁ (adds_length Y₁.L) (by positivity) f
    simp only [probe_val, Theory.unit, h_cell, Y₁.h_emb] at g
    have v {c : Scale} (h : ∀ s, c.step s ≤ r₀) (a) (m : a ∈ window _ V) := g (c.d a) fun s =>
      (abs_of_nonneg (c.d_nonneg ..)).trans_le (u h ((mem_window.1 m _).trans le_add_self) s).2
    exact (near _ (fun x => (K.twist 0 x).h F) _ G m (v s₁) (v s₂)).trans_eq (by ring)
  · have t (a b c d : ℝ) : |((C₁ + C₂ + 1)⁻¹ : ℝ≥0) * (a + -1 * d)| ≤ |a - b| + |b - c| + |d - c| := by
      grw [abs_mul, NNReal.abs_eq, inv_le_one_of_one_le₀ le_add_self, ← abs_sub_le, abs_sub_comm d, ← abs_sub_le]; simp [sub_eq_add_neg]
    exact t ..

end SteinbergForms.Canonical.Langton
