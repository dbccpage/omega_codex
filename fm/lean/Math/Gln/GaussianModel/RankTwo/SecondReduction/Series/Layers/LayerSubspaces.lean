import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.Reading

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {ι κ α β μ ν : Type} [Finite ι] [Finite κ] [Finite α] [Finite β] [Finite μ] [Finite ν]

namespace Layer

section
variable {L : Lin} (N : L.Sub Unit) (Z : L.Sub α) (Z' : L.Sub β) (f : Mat α ι) (k : Mat α μ)

def expr : L.Sub ι := (Z ⊓ (N.pow μ).comap k).map f ⊔ N.pow ι

theorem mem_expr {y} : y ∈ expr N Z f k ↔ ∃ x ∈ Z, k.app x ∈ N.pow μ ∧ y - f.app x ∈ N.pow ι := by
  simp [expr, Lin.Sub.mem_sup, ← eq_sub_iff_add_eq', and_assoc, -mem_pow]

theorem expr_self : expr N Z 1 (0 : Mat α Unit) = Z ⊔ N.pow α := by
  rw [expr, Lin.Sub.map_one, inf_eq_left.2 fun x _ => by simp]

theorem map_sup_pow : (Z ⊔ N.pow α).map f ⊔ N.pow ι = Z.map f ⊔ N.pow ι := by
  have : (N.pow α).map f ≤ N.pow ι := map_le_iff.2 (pow_le_comap ..)
  rw [Lin.Sub.map_sup, sup_assoc, sup_eq_right.2 this]

theorem expr_map (g : Mat ι κ) : (expr N Z f k).map g ⊔ N.pow κ = expr N Z (g.comp f) k := by rw [expr, map_sup_pow, Lin.Sub.map_map, expr]

theorem expr_inf (f' : Mat β ι) (k' : Mat β ν) : expr N Z f k ⊓ expr N Z' f' k' =
    expr N (Z.prod Z') (f.comp .fst) (((k.comp .fst).pair (k'.comp .snd)).pair (f.comp .fst - f'.comp .snd)) := by
  ext y; simp only [Lin.Sub.mem_inf, mem_expr, pow_sum, Lin.Sub.mem_prod]
  refine ⟨fun ⟨⟨x, a, b, c⟩, x', a', b', c'⟩ => ⟨Sum.elim x x', ⟨a, a'⟩, ?_⟩, fun ⟨x, ⟨a, a'⟩, ⟨⟨b, b'⟩, d⟩, c⟩ => ⟨⟨_, a, ?_⟩, _, a', ?_⟩⟩
  · simpa [-mem_pow, -Pi.sub_apply, b, b', c] using sub_mem c' c
  · simpa [-mem_pow] using And.intro b c
  · simpa [-mem_pow, -Pi.sub_apply] using And.intro b' (add_mem c d)

theorem expr_comap (g : Mat κ ι) {T : L.Sub κ} (l : N.pow κ ≤ T) :
    (expr N Z f k).comap g ⊓ T = expr N (T.prod Z) .fst ((k.comp .snd).pair (g.comp .fst - f.comp .snd)) := by
  refine le_antisymm (fun y m => ?_) (sup_le (map_le_iff.2 fun x m => ?_) (le_inf ((pow_le_comap ..).trans (comap_mono _ le_sup_right)) l))
  · obtain ⟨x, a, b⟩ := (mem_expr N Z f k).1 m.1
    exact (mem_expr ..).2 ⟨Sum.elim y x, Lin.Sub.mem_prod.2 ⟨m.2, a⟩, by simpa [-mem_pow, -Pi.sub_apply, pow_sum] using b⟩
  · have ⟨a, b⟩ := Lin.Sub.mem_inf.1 m
    have a := Lin.Sub.mem_prod.1 a
    simp only [Lin.Sub.mem_comap, Lin.Sub.mem_inf, mem_expr, Mat.pull_app]
    exact ⟨⟨_, a.2, by simpa [-mem_pow, -Pi.sub_apply, pow_sum] using b⟩, a.1⟩

theorem excess_map_eq_excess_comap₆ [Ranked L] (Y : L.Sub ι) : exc (Z.map f) Y = exc Z (Y.comap f) := by
  have := rk_exact f (Z ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono f bot_le)] at this
  linarith [excess_eq_rank_sub_rank_inf₂ (Z.map f) Y, excess_eq_rank_sub_rank_inf₂ Z (Y.comap f), rk_exact f Z]

theorem rk_expr [Ranked L] : rk (expr N Z f k) - rk (N.pow ι) = exc (Z.map (k.pair f)) (N.pow _) - exc (Z.map k) (N.pow μ) := by
  have e : (N.pow (μ ⊕ ι)).comap (k.pair f) = (N.pow μ).comap k ⊓ (N.pow ι).comap f := by ext; simp
  change exc _ _ = _
  simp only [excess_map_eq_excess_comap₆, e]; simp [excess_eq_rank_sub_rank_inf₂, inf_assoc]

end

variable {L : Lin} [World L] (Λ : Layer L) (X : L.Sub ι) (Y : L.Sub κ)

theorem size_pos : 0 < Λ.size := sub_pos.2 (not_le.1 fun h => Λ.lt.ne (eq_of_le_of_rk_le Λ.lt.le h))

theorem pow_le : Λ.N.pow ι ≤ Λ.M.pow ι := pow_mono Λ.lt.le

theorem cut_le : Λ.cut X ≤ Λ.M.pow ι := sup_le inf_le_right Λ.pow_le

theorem le_cut : Λ.N.pow ι ≤ Λ.cut X := le_sup_right

variable {X} in
theorem cut_of_le (l : X ≤ Λ.M.pow ι) : Λ.cut X = X ⊔ Λ.N.pow ι := by rw [cut, inf_eq_left.2 l]

variable {X} in
theorem cut_of_ge (l : Λ.N.pow ι ≤ X) : Λ.cut X = X ⊓ Λ.M.pow ι := sup_eq_left.2 (le_inf l Λ.pow_le)

@[simp] theorem cut_cut : Λ.cut (Λ.cut X) = Λ.cut X := (Λ.cut_of_le (Λ.cut_le X)).trans (sup_eq_left.2 (Λ.le_cut X))

@[simp] theorem cut_top : Λ.cut (⊤ : L.Sub ι) = Λ.M.pow ι := by simp [cut, Λ.pow_le]

theorem cut_prod : Λ.cut (X.prod Y) = (Λ.cut X).prod (Λ.cut Y) := by simp only [cut, pow_sum, Lin.Sub.prod_inf, Lin.Sub.prod_sup]

theorem cut_perm {g} (m : perm g Λ.M = Λ.M) (n : perm g Λ.N = Λ.N) : Λ.cut (perm g X) = perm g (Λ.cut X) := by simp [cut, m, n]

theorem expr_le (f : Mat ι κ) (k : Mat ι μ) : expr Λ.N (Λ.cut X) f k ≤ Λ.M.pow κ :=
  sup_le (map_le_iff.2 (inf_le_left.trans ((Λ.cut_le X).trans (pow_le_comap ..)))) Λ.pow_le

theorem cut_expr (f : Mat ι κ) (k : Mat ι μ) : Λ.cut (expr Λ.N (Λ.cut X) f k) = expr Λ.N (Λ.cut X) f k :=
  (Λ.cut_of_le (Λ.expr_le ..)).trans (sup_eq_left.2 le_sup_right)

def image (f : Mat ι κ) : ℝ := exc ((X ⊓ Λ.M.pow ι).map f) (Λ.N.pow κ) / Λ.size

theorem image_eq (f : Mat ι κ) : Λ.image X f = exc ((Λ.cut X).map f) (Λ.N.pow κ) / Λ.size := by
  rw [exc, cut, map_sup_pow]; rfl

end Layer

open Layer
variable {L Ω Ω' : Lin} [World L] [Tensor Ω] [Tensor Ω']

structure Layers.Tests (Λ : Layers L) (Ω : Lin) [Tensor Ω] where
  Rel {ι : Type} [Finite ι] (Y : Ω.Sub ι) (Z : Λ.I → L.Sub ι) : Prop
  top {ι : Type} [Finite ι] : Rel (⊤ : Ω.Sub ι) fun _ => ⊤
  prod {ι κ : Type} [Finite ι] [Finite κ] {Y : Ω.Sub ι} {Y' : Ω.Sub κ} {Z Z'} : Rel Y Z → Rel Y' Z' → Rel (Y.prod Y') fun i => (Z i).prod (Z' i)
  perm {ι : Type} [Finite ι] {Y : Ω.Sub ι} {Z} {g : Equiv.Perm Site} : (∀ s ∈ Λ.sites, g s = s) → Rel Y Z → Rel (perm g Y) fun i => perm g (Z i)
  tendsto {ι κ : Type} [Finite ι] [Finite κ] {Y : Ω.Sub ι} {Z} (f : Mat ι κ) : Rel Y Z → Tendsto (fun i => (Λ.layer i).image (Z i) f) Λ.l (𝓝 (rk (Y.map f)))

namespace Layers.Tests
variable {Λ : Layers L} (T : Λ.Tests Ω)

def reading : LayerReading L Ω where
  toLayers := Λ
  Rel {ι} _ Y Z := ∃ (α μ : Type) (_ : Finite α) (_ : Finite μ) (A : Ω.Sub α) (B : _) (f : Mat α ι) (k : Mat α μ), T.Rel A B ∧ Y = expr ⊥ A f k ∧
    Z = fun i => expr (Λ.layer i).N ((Λ.layer i).cut (B i)) f k
  cut_eq := by rintro ι _ _ _ ⟨α, μ, _, _, A, B, f, k, h, rfl, rfl⟩ i; exact cut_expr ..
  tendsto_rank := by
    rintro ι _ _ _ ⟨α, μ, _, _, A, B, f, k, h, rfl, rfl⟩
    convert (T.tendsto (k.pair f) h).sub (T.tendsto k h) using 2
    · rw [Layer.rank, cut_expr, rk_expr, sub_div, image_eq, image_eq]
    · simpa using rk_expr ⊥ A f k
  top {ι} _ := ⟨ι, Unit, _, inferInstance, _, _, 1, 0, T.top, by simp [expr_self], funext fun i => by rw [expr_self, sup_eq_left.2 (le_cut ..)]⟩
  inf := by
    rintro ι _ _ _ _ _ ⟨α, μ, _, _, A, B, f, k, h, rfl, rfl⟩ ⟨β, ν, _, _, A', B', f', k', h', rfl, rfl⟩
    exact ⟨_, _, _, _, _, _, _, _, T.prod h h', expr_inf .., funext fun i => by rw [cut_prod, expr_inf]⟩
  map := by
    rintro ι κ _ _ _ _ g ⟨α, μ, _, _, A, B, f, k, h, rfl, rfl⟩
    refine ⟨_, _, _, inferInstance, _, _, g.comp f, k, h, by simp [← expr_map], funext fun i => ?_⟩
    rw [cut_of_le _ (map_le_iff.2 ((expr_le ..).trans (pow_le_comap ..))), expr_map]
  comap := by
    rintro ι κ _ _ _ _ g ⟨α, μ, _, _, A, B, f, k, h, rfl, rfl⟩
    refine ⟨_, _, _, _, _, _, _, _, T.prod T.top h, (inf_top_eq _).symm.trans (expr_comap _ _ _ _ g le_top), funext fun i => ?_⟩
    rw [cut_of_ge _ ((pow_le_comap ..).trans (comap_mono _ le_sup_right)), expr_comap _ _ _ _ _ (Layer.pow_le _), cut_prod, cut_top]
  perm := by
    rintro ι _ _ _ g e ⟨α, μ, _, _, A, B, f, k, h, rfl, rfl⟩
    refine ⟨_, _, _, inferInstance, _, _, f, k, T.perm e h, by simp [expr], funext fun i => ?_⟩
    simp [expr, cut, On.fixed (Λ.on_M i) e, On.fixed (Λ.on_N i) e]

theorem rel {Y : Ω.Sub ι} {Z} (h : T.Rel Y Z) : T.reading.Rel Y fun i => (Λ.layer i).cut (Z i) :=
  ⟨ι, Unit, _, inferInstance, _, _, 1, 0, h, by simp [expr_self], funext fun i => by rw [expr_self, sup_eq_left.2 (le_cut ..)]⟩

end Layers.Tests
end RankTwoForms.Integers
