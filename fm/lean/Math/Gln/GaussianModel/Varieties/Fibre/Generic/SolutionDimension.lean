import Gln.GaussianModel.Varieties.Fibre.Generic.SubbundleSolutions
import Gln.GaussianModel.Varieties.CycleClasses.Countable

noncomputable section
namespace GaussianVarieties.Fibre.Generic
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety TensorProduct Finset GaussianVarieties.Class Jets
open Fintype (card)

variable {F R α β ι : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} {Y : Variety Qbar} [e : Embedded Y S] [Fintype α] [Fintype β]
  {s : S.ι → ℕ} {c : ℕ} (γ : Germs F R) {W : Problem S F α} {V : Problem S F β}

theorem Retract.additive [Fintype ι] [DecidableEq ι] {u v ρ g h} (r : Retract ι Y v c ρ) (pos : ∀ k, 0 < u k) (P : Problem S R α) (Q : Problem S R β) (G : Matrix α β R)
    (eq : g + c • intCastVector₂ v = h) : letI k := fun {α} [Fintype α] (P : Problem S R α) => dimIn v c ρ (P.sol u h)
    k (P ∪ Q.comap G) ≤ k (P ∪ .ker G) + k Q ∧ k (P ∪ .ker G) + rankOn ρ (Q.sol u g) ≤
      k P + (S.width + 1) * card ι * (rdim R (Q.sol u g) + rdim R ((P ∪ .ker G).sol u g) - rdim R ((P ∪ Q.comap G).sol u g)) := by
  let φ : Row R α S →ₗ[R] Row R β S := .pi fun b => ∑ p, LinearMap.mulRight R (G p b ⊗ₜ 1) ∘ₗ .proj p
  have comm {κ : Type} [Fintype κ] (f : Matrix κ ι Y.A) (x) : times f (φ.compLeft κ x) = φ.compLeft ι (times f x) := by
    ext; simpa [φ, times_apply, sum_mul, mul_assoc] using sum_comm
  have a (g) : (P ∪ Q.comap G).sol u g = P.sol u g ⊓ (Q.sol u g).comap φ := Submodule.ext fun x => by
    have k (y : β → R) : ∑ b, φ x b * y b ⊗ₜ 1 = ∑ a, x a * G.mulVec y a ⊗ₜ 1 := by simpa [φ, Matrix.mulVec, dotProduct, sum_mul, mul_sum, sum_tmul, mul_assoc] using sum_comm
    have (m : ∀ a, x a ∈ (S.sections g).baseChange R) (b) : φ x b ∈ (S.sections g).baseChange R := by
      simpa [φ] using sum_mem fun p (_ : p ∈ univ) => Blocks.mul_mem_baseChange _ (m p)
    simp only [Submodule.mem_inf, Submodule.mem_comap, Problem.mem_sol, Set.mem_union, or_imp, forall_and, Problem.comap, Set.forall_mem_image, k]; tauto
  have b (g) : (P ∪ .ker G).sol u g = (P ∪ Q.comap G).sol u g ⊓ φ.ker := by
    rw [a, inf_assoc, inf_eq_right.2 φ.ker_le_comap]; ext
    simp only [Submodule.mem_inf, Problem.mem_sol, Set.mem_union, or_imp, forall_and, Problem.ker, Set.forall_mem_range]
    simp [φ, Blocks.Mark.map_zero pos, funext_iff, and_assoc]
  have sum := realModuleDim_inf_ker_add_map (φ.compLeft ι) (all ι ((P ∪ Q.comap G).sol u h) ⊓ kept R α v c ρ)
  rw [inf_right_comm, show all ι _ ⊓ (φ.compLeft ι).ker = all ι ((P ∪ .ker G).sol u h) by rw [b]; ext; simp [funext_iff (g := (0 : ι → _)), forall_and]] at sum
  have le : (all ι ((P ∪ Q.comap G).sol u h) ⊓ kept R α v c ρ).map (φ.compLeft ι) ≤ all ι (Q.sol u h) ⊓ kept R β v c ρ := Submodule.map_le_iff_le_comap.2 fun x m =>
    ⟨fun p t => ((a h).le (m.1 p t)).2, (Submodule.mem_iInf _).2 fun j => (comm ..).trans ((congrArg _ ((Submodule.mem_iInf _).1 m.2 j)).trans (comm ..).symm)⟩
  refine ⟨sum.ge.trans (add_le_add_right (realModuleDim_mono le) _), ?_⟩
  have x := rankOn_sub (ρ := ρ) (Submodule.map_le_iff_le_comap.2 ((a g).trans_le inf_le_right))
  rw [eq_sub_of_add_eq' (realModuleDim_inf_ker_add_map φ _), ← b] at x
  have y := (dimIn_sub (v := v) (c := c) (ρ := ρ) ((a h).trans_le inf_le_left)).1
  suffices rankOn ρ (((P ∪ Q.comap G).sol u g).map φ) ≤ rdim R ((all ι ((P ∪ Q.comap G).sol u h) ⊓ kept R α v c ρ).map (φ.compLeft ι)) by linarith
  refine realModuleDim_mono (Submodule.map_le_iff_le_comap.2 fun x m => ?_)
  choose y m k using fun p => m p trivial
  exact ⟨_, ⟨times_mem (fun _ => r.mem' _ _) (fun p _ => m p) eq, r.mem_kept y⟩, (comm ..).symm.trans (congrArg _ (funext k))⟩

theorem tendsto_comap [Fintype ι] {μ} {a : ι → _} (t : Problem.Tame (S := S) μ a) (f : W.Finite) (f' : V.Finite) (G : Matrix α β F) :
    Tendsto (fun i => γ.scaled μ (W.map (γ.lift · i) ∪ (V.map (γ.lift · i)).comap (G.map (γ.lift · i))) i) γ.filter (𝓝 (γ.limit μ (W ∪ V.comap G))) := by
  have := f.to_subtype; have := f'.to_subtype
  convert γ.tendsto_limit t (κ := W ⊕ V) (Sum.elim (·.1.1) (·.1.1)) (Sum.elim (·.1.2) (G.mulVec ·.1.2)) (Sum.elim (fun c p => γ.lift (c.1.2 p))
    fun c p => ∑ b, γ.lift (G p b) * γ.lift (c.1.2 b)) (by simp [Matrix.mulVec, dotProduct]) using 3 <;>
    simp [Sum.range_eq, Problem.map, Problem.comap, Set.image_image, Set.image_eq_range _ W, Set.image_eq_range _ V, ← Set.range_comp, Function.comp_def] <;> rfl

theorem tendsto_ker [Fintype ι] {μ} {a : ι → _} (t : Problem.Tame (S := S) μ a) (f : W.Finite) (G : Matrix α β F) :
    Tendsto (fun i => γ.scaled μ (W.map (γ.lift · i) ∪ .ker (G.map (γ.lift · i))) i) γ.filter (𝓝 (γ.limit μ (W ∪ .ker G))) := by
  have := f.to_subtype
  convert γ.tendsto_limit t (κ := W ⊕ β) (Sum.elim (·.1.1) fun _ => .zero) (Sum.elim (·.1.2) fun b => (G · b))
    (Sum.elim (fun c p => γ.lift (c.1.2 p)) fun b p => γ.lift (G p b)) (by simp) using 3 <;>
    simp [Sum.range_eq, Problem.map, Problem.ker, Set.image_eq_range _ W, Function.comp_def]; rfl

theorem ceil_mul_eq_mul_ints (z : S.ι → ℤ) (u : S.ι → ℕ) : (fun k => ⌈(z k : ℝ) * u k⌉) = z * intCastVector₂ u := funext fun k => by rw [← Int.ceil_intCast (R := ℝ) ((z * intCastVector₂ u) k)]; simp
theorem nsmul_ints_mul_ints (b : ℕ) (u : S.ι → ℕ) : b • intCastVector₂ s * intCastVector₂ u = b • intCastVector₂ (s * u) := funext fun _ => by simp [mul_assoc, intCastVector₂]

abbrev ceil (a : S.ι → ℝ) (u : S.ι → ℕ) : S.ι → ℤ := fun k => ⌈a k * u k⌉

variable (s c) in
abbrev up (a : S.ι → ℝ) : S.ι → ℝ := fun k => a k + c * s k

theorem ceil_add (a : S.ι → ℝ) (z : S.ι → ℤ) (u) : ceil (fun k => a k + z k) u = ceil a u + z * intCastVector₂ u := funext fun _ => .trans (by simp [ceil, add_mul]) (Int.ceil_add_intCast ..)
theorem ceil_up (a : S.ι → ℝ) (u) : ceil a u + c • intCastVector₂ (s * u) = ceil (up s c a) u := by rw [← nsmul_ints_mul_ints, ← ceil_add]; simp

variable (Y s c) in
structure Subbundle where
  ι : (S.ι → ℕ) → Idx
  ρ (u) : Fin (S.width + 1) → Matrix (ι u) (ι u) Y.A
  w : (S.ι → ℕ) → ℝ
  nonneg (u) : 0 ≤ w u
  bound : ∃ C : ℕ, ∀ u, w u * card (ι u) ≤ C
  retract {n} : 0 < n → Retract _ Y (s * S.units n) c (ρ (S.units n))

namespace Subbundle
variable (B : Subbundle Y s c) (b : S.ι → ℝ)

def size (W : Problem S R α) (u : S.ι → ℕ) : ℝ := B.w u * dimIn (s * u) c (B.ρ u) (W.sol u (ceil b u))

theorem exists_tame : ∃ C, ∀ (α : Type) [Fintype α], Problem.Tame (B.size (R := R) (α := α) b) fun _ : Fin C => b := B.bound.imp fun C h α _ => by
  have k {u} {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (l : x ≤ card (B.ι u) * y) : |B.w u * x| ≤ ∑ _ : Fin C, y := by
    have := B.nonneg u; grw [abs_of_nonneg (by positivity), l, ← mul_assoc, h]; simp
  refine ⟨fun W u => ?_, fun {W W'} u l => ?_⟩ <;> unfold size Problem.size
  · exact k (realModuleDim_nonneg ..) (realModuleDim_nonneg ..) (dimIn_le_card _)
  have l := Problem.sol_anti (u := u) (g := ceil b u) l
  obtain ⟨p, q⟩ := dimIn_sub (v := s * u) (c := c) (ρ := B.ρ u) l
  rw [← mul_sub]; exact k (sub_nonneg.2 p) (sub_nonneg.2 (realModuleDim_mono l)) (sub_le_iff_le_add'.2 q)

def dim (W : Problem S F α) : ℝ := γ.limit (B.size b) W

theorem tendsto_part (W : Problem S F α) : Tendsto (fun t => B.dim γ b (W.part t)) atTop (𝓝 (B.dim γ b W)) := γ.tendsto_limit_part ((B.exists_tame b).choose_spec α) W

theorem tendsto_lift (f : W.Finite) : Tendsto (fun i => γ.scaled (B.size b) (W.map (γ.lift · i)) i) γ.filter (𝓝 (B.dim γ b W)) :=
  γ.tendsto_lift ((B.exists_tame b).choose_spec α) f

theorem exists_weight : ∃ C ≥ 0, Tendsto (fun i => B.w (S.units (γ.n i)) * card (B.ι (S.units (γ.n i)))) γ.filter (𝓝 C) :=
  have ⟨C, h⟩ := B.bound
  ((isCompact_Icc (a := (0 : ℝ)) (b := C)).ultrafilter_le_nhds' (γ.filter.map fun i => B.w (S.units (γ.n i)) * card (B.ι (S.units (γ.n i))))
    (Ultrafilter.mem_map.2 (univ_mem' fun _ => ⟨mul_nonneg (B.nonneg _) (Nat.cast_nonneg _), h _⟩))).imp fun _ h => ⟨h.1.1, h.2⟩

variable (s c) in
def grid : Finset (S.ι → ℝ) := letI r : ℤ := (S.width + 1) * (univ.sup s * c : ℕ); image₂ (fun b (q : ℤ) => (b · + q)) {b, up s c b} (Icc (-r) r)

theorem mem_grid : b ∈ grid s c b ∧ up s c b ∈ grid s c b := by
  constructor <;> exact mem_image₂.2 ⟨_, by simp, 0, by simp; positivity, funext fun _ => (congrArg _ Int.cast_zero).trans (add_zero _)⟩

theorem eventually_grid {P : (S.ι → ℝ) → Prop} (h : ∀ᶠ a in atTop, P a) : ∀ᶠ b in atTop, ∀ z ∈ grid s c b, P z := by
  obtain ⟨a, h⟩ := eventually_atTop.1 h
  refine (eventually_ge_atTop (a · + (S.width + 1) * (univ.sup s * c : ℕ))).mono fun b l => forall_mem_image₂.2 fun d m q o => h _ fun k => ?_
  have : b k ≤ d k := by obtain rfl | m := mem_insert.1 m; exacts [le_rfl, mem_singleton.1 m ▸ le_add_of_nonneg_right (by positivity)]
  have o := (mem_Icc.1 o).1; have l := l k
  rify at o l; linarith

theorem dimIn_le (P : Problem S R α) (i : ℕ) : letI u := S.units (γ.n i)
    dimIn (s * u) c (B.ρ u) (P.sol u (ceil (up s c b) u)) ≤ rankOn (B.ρ u) (P.sol u (ceil b u)) +
      (S.width + 1) * card (B.ι u) * (loss (Fin (S.width + 1)) (univ.sup s * c) * ∑ z ∈ grid s c b, P.homology u (ceil z u)) := by
  rw [mul_left_comm]
  refine (B.retract (γ.pos i)).dimIn_le (fun k => Nat.mul_le_mul_right _ (le_sup (mem_univ k))) (ceil_up ..) fun q l => ?_
  have (d) (m : d ∈ ({b, up s c b} : Finset _)) := single_le_sum (s := grid s c b) (f := fun z => P.homology (S.units (γ.n i)) (ceil z (S.units (γ.n i))))
    (fun _ _ => Problem.homology_nonneg) (mem_image₂_of_mem m (mem_Icc.2 (abs_le.1 l)))
  simp only [ceil_add _ fun _ => q] at this
  exact ⟨this _ (by simp), this _ (by simp)⟩

theorem scale (i : ℕ) {x y : ℝ} (l : x ≤ y) : B.w (S.units (γ.n i)) * x / S.vol (S.units (γ.n i)) ≤ B.w (S.units (γ.n i)) * y / S.vol (S.units (γ.n i)) :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l (B.nonneg _)) (γ.vol_pos S i).le

section
variable {γ B} {C : ℝ} (w : Tendsto (fun i => B.w (S.units (γ.n i)) * card (B.ι (S.units (γ.n i)))) γ.filter (𝓝 C)) (f : W.Finite)
include w f

theorem abs_dim_le : |B.dim γ b W| ≤ C * γ.dim W b := le_of_tendsto_of_tendsto' (B.tendsto_lift γ _ f).abs (w.mul (γ.tendsto_dim_lift f _)) fun i => by
  unfold Germs.scaled Problem.size size
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (B.nonneg _) (realModuleDim_nonneg ..)) (γ.vol_pos S i).le)]
  exact (B.scale γ i (dimIn_le_card _)).trans_eq (by ring)

variable (f' : V.Finite) (G : Matrix α β F)
include f'

theorem high : B.dim γ b W ≤ B.dim γ b (W ∪ .ker G) + B.dim γ b V + C * (γ.dim W b - γ.dim (W ∪ V.comap G) b) := by
  refine le_of_tendsto_of_tendsto' (B.tendsto_lift γ b f) (((tendsto_ker γ ((B.exists_tame b).choose_spec α) f G).add (B.tendsto_lift γ b f')).add
    (w.mul ((γ.tendsto_dim_lift f b).sub (tendsto_comap γ (Problem.tame_size b) f f' G)))) fun i => ?_
  unfold Germs.scaled Problem.size size
  generalize W.map _ = P, V.map _ = Q, G.map _ = G
  linear_combination B.scale γ i (add_le_add ((B.retract (γ.pos i)).additive (S.units_pos (γ.pos i)) P Q G (sub_add_cancel (ceil b (S.units (γ.n i))) _)).1
    (dimIn_sub (v := s * S.units (γ.n i)) (c := c) (ρ := B.ρ (S.units (γ.n i)))
      (Problem.sol_anti (u := S.units (γ.n i)) (g := ceil b (S.units (γ.n i))) (P.subset_union_left (t := Q.comap G)))).2)

theorem low : B.dim γ (up s c b) (W ∪ .ker G) + B.dim γ (up s c b) V ≤ B.dim γ (up s c b) W + C * ((S.width + 1) * (γ.dim V b + γ.dim (W ∪ .ker G) b -
    γ.dim (W ∪ V.comap G) b + loss (Fin (S.width + 1)) (univ.sup s * c) * ∑ z ∈ grid s c b, γ.defect V z)) := by
  have t := Problem.tame_size (R := R) (α := α) b
  refine le_of_tendsto_of_tendsto' ((tendsto_ker γ ((B.exists_tame (up s c b)).choose_spec α) f G).add (B.tendsto_lift γ (up s c b) f')) ((B.tendsto_lift γ (up s c b) f).add
    (w.mul (Tendsto.const_mul _ ((((γ.tendsto_dim_lift f' _).add (tendsto_ker γ t f G)).sub (tendsto_comap γ t f f' G)).add
      ((tendsto_finsetSum (grid s c b) fun z _ => γ.tendsto_lift (Problem.tame_homology z) f').const_mul _))))) fun i => ?_
  unfold Germs.scaled Problem.size size; rw [← sum_div]
  generalize W.map _ = P, V.map _ = Q, G.map _ = G
  linear_combination B.scale γ i (add_le_add ((B.retract (γ.pos i)).additive (g := ceil b (S.units (γ.n i))) (h := ceil (up s c b) (S.units (γ.n i)))
    (S.units_pos (γ.pos i)) P Q G (ceil_up ..)).2 (B.dimIn_le γ b Q i))

end

theorem exists_isTest : ∃ C, γ.IsTest (fun _ _ => B.dim γ (up s c b)) (grid s c b) C := by
  obtain ⟨C, p, w⟩ := B.exists_weight γ
  have L := (loss_pos (σ := Fin (S.width + 1)) (c := univ.sup s * c)).le
  have one : 1 ≤ (S.width + 1) * (loss (Fin (S.width + 1)) (univ.sup s * c) + 1) := one_le_mul_of_one_le_of_one_le (by simp) (by simpa)
  refine ⟨C * ((S.width + 1) * (loss (Fin (S.width + 1)) (univ.sup s * c) + 1)), fun {α} _ W f => ?_, fun {α β} _ _ W V G f f' => ?_⟩
  · have := sum_nonneg fun z (_ : z ∈ grid s c b) => γ.dim_nonneg (W := W) (a := z)
    grw [← one, mul_one, ← single_le_sum (fun _ _ => γ.dim_nonneg) (mem_grid b).2]
    exact abs_dim_le _ w f
  have high := high (up s c b) w f f' G; have low := low b w f f' G
  have a (a) := γ.dim_comap_le G f f' a; have a' (a) := γ.dim_anti (a := a) (W.subset_union_left (t := V.comap G))
  have gap (z : S.ι → ℝ) : 0 ≤ γ.gap W G V z := by rw [Germs.gap]; linarith [a z, a' z]
  have d {α} [Fintype α] (W : Problem S F α) (a) := γ.defect_nonneg (W := W) (a := a)
  generalize e : ∑ z ∈ grid s c b, (_ + γ.gap W G V _) = E
  have g {z : S.ι → ℝ} (m : z ∈ grid s c b) : γ.gap W G V z ≤ E := e ▸ (single_le_sum (f := fun z : S.ι → ℝ => γ.gap W G V z) (fun _ _ => gap _) m).trans
    (sum_le_sum fun _ _ => le_add_of_nonneg_left (add_nonneg (add_nonneg (d ..) (d ..)) (d ..)))
  have k : ∑ z ∈ grid s c b, γ.defect V z ≤ E := e ▸ sum_le_sum fun _ _ => le_add_of_le_of_nonneg (le_add_of_nonneg_left (add_nonneg (d ..) (d ..))) (gap _)
  have u := g (mem_grid b).1; have v := g (mem_grid b).2; have := (gap _).trans u
  rw [Germs.gap] at u v
  refine abs_le.2 ⟨?_, ?_⟩
  · linear_combination low + C * (S.width + 1) * (u + a' b + loss (Fin (S.width + 1)) (univ.sup s * c) * k)
  · linear_combination high + C * (v + a (up s c b) + E * one)

end Subbundle
end GaussianVarieties.Fibre.Generic
