import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.FrobeniusLimit
import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.NearlyExact
import Gln.GaussianModel.Ramanujan.Sheaf.Regular

noncomputable section

namespace RamanujanBound.Start

open CategoryTheory Variety GrMod LeafTransversalData Filter Topology Finset
open Module (finrank)

variable {k : Type} [Field k] (p : ℕ) {X : Variety k}

structure Rooted {C : Type} [SmallCategory C] [Abelian C] (M : X.Sheaf C) extends Parts k (Part p X) fun a => (FreydMitchellEmbedding C).obj (M.obj a) where
  of_part {a b x} (l : ∀ e, Part p X e a →ₗ[k] Part p X e b) (w) : x ∈ X.deg (b - a) → (∀ e m, (l e m).1 = x ^ p ^ e • m.1) →
    M.of _ b (part a b l w) = x • M.of _ a w
  small (Z : ℕ → Type) [∀ e, AddCommGroup (Z e)] [∀ e, Module k (Z e)] [∀ e, Module.Finite k (Z e)] :
    Tendsto (fun e => (finrank k (Z e) : ℝ) / (p ^ e : ℕ) ^ X.dim) atTop (𝓝 0) →
      ∀ a b (l : ∀ e, Part p X e a →ₗ[k] Z e) (m : ∀ e, Z e →ₗ[k] Part p X e b) w, part a b (fun e => m e ∘ₗ l e) w = 0

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {b : X.G} {d : ι → X.G} {q : κ → X.G} {r : μ → X.G}

omit [Fintype κ] in
theorem exists_matrix {f : ι → κ → X.A} (h : ∀ i j, f i j ∈ X.deg (q j - d i)) (e : ℕ) :
    ∃ l : (∀ i, Part p X e (d i)) →ₗ[k] ∀ j, Part p X e (q j), ∀ m j, (l m j).1 = ∑ i, f i j ^ p ^ e • (m i).1 :=
  ⟨.pi fun j => ∑ i, mulDeg (whole X) (x := f i j ^ p ^ e) (by simpa [smul_sub] using X.pow_mem (h i j) (p ^ e)) ∘ₗ
    .proj (φ := fun i => Part p X e (d i)) i, fun m j => by simp only [LinearMap.pi_apply, LinearMap.sum_apply, Submodule.coe_sum]; rfl⟩

variable {p}

namespace Rooted

variable {C : Type} [SmallCategory C] [Abelian C] {M : X.Sheaf C} (S : Rooted p M)

theorem of_maps (u : ∀ a b, (∀ e, Part p X e a →ₗ[k] Part p X e b) → (M.obj a ⟶ M.obj b)) (add : ∀ a b l m, u a b (l + m) = u a b l + u a b m)
    (id : ∀ a, u a a (fun _ => .id) = 𝟙 _) (comp : ∀ a b c l m, u a b l ≫ u b c m = u a c fun e => m e ∘ₗ l e)
    (act : ∀ a b l, ∀ x ∈ X.deg (b - a), (∀ e m, ((l e : Part p X e a →ₗ[k] Part p X e b) m).1 = x ^ p ^ e • m.1) → M.act a b x = u a b l)
    (small : ∀ (Z : ℕ → Type) [∀ e, AddCommGroup (Z e)] [∀ e, Module k (Z e)] [∀ e, Module.Finite k (Z e)],
      Tendsto (fun e => (finrank k (Z e) : ℝ) / (p ^ e : ℕ) ^ X.dim) atTop (𝓝 0) →
        ∀ a b (l : ∀ e, Part p X e a →ₗ[k] Z e) (m : ∀ e, Z e →ₗ[k] Part p X e b), u a b (fun e => m e ∘ₗ l e) = 0) : Nonempty (Rooted p M) := by
  obtain ⟨v, h⟩ : ∃ v : ∀ a b, (∀ e, Part p X e a →ₗ[k] Part p X e b) →+ (FreydMitchellEmbedding C).obj (M.obj a) →+ (FreydMitchellEmbedding C).obj (M.obj b),
      ∀ a b l w, v a b l w = (FreydMitchellEmbedding C).map (u a b l) w :=
    ⟨fun a b => .mk' (fun l => ((FreydMitchellEmbedding C).map (u a b l)).hom.toAddMonoidHom) fun l m => by rw [add a b l m, (FreydMitchellEmbedding C).map_add]; rfl, fun _ _ _ _ => rfl⟩
  refine ⟨⟨v, fun a w => ?_, fun {a b c} l m w => ?_⟩, fun {a b x} l w hx H => ?_, fun Z _ _ _ z a b l m w => (h ..).trans ?_⟩
  · rw [h, id a, (FreydMitchellEmbedding C).map_id]; rfl
  · rw [h, h, h, ← comp a b c l m, (FreydMitchellEmbedding C).map_comp]; rfl
  · rw [← M.of_act (FreydMitchellEmbedding C) hx, act a b l x hx H]; exact congrArg _ (h ..)
  · rw [small Z z a b l m, (FreydMitchellEmbedding C).map_zero]; rfl

theorem of_row {f : ι → X.A} (h : ∀ i, f i ∈ X.deg (b - d i)) (l : ∀ e, (∀ i, Part p X e (d i)) →ₗ[k] Part p X e b)
    (H : ∀ e m, (l e m).1 = ∑ i, f i ^ p ^ e • (m i).1) (w) : M.of _ b (S.row l w) = ∑ i, f i • M.of _ (d i) (w i) := by
  rw [Parts.row, map_sum]
  refine sum_congr rfl fun i _ => S.of_part _ _ (h i) fun e m => ?_
  rw [LinearMap.comp_apply, H, sum_eq_single i] <;> simp +contextual

include S in
theorem solves [X.Projective] {Z : ℕ → Type} [∀ e, AddCommGroup (Z e)] [∀ e, Module k (Z e)] [∀ e, Module.Finite k (Z e)]
    (small : Tendsto (fun e => (finrank k (Z e) : ℝ) / (p ^ e : ℕ) ^ X.dim) atTop (𝓝 0)) {f : ι → κ → X.A} {g : κ → μ → X.A}
    (hf : ∀ i j, f i j ∈ X.deg (q j - d i)) (hg : ∀ j l, g j l ∈ X.deg (r l - q j))
    (H : ∀ᶠ e in atTop, ∃ z : (κ → whole X) →ₗ[k] Z e, ∀ m : κ → whole X, (∀ j, m j ∈ (whole X).deg (p ^ e • q j + 0)) →
      (∀ l, ∑ j, g j l ^ p ^ e • m j = 0) → z m = 0 → ∃ n : ι → whole X, ∀ j, ∑ i, f i j ^ p ^ e • n i = m j) : M.el.Solves q f g := by
  choose F hF using exists_matrix p hf
  choose G hG using exists_matrix p hg
  intro m hm z
  choose w hw using fun j => (GrMod.mem_deg ..).1 (hm j)
  refine (S.exact F G (Z := Z) (fun Y _ _ _ few => S.small Y (squeeze_zero' (.of_forall fun _ => by positivity)
    (few.mono fun _ _ => by gcongr) small)) (H.mono fun e ⟨z, H⟩ => ⟨z ∘ₗ .piMap fun _ => Submodule.subtype _, fun m a b => ?_⟩) w fun l => ?_).elim
      fun v h => ⟨fun i => M.of _ (d i) (v i), fun j => ?_⟩
  · obtain ⟨n, a⟩ := H (m ·) (fun j => (m j).2) (fun l => (hG ..).symm.trans congr(($b l).1)) a
    refine ⟨fun i => ⟨_, (whole X).proj_mem _ (n i)⟩, funext fun j => Subtype.ext ?_⟩
    rw [hF, ← (whole X).proj_of_mem (m j).2, ← a, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Variety.Mod.proj_smul _ (X.pow_mem (hf i j) _), show p ^ e • q j + 0 - p ^ e • (q j - d i) = p ^ e • d i + 0 by module]
  · rw [← M.of_eq_zero, S.of_row (hg · l) _ (hG · · l)]; simpa only [hw] using z l
  · rw [← hw, ← h, S.of_row (hf · j) _ (hF · · j)]

end Rooted

variable [PerfectField k] [Fact p.Prime] [CharP k p] {U : Type} [AddCommGroup U] [Module k U] {δ : X.G} {D : ℕ → LenCat k} {R : ℕ → Type}
  [∀ e, Ring (R e)] [∀ e, Algebra k (R e)] [X.Projective] [X.Integral] (S : Seed p X U δ D R)

theorem Seed.rooted : Nonempty (Rooted p S.sheaf) := by
  refine Rooted.of_maps (fun _ _ l => S.map S l fun _ => 𝟙 _) (fun _ _ _ _ => add_map ..) (fun _ => map_id) (fun _ _ _ l m => ?_)
    (fun _ _ l _ => act_eq l) fun Z _ _ _ small a b l m => ?_
  · rw [map_comp]; simp only [Category.comp_id]
  refine rank_eq_zero_iff.1 (tendsto_nhds_unique (tendsto_rank ..) (squeeze_zero (fun _ => rank_nonneg _) (fun e => ?_)
    (zero_mul S.size ▸ (small.mono_left Nat.hyperfilter_le_atTop).mul_const S.size)))
  rw [← Category.comp_id (𝟙 (S.W e)), ← timesMap_comp]
  exact (rank_comp_le_right ..).trans ((rank_le_src _).trans_eq (by rw [len_times, S.len_W]; ring))

end RamanujanBound.Start
