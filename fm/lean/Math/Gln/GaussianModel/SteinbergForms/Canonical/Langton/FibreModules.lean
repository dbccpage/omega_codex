import Gln.GaussianModel.SteinbergForms.Canonical.Langton.KoszulTower
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.FunctionalProperties

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Limits Round Finset RamanujanBound
open Cx hiding ker toMappingCone
open Lifting (Nets)
open Lifting.Degrees (Mod Block)
open SteinbergRankThree.Bundles.Curves (Rank HasSums IsSum)

section
variable {σ α β : Type} [Fintype α] [Fintype β] {𝔉 : Bundles σ} {F G : Cx 𝔉}

instance : EssentiallySmall.{0} (Cx 𝔉) := by
  let T := Σ k, {p : (Fin k → 𝔉.Line) × (Fin k → ℤ) × Matrix (Fin k) (Fin k) 𝔉.R //
    (∀ i, 1 ∈ 𝔉.Hom (p.1 i) (p.1 i)) ∧ (∀ i j, p.2.2 i j ∈ 𝔉.When (p.2.1 i = p.2.1 j + 1) (p.1 j) (p.1 i)) ∧ p.2.2 * p.2.2 = 0}
  let f (p : T) : Cx 𝔉 := ⟨_, _, _, _, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  have : (inducedFunctor f).IsEquivalence := { essSurj := ⟨fun F => let e := (Fintype.equivFin F.ι).symm
    ⟨⟨_, ⟨F.line ∘ e, F.deg ∘ e, F.d.submatrix e e⟩, fun _ => F.one_mem _, fun _ _ => F.d_mem _ _, by simp⟩,
      ⟨asIso (Like.map { e, line _ := rfl, deg _ := rfl, d _ _ := rfl })⟩⟩⟩ }
  exact .mk' (inducedFunctor f).asEquivalence.symm

theorem exists_functor [Algebra ℚ 𝔉.R] (h : ∀ {L L' x} (q : ℚ), x ∈ 𝔉.Hom L L' → q • x ∈ 𝔉.Hom L L') (L : Theory 𝔉) :
    ∃ (D : LenCat ℚ) (Φ : Cx 𝔉 ⥤ D), Φ.Additive ∧ ∀ {F G} (f : F ⟶ G), rank (Φ.map f) = L.ρ f := by
  let _ (F G : Cx 𝔉) : SMul ℚ (F ⟶ G) :=
    ⟨fun q f => hom (q • mat f) (fun i j => ⟨h q (mat_maps f i j).1, fun n => (mat_maps f i j).2 fun z => by simp [z] at n⟩) (by simp [d_mat])⟩
  have e {F G : Cx 𝔉} (q : ℚ) (f : F ⟶ G) : mat (q • f) = q • mat f := rfl
  let _ : CategoryTheory.Linear ℚ (Cx 𝔉) := ⟨fun _ _ => Function.Injective.module ℚ (.mk' mat mat_add) (fun _ _ => Cx.hom_ext) e,
    fun _ _ _ _ _ _ => Cx.hom_ext (Matrix.mul_smul ..), fun _ _ _ _ _ _ => Cx.hom_ext (Matrix.smul_mul ..)⟩
  have : HasSums fun _ : Cx 𝔉 => True := ⟨fun {F G} _ _ => by
    refine ⟨⟨F.sum G, Cx.desc (𝟙 _) 0, Cx.desc 0 (𝟙 _), Cx.lift (𝟙 _) 0, Cx.lift 0 (𝟙 _), by simp, by simp, by simp, by simp⟩, Cx.hom_ext ?_, trivial⟩
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]⟩
  let ρ : Rank fun _ : Cx 𝔉 => True := ⟨L.ρ, by simp, fun _ _ _ => L.le_left, fun _ _ _ => L.le_right, fun {_ _ _ _ b c} _ _ _ _ _ _ u z => by
    grw [L.le_right b.inr, ← Category.assoc, L.le_left _ c.fst, L.frobenius, z, L.zero, add_zero], fun _ _ => L.add_le⟩
  obtain ⟨R, Φ, h⟩ := ρ.model
  let P : Cx 𝔉 ⥤ Lifting.ShortMod R := (Lifting.isShort R).lift Φ fun X => ⟨by
    have := h trivial trivial (𝟙 X)
    rw [Φ.map_id, ModuleCat.hom_id, LinearMap.range_id] at this
    exact this.trans_ne ENNReal.ofReal_ne_top⟩
  have : P.Additive := ⟨ObjectProperty.hom_ext _ Φ.map_add⟩
  obtain ⟨D, G, a, e⟩ := Lifting.exists_copy P
  exact ⟨D, G, a, fun f => (e f).trans <| (Lifting.ShortMod.rank_eq _).trans <| (congrArg ENNReal.toReal (h trivial trivial f)).trans (ENNReal.toReal_ofReal (L.nonneg _))⟩

theorem exists_cells (v : α → σ → ℝ) : ∃ (p : ∀ i, cells 𝔉 (fun _ : Unit => v i) ⟶ cells 𝔉 v) (q : ∀ i, _ ⟶ _), ∑ i, q i ≫ p i = 𝟙 _ ∧
    (∀ i, p i ≫ q i = 𝟙 _) ∧ (∀ i j, i ≠ j → p i ≫ q j = 0) ∧ (∀ i {G} (f : _ ⟶ G) j k, mat (p i ≫ f) j k = mat f j i) ∧
      ∀ i {G} (f : G ⟶ _) j k, mat (f ≫ q i) k j = mat f i j := by
  classical
  obtain ⟨p, a⟩ : ∃ p : ∀ i, cells 𝔉 (fun _ : Unit => v i) ⟶ cells 𝔉 v, ∀ i j k, mat (p i) j k = if j = i then 1 else 0 :=
    ⟨fun i => hom (.of fun j _ => if j = i then 1 else 0) (fun j _ => ⟨by by_cases j = i <;> simp [*, (𝔉.O _).2], by simp⟩) (by simp), fun _ _ _ => rfl⟩
  obtain ⟨q, b⟩ : ∃ q : ∀ i, cells 𝔉 v ⟶ cells 𝔉 fun _ : Unit => v i, ∀ i j k, mat (q i) k j = if j = i then 1 else 0 :=
    ⟨fun i => hom (.of fun _ j => if j = i then 1 else 0) (fun _ j => ⟨by by_cases j = i <;> simp [*, (𝔉.O _).2], by simp⟩) (by simp), fun _ _ _ => rfl⟩
  refine ⟨p, q, ?_, ?_, ?_, by simp [Matrix.mul_apply, a, b]⟩ <;> intros <;> ext <;> simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.one_apply, *]

theorem rank_arrow {D : LenCat ℚ} {P Q : Cx 𝔉 ⥤ D} [P.Additive] [Q.Additive] (τ : P ⟶ Q) {v : α → σ → ℝ} {w : β → σ → ℝ} {x : α → β → 𝔉.R}
    (h : ∀ i j, x i j ∈ 𝔉.Hom (𝔉.O (v i)) (𝔉.O (w j))) :
    rank (biproduct.matrix fun i j => τ.app _ ≫ Q.map (arrow₁ (v i) (w j) (x i j))) = rank (τ.app _ ≫ Q.map (arrow v w x)) := by
  obtain ⟨p, q, a, -, -, b, -⟩ := exists_cells (𝔉 := 𝔉) v
  obtain ⟨p', q', c, -, -, -, d⟩ := exists_cells (𝔉 := 𝔉) w
  have e i j : arrow₁ (v i) (w j) (x i j) = p i ≫ arrow v w x ≫ q' j := by ext; rw [b, d, mat_arrow h, mat_arrow fun _ _ => h i j]
  have : Epi (biproduct.desc fun i => P.map (p i)) := epi_of_epi_fac (f := biproduct.lift fun i => P.map (q i)) (h := 𝟙 _)
    (by simp only [biproduct.lift_desc, ← P.map_comp, ← P.map_sum, a, P.map_id])
  have : Mono (biproduct.lift fun i => Q.map (q' i)) := mono_of_mono_fac (f := biproduct.desc fun i => Q.map (p' i)) (h := 𝟙 _)
    (by simp only [biproduct.lift_desc, ← Q.map_comp, ← Q.map_sum, c, Q.map_id])
  rw [← rank_comp_mono (τ.app _ ≫ _) (biproduct.lift fun i => Q.map (q' i)), ← rank_epi_comp (biproduct.desc fun i => P.map (p i))]
  congr 1; ext; simp [e]

@[reducible] def beside (F : Cx 𝔉) : Cx 𝔉 ⥤ Cx 𝔉 := { obj := (F ⊠ ·), map := (𝟙 F ⊡ ·) }
instance : (beside F).Additive := ⟨tensor_add ..⟩

end

namespace Fibre
variable {𝔅 : Bundles (Fin 2)} {K : Theory 𝔅} {r : ℝ} {S : Sides 𝔅 r} {n V : ℕ} {c : Scale} {ν : Nets.Sides Unit (Fin 2)} (Y : Fibre K S n V c ν)
  (L : Theory Y.𝔉) {F G : Cx Y.𝔉} {a b : Fin 2 → ℕ} {s : Y.A.B}

def cat : LenCat ℚ := (exists_functor Y.smul_mem L).choose
def Φ : Cx Y.𝔉 ⥤ Y.cat L := (exists_functor Y.smul_mem L).choose_spec.choose
instance : (Y.Φ L).Additive := (exists_functor Y.smul_mem L).choose_spec.choose_spec.1
@[simp] theorem rank_Φ (f : F ⟶ G) : rank ((Y.Φ L).map f) = L.ρ f := (exists_functor Y.smul_mem L).choose_spec.choose_spec.2 f
@[simp] theorem len_Φ : len ((Y.Φ L).obj F) = L.h F := by simpa [-rank_Φ] using Y.rank_Φ L (𝟙 F)

theorem mem' (h : s ∈ Y.A.hom a b) (u) : Y.ψ s ∈ Y.𝔉.Hom (Y.𝔉.O (c.d a + u)) (Y.𝔉.O (c.d b + u)) := by
  obtain rfl | ⟨_, rfl, k⟩ := Lifting.Forms.hom_cases h
  exacts [by simp, Y.form k _ _ (by rw [map_add, add_right_comm])]

theorem mem (h : s ∈ Y.A.hom a b) : Y.ψ s ∈ Y.𝔉.Hom (Y.𝔉.O (c.d a)) (Y.𝔉.O (c.d b)) := by simpa only [add_zero] using Y.mem' h 0
theorem mat_act (h : s ∈ Y.A.hom a b) (i j) : mat (arrow₁ (c.d a) (c.d b) (Y.ψ s)) j i = Y.ψ s := mat_arrow (fun _ _ => Y.mem h) i j

abbrev 𝒪 : Y.A.Mod (Cx Y.𝔉) := lines Y.ψ c.d Y.mem

@[reducible] def M : Cx Y.𝔉 ⥤ Y.A.Mod (Y.cat L) where
  obj F := Y.𝒪.map (beside F ⋙ Y.Φ L)
  map f := ⟨fun _ => (Y.Φ L).map (f ⊡ 𝟙 _), fun _ => by simp [← Functor.map_comp]⟩
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp [← Functor.map_comp]

@[simp] theorem ρ_cell (f : F ⟶ G) (w) : L.ρ (f ⊡ 𝟙 (cells Y.𝔉 fun _ : Unit => w)) = (L.twist 0 w).ρ f := by
  simp [← L.tensor_ρ, L.tensor_pure (pure_cells _)]

theorem rank_M (f : F ⟶ G) (a) : rank (((Y.M L).map f).app a) = (L.twist 0 (c.d a)).ρ f := by simp
theorem len_M (F a) : len (((Y.M L).obj F).obj a) = (L.twist 0 (c.d a)).h F := by simpa [-ρ_cell] using Y.rank_M L (𝟙 F) a

theorem ranks_image (f : F ⟶ G) {N} (p : _ ⟶ N) (q : N ⟶ _) [Epi p] [Mono q] (e : p ≫ q = (Y.M L).map f) : Mod.ranks N = Y.ranks L f := by
  ext m; let _ := m.left; let _ := m.right
  have := rank_arrow (P := beside F ⋙ Y.Φ L) (Q := beside G ⋙ Y.Φ L) ⟨fun _ => (Y.Φ L).map (f ⊡ 𝟙 _), by simp [← Functor.map_comp]⟩ fun i j => Y.mem (m.mem i j)
  refine .trans ?_ (this.trans (by simp [← Functor.map_comp]; rfl))
  rw [Mod.ranks, ← rank_comp_mono _ (biproduct.map fun _ => q.app _), ← rank_epi_comp (biproduct.map fun _ => p.app _)]
  congr 1; ext j i; simpa [q.comm (m.mem i j)] using congr(($e).app (m.src i) ≫ ((Y.M L).obj G).act _ (m.tgt j) (m.entry i j))

theorem ranks_M : ((Y.M L).obj F).ranks = Y.ranks L (𝟙 F) := Y.ranks_image L _ (𝟙 _) (𝟙 _) (by rw [(Y.M L).map_id, Category.id_comp])

theorem depth : ∃ k : ℕ, ∀ L F a, ((Y.M L).obj F).act a a (Y.parts.ϖ ^ k) = 0 := Y.nil.imp fun k e L F a => by
  rw [← Mod.act_zero]; dsimp only; rw [e]

theorem tors : Nets.Tors (fun _ : Unit => Y.parts) ((Y.M L).obj F) := fun _ => Y.depth.imp fun _ h => h L F

def number : Invariant Y.𝔉 where
  val F := Y.α (Y.ranks L (𝟙 F))
  iso e := congrArg _ (funext fun _ => (probe L _).iso e)
  move g F := congrArg _ (funext fun _ => (probe L _).move g F)
  copies F a _ _ := (congrArg _ (funext fun _ => (probe L _).copies F a)).trans (Y.α.smul ..)

theorem number_eq : Y.number L F = Y.α ((Y.M L).obj F).ranks := by rw [ranks_M]; rfl

theorem homology_M (a k) : ((Y.M L).obj F).homology (fun j => a + Pi.single k j) (Y.A.x k) =
    ∑ j ∈ range (n + 1), (L.tensor F).h (faces _ n (c.d a) (c.d (Pi.single k 1)) j) -
      2 * ∑ j ∈ range (n + 1), (L.tensor F).ρ (koszul (fun i => Y.ψ (Y.A.x k i)) (c.d a) (c.d (Pi.single k 1)) j) := by
  have e (j : ℕ) : c.d a + j • c.d (Pi.single k 1) = c.d (a + Pi.single k j) := by rw [← map_nsmul, ← map_add, ← Pi.single_smul]; simp
  rw [Mod.homology_eq, Lifting.sum_gap, Mod.rank_diff_top, add_zero]
  congr 2 <;> [ext j; congr! 1 with j]
  · rw [h_faces, e, ← len_M]; simp [-len_Φ]
  have m i : Y.A.x k i ∈ Y.A.hom (a + Pi.single k j) (a + Pi.single k (j + 1)) := Lifting.Forms.mem_hom (Y.A.x_mem k i) (by rw [Pi.single_add, add_assoc])
  have := congrFun (Y.ranks_M L (F := F)) ⟨_, _, fun I K => ∑ i, Lifting.Koszul.wedge i j I K • Y.A.x k i, fun _ _ => sum_mem fun i _ => zsmul_mem (m i) _⟩
  simp only [ranks, block, Y.ψ.sum m] at this
  rw [Theory.tensor_ρ, L.comm, koszul]; unfold faces; rw [e, e]; refine .trans ?_ this
  rw [Mod.diff, Lifting.Koszul.up_eq]
  exact congrArg (rank <| biproduct.matrix ·) (funext₂ fun _ _ =>
    ((((Y.M L).obj F).act_sum _ fun i => zsmul_mem (m i) _).trans (sum_congr rfl fun i _ => Mod.act_zsmul _ _ (m i))).symm)

end SteinbergForms.Canonical.Langton.Fibre
