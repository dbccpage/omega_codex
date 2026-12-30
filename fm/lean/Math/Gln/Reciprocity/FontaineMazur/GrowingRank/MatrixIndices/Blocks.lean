import Gln.Reciprocity.FontaineMazur.GrowingRank.DirectSumsOfCopies
import Gln.Reciprocity.FontaineMazur.LinearSystem.Constants.System

noncomputable section

open Filter Topology ValuedModule RankModule MetricLattice NumberField Matrix FontaineMazurTheory.Model FontaineMazurTheory.System.Constants
open Fintype (card)
open scoped Kronecker

namespace FontaineMazurTheory.Format.Wide

variable {α β J ι κ : Type} [Fintype α] [Fintype β] [Fintype J] [Fintype ι] [Fintype κ]

section

variable {R : Type} [CommRing R] {M N : ValuedModule R}

theorem app_tile (φ : M.Hom N) (e : J × ι ≃ κ) (S : J → M.Sub ι) : φ.app (tile e S) = tile e fun j => φ.app (S j) :=
  φ.isLax.map_pi ..

def reindex (e : ι ≃ κ) (S : M.Sub ι) : M.Sub κ := tile ((Equiv.punitProd ι).trans e) fun _ : Unit => S

@[simp] theorem mem_reindex {e : ι ≃ κ} {S : M.Sub ι} {x} : x ∈ reindex e S ↔ (fun i => x (e i)) ∈ S := by
  simp [reindex]

theorem reindex_inf (e : ι ≃ κ) (S U : M.Sub ι) : reindex e S ⊓ reindex e U = reindex e (S ⊓ U) := tile_inf ..

theorem reindex_sup (e : ι ≃ κ) (S U : M.Sub ι) : reindex e S ⊔ reindex e U = reindex e (S ⊔ U) := tile_sup ..

theorem val_tile {M : RankModule R} (e : J × ι ≃ κ) (S : J → M.Sub ι) : val (tile e S) = ∑ j, val (S j) := dim_tile e S

@[simp] theorem val_reindex {M : RankModule R} (e : ι ≃ κ) (S : M.Sub ι) : val (reindex e S) = val S := by
  simp [reindex, val_tile]

variable [AddCommGroup α] [AddCommGroup β] (r : Summand α β)

def pad (S : M.Sub (α × ι)) : M.Sub (β × ι) := tile ((Equiv.sigmaEquivProd ..).symm.trans (r.tiling ι)) fun _ => S

theorem mem_pad {S : M.Sub (α × ι)} {x} : x ∈ pad r S ↔ ∀ c, r.get c = 0 → (fun p => x (c + r.put p.1, p.2)) ∈ S :=
  (mem_tile _).trans ⟨fun h c hc => h ⟨c, hc⟩, fun h c => h c.1 c.2⟩

theorem mem_pad_inl {S : M.Sub (α × ι)} {x} :
    x ∈ pad (Summand.inl (β := β)) S ↔ ∀ b, (fun p => x ((p.1, b), p.2)) ∈ S := by
  rw [mem_pad, Prod.forall, forall_comm]; simp

theorem mem_pad_inr {S : M.Sub (β × ι)} {x} :
    x ∈ pad (Summand.inr (α := α)) S ↔ ∀ a, (fun p => x ((a, p.1), p.2)) ∈ S := by
  simp [mem_pad]

end

section

variable {K : Type} [Field K] [CharZero K]

def block (K α : Type) [Field K] [CharZero K] (t : Matrix κ ι ℚ) : Matrix (α × κ) (α × ι) K :=
  (blocks α t).map (Rat.castHom K)

theorem block_one [DecidableEq α] [DecidableEq ι] : block K α (1 : Matrix ι ι ℚ) = 1 := by simp [block, blocks_one]

theorem onTuples_block {W : Type*} [AddCommGroup W] [Module K W] (t : Matrix κ ι ℚ) (x : α × ι → W) :
    (block K α t).onTuples W x = fun p => (t.map (Rat.castHom K)).onTuples W (fun i => x (p.1, i)) p.2 := by
  classical
  ext p
  simp [block, blocks_eq, onTuples_apply, Fintype.sum_prod_type, one_apply, apply_ite (Rat.cast : ℚ → K)]

variable (M : RankModule K)

def rationalValued : ValuedModule ℚ where
  Obj ι _ := M.Sub ι
  hom A B :=
    { carrier := {t | t.map (Rat.castHom K) ∈ A.hom B}
      zero_mem' := by simp
      add_mem' hs ht := by rw [Set.mem_setOf_eq, Matrix.map_add _ (map_add _)]; exact add_mem (s := A.hom B) hs ht
      smul_mem' c t ht := by
        rw [Set.mem_setOf_eq, show (c • t).map (Rat.castHom K) = (c : K) • t.map (Rat.castHom K) by ext; simp]
        exact Submodule.smul_mem _ _ ht }
  mapSup A t B := A.mapSup (t.map (Rat.castHom K)) B
  infComap A t B := A.infComap (t.map (Rat.castHom K)) B
  val A := val A
  nonempty _ _ := inferInstance
  one_mem A := by simp [Sub.one_mem_hom_iff_le]
  mul_mem {_ _ _ _ _ _ A _ C s t} hs ht := by
    change (s * t).map _ ∈ A.hom C
    rw [Matrix.map_mul]; exact Sub.mul_mem_hom hs ht
  mem_mapSup := Sub.mem_mapSup_hom.trans (by rw [← Matrix.map_mul]; rfl)
  mem_infComap := Sub.mem_hom_infComap_iff.trans (by rw [← Matrix.map_mul]; rfl)
  val_mono h := val_mono (by simpa [Sub.one_mem_hom_iff_le] using h)
  modular _ _ _ := val_mapSup_add_val_infComap ..
  eq_of_val_le h := eq_of_le_of_val_le (by simpa [Sub.one_mem_hom_iff_le] using h)

structure Rational (N : ValuedModule ℚ) where
  app : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι
  onto : ∀ {ι : Type} [Fintype ι], (app (ι := ι)).Surjective
  val_app : ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), val (app A) = val A
  app_mapSup : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι ℚ) (B),
    app (A.mapSup (t.map (Rat.castHom K)) B) = (app A).mapSup t (app B)
  app_infComap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι ℚ) (B),
    app (A.infComap (t.map (Rat.castHom K)) B) = (app A).infComap t (app B)
  hom : M.toValuedModule.Hom M.toValuedModule → N.Hom N
  hom_app : ∀ {ι : Type} [Fintype ι] (φ) (A : M.Sub ι), (hom φ).app (app A) = app (φ.app A)

variable {M} in
theorem Rational.isLax {N} (r : Rational M N) : IsLax (Rat.castHom K) (.id ℚ) r.app :=
  .of_le_infComap fun A t B => (r.app_infComap A t B).le

theorem exists_rationalModule : ∃ N : RankModule ℚ, Nonempty (Rational M N.toValuedModule) := by
  classical
  obtain ⟨N, ⟨r⟩⟩ : ∃ N, Nonempty (Rational M N) := ⟨rationalValued M, ⟨fun A => A, fun A => ⟨A, rfl⟩, fun _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun φ => { app := fun A => φ.app A, app_infComap := fun A _ B => φ.app_infComap A _ B, val_sub := fun A B => φ.val_sub A B },
    fun _ _ => rfl⟩⟩
  have isometry (ι : Type) [Fintype ι] : Isometry (r.app (ι := ι)) := .of_dist_eq fun A B => by
    have : r.app (A ⊓ B) = r.app A ⊓ r.app B := by simpa using r.app_infComap A 1 B
    simp only [dist_eq_val_add_sub, ← this, r.val_app]
  exact ⟨{
    toValuedModule := N
    boundedOrder := fun ι _ =>
      { bot := r.app ⊥
        top := r.app ⊤
        bot_le := r.onto.forall.2 fun _ => r.isLax.monotone bot_le
        le_top := r.onto.forall.2 fun _ => r.isLax.monotone le_top }
    completeSpace := fun ι _ => ((isometry ι).isUniformInducing.completeSpace_congr r.onto).1 inferInstance
    valuation_bot := fun ι _ => (r.val_app _).trans (M.valuation_bot ι)
    val_top := fun ι _ => (r.val_app _).trans (M.val_top ι) }, ⟨r⟩⟩

end

section

variable {O K R : Type} [CommRing O] [Field K] [Algebra O K] [CommRing R] [Algebra O R] {P : PlaceModule R}
  {M : RankModule K} (L : P.IntegralStructure O M)

theorem volume_tile (e : J × ι ≃ κ) (w : κ → ℝ) (S : J → M.Sub ι) :
    volume L w (tile e S) = ∑ j, volume L (fun i => w (e (j, i))) (S j) := volume_pi ..

theorem volume_reindex (e : ι ≃ κ) (w : κ → ℝ) (S : M.Sub ι) : volume L w (reindex e S) = volume L (fun i => w (e i)) S := by
  simp [reindex, volume_tile]

def meanVolume (w : ι → ℝ) (S : M.Sub (α × ι)) : ℝ := volume L (fun q => w q.2) S / card α

@[simp] theorem meanVolume_zero (S : M.Sub (α × ι)) : meanVolume L (fun _ => 0) S = 0 := by simp [meanVolume]

variable [AddCommGroup α] [AddCommGroup β]

theorem meanVolume_pad (r : Summand α β) (w : ι → ℝ) (S : M.Sub (α × ι)) : meanVolume L w (pad r S) = meanVolume L w S := by
  have : ∀ j i, (((Equiv.sigmaEquivProd r.Rest (α × ι)).symm.trans (r.tiling ι)) (j, i)).2 = i.2 := fun _ _ => rfl
  simp only [meanVolume, pad, volume_tile, this, r.sum_div]

theorem abs_meanVolume_sub_le (w w' : ι → ℝ) (S S' : M.Sub (α × ι)) :
    |meanVolume L w S - meanVolume L w' S'| ≤ ∑ i, |w i - w' i| + (∑ i, |w' i|) * (dist S S' / card α) := by
  have pos : (0 : ℝ) < card α := by positivity
  rw [meanVolume, meanVolume, ← sub_div, abs_div, abs_of_pos pos, div_le_iff₀ pos, add_mul, mul_assoc, div_mul_cancel₀ _ pos.ne']
  have h₁ := abs_volume_sub_le L (fun q : α × ι => w q.2) (fun q => w' q.2) S
  have h₂ := abs_volume_sub_le_dist L (k := fun q : α × ι => w' q.2)
    (fun q => Finset.single_le_sum (f := fun i => |w' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q.2)) S S'
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end

variable {K : Type} [Field K] [NumberField K] (X : AdelicModel K)

def move : Move → X.M.toValuedModule.Hom X.M.toValuedModule
  | .rename f => Model.rename X.toGaussianModel f
  | .perm g => X.action (.ofLocalPerm g)

theorem move_laws : Move.Laws fun m (S : X.M.Sub ι) => (move X m).app S where
  rename_refl S := by simp [move]
  rename_rename f g S := by simp [move, Model.rename_trans]
  perm_one S := by simp [move]
  perm_perm g k S := by simp [move]
  rename_perm f g S := rename_smul X.toGaussianModel f g S
  perm_odd g S := pushPerm_smul_rename X.toGaussianModel Move.even_ne_odd g S

theorem volume_move (𝔭 m) (w : ι → ℝ) (S : X.M.Sub ι) :
    volume (X.lattices 𝔭).toIntegralStructure w ((move X m).app S) = volume (X.lattices 𝔭).toIntegralStructure w S := by
  have perm := fun g => volume_app _ (X.lattices 𝔭).isEquivariant (.ofLocalPerm g) w S
  cases m with
  | perm g => exact perm g
  | rename f =>
    exact tendsto_nhds_unique ((((continuous_volume _ w).tendsto _).comp (tendsto_rename _ f S)).congr perm) tendsto_const_nhds

variable {X}

theorem degAtLeast_move (good : ProfileModel.IsGood X) {S : X.M.Sub ι} {a} (h : DegAtLeast X S a) (m) :
    DegAtLeast X ((move X m).app S) a := by
  obtain ⟨g, eq⟩ : ∃ g : Discrete.LocalPerm, g • S = (move X m).app S := by
    cases m with
    | perm g => exact ⟨g, rfl⟩
    | rename f => exact (eventually_rename_eq f h.mem).exists
  exact eq ▸ ⟨smul_mem h.mem g, h.le.trans (good.boxDeg_eq ..).ge⟩

theorem degAtLeast_pad [AddCommGroup α] [AddCommGroup β] (r : Summand α β) {S : X.M.Sub (α × ι)} {a : ℝ}
    (h : DegAtLeast X S (a * card α)) : DegAtLeast X (pad r S) (a * card β) := by
  refine (DegAtLeast.tile _ fun _ => h).mono ?_
  rw [← le_div_iff₀ (by positivity), r.sum_div, le_div_iff₀ (by positivity)]

theorem exists_slope_block (t : Matrix κ ι ℚ) : ∃ C : ℝ, ∀ {K α : Type} [Field K] [NumberField K] [Fintype α] [Nonempty α]
    (X : AdelicModel K) (s : Finset _) (a : _ → ι → ℝ) (b : _ → κ → ℝ), (∀ 𝔭 j i, t j i ≠ 0 → a 𝔭 i ≤ b 𝔭 j) →
    ∀ S ∈ X.definableSubspaces (α × ι), ∀ U ∈ X.definableSubspaces (α × κ),
    letI d {ι} [Fintype ι] (a : _ → ι → ℝ) (S : X.M.Sub (α × ι)) := X.degree.boxDeg 1 S / card α +
      ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * meanVolume (X.lattices 𝔭).toIntegralStructure (a 𝔭) S
    d a S + d b U ≤ d a (S.infComap (block K α t) U) + d b (S.mapSup (block K α t) U) + C := by
  classical
  set R : ℝ := ∑ j, ∑ i, |(t.num j i : ℝ)| + 1
  refine ⟨Real.log R * card κ, fun {K α} _ _ _ _ X s a b le S hS U hU => ?_⟩
  have unit : IsUnit (t.den : K) := .mk0 _ (mod_cast t.den_ne_zero)
  have eq : (((1 : Matrix α α ℤ) ⊗ₖ t.num).map (Int.cast : ℤ → 𝓞 K)).mapAlgebraMap K = (t.den : K) • block K α t := by
    ext j i
    by_cases h : j.1 = i.1 <;> simp [block, blocks_eq, one_apply, h, ← t.num_div_den j.2 i.2, mul_div_cancel₀ _ unit.ne_zero]
  have := slope_of_rowNorm (t := ((1 : Matrix α α ℤ) ⊗ₖ t.num).map (Int.cast : ℤ → 𝓞 K)) (R := R)
    (le_add_of_nonneg_left (by positivity)) (fun j => by
      have cast (n : ℤ) : house ((n : 𝓞 K) : K) = |(n : ℝ)| := by simp
      simp only [rowNorm, Matrix.map_apply, cast]
      simpa [R, Fintype.sum_prod_type, one_apply, apply_ite abs] using Finset.single_le_sum
        (f := fun j => ∑ i, |(t.num j i : ℝ)|) (fun _ _ => by positivity) (Finset.mem_univ j.2))
    s (fun 𝔭 q => a 𝔭 q.2) (fun 𝔭 q => b 𝔭 q.2) (fun 𝔭 j i ne => le 𝔭 _ _ fun zero => ne (by
      have : t.num j.2 i.2 = 0 := by simpa [← t.num_div_den j.2 i.2, t.den_ne_zero] using zero
      simp [this])) hS hU
  rw [eq, Sub.mapSup_smul_of_isUnit unit, Sub.infComap_smul_of_isUnit unit, Fintype.card_prod, Nat.cast_mul] at this
  have pos : (0 : ℝ) < card α := by positivity
  simp only [meanVolume, ← mul_div_assoc, ← Finset.sum_div, ← add_div]
  rw [div_add' _ _ _ pos.ne']
  exact div_le_div_of_nonneg_right (by linarith) pos.le

end FontaineMazurTheory.Format.Wide
