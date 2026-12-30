import Gln.GaussianModel.Ramanujan.Module.Large.Defs
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

namespace FormsAsCovers.Shear.Segre
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes TensorProduct

variable {G A α : Type} [AddCommGroup G] [DecidableEq G] [Ring A] [SetLike α A] [AddSubgroupClass α A] (𝒜 : G → α) [GradedRing 𝒜]
  {H B β : Type} [AddCommGroup H] [DecidableEq H] [Ring B] [SetLike β B] [AddSubgroupClass β B] (ℬ : H → β) [GradedRing ℬ] {r s : ℕ}

def deg (g : G × H) : AddSubgroup (A ⊗[ℤ] B) := .closure (Set.image2 (· ⊗ₜ ·) (𝒜 g.1) (ℬ g.2))

theorem ext₂ {M : Type*} [AddCommGroup M] {f f' : A → B → M} (h : ∀ g h, ∀ x ∈ 𝒜 g, ∀ y ∈ ℬ h, f x y = f' x y) (x y)
    (l : ∀ x x' y, f (x + x') y = f x y + f x' y ∧ f' (x + x') y = f' x y + f' x' y := by simp [add_tmul])
    (r : ∀ x y y', f x (y + y') = f x y + f x y' ∧ f' x (y + y') = f' x y + f' x y' := by simp [tmul_add]) : f x y = f' x y := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => have := l 0 0 y; simp only [add_zero, left_eq_add] at this; rw [this.1, this.2]
  | add _ _ a b => rw [(l ..).1, (l ..).2, a, b]
  | homogeneous x =>
    induction y using DirectSum.Decomposition.inductionOn ℬ with
    | zero => have := r x 0 0; simp only [add_zero, left_eq_add] at this; rw [this.1, this.2]
    | add _ _ a b => rw [(r ..).1, (r ..).2, a, b]
    | homogeneous y => exact h _ _ _ x.2 _ y.2

variable {𝒜 ℬ}

omit [AddCommGroup G] [DecidableEq G] [AddSubgroupClass α A] [GradedRing 𝒜] [AddCommGroup H] [DecidableEq H] [AddSubgroupClass β B] [GradedRing ℬ] in
theorem tmul_mem {g : G × H} {x y} (a : x ∈ 𝒜 g.1) (b : y ∈ ℬ g.2) : x ⊗ₜ y ∈ deg 𝒜 ℬ g := AddSubgroup.subset_closure ⟨x, a, y, b, rfl⟩

instance : SetLike.GradedMonoid (deg 𝒜 ℬ) where
  one_mem := tmul_mem (SetLike.one_mem_graded 𝒜) (SetLike.one_mem_graded ℬ)
  mul_mem g h z w a b := by
    refine (AddSubgroup.closure_le ((deg 𝒜 ℬ (g + h)).comap (.mulRight w))).2 (Set.forall_mem_image2.2 fun x p y q => ?_) a
    exact (AddSubgroup.closure_le ((deg 𝒜 ℬ (g + h)).comap (.mulLeft (x ⊗ₜ y)))).2
      (Set.forall_mem_image2.2 fun _ p' _ q' => by simpa using tmul_mem (g := g + h) (SetLike.mul_mem_graded p p') (SetLike.mul_mem_graded q q')) b

theorem isInternal : DirectSum.IsInternal (deg 𝒜 ℬ) := by
  let p (g : G × H) := (map (GradedRing.proj 𝒜 g.1).toIntLinearMap (GradedRing.proj ℬ g.2).toIntLinearMap).toAddMonoidHom
  have e g t : p g (DirectSum.coeAddMonoidHom (deg 𝒜 ℬ) t) = t g := by
    induction t using DirectSum.induction_on with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | of h z =>
      rw [DirectSum.coeAddMonoidHom_of]
      obtain rfl | n := eq_or_ne g h
      · rw [DirectSum.of_eq_same]
        exact AddMonoidHom.eqOn_closure (g := .id _) (Set.forall_mem_image2.2 fun x a y b => by
          simp [p, DirectSum.decompose_of_mem_same 𝒜 a, DirectSum.decompose_of_mem_same ℬ b]) z.2
      rw [DirectSum.of_eq_of_ne _ _ _ n]
      refine AddMonoidHom.eqOn_closure (g := 0) (Set.forall_mem_image2.2 fun x a y b => ?_) z.2
      obtain n | n := not_and_or.1 (mt Prod.ext_iff.2 n.symm)
      · simp [p, DirectSum.decompose_of_mem_ne 𝒜 a n]
      · simp [p, DirectSum.decompose_of_mem_ne ℬ b n]
  refine ⟨fun t u h => DFinsupp.ext fun g => Subtype.ext ((e g t).symm.trans (h ▸ e g u)), fun z => ?_⟩
  change z ∈ (DirectSum.coeAddMonoidHom (deg 𝒜 ℬ)).range
  induction z using TensorProduct.inductionOn with
  | add _ _ a b => exact add_mem a b
  | tmul x y =>
    exact (QuotientAddGroup.eq_zero_iff _).1 <| ext₂ 𝒜 ℬ (f := fun x y => QuotientAddGroup.mk (s := (DirectSum.coeAddMonoidHom (deg 𝒜 ℬ)).range) (x ⊗ₜ y))
      (f' := fun _ _ => 0) (fun g h x a y b => (QuotientAddGroup.eq_zero_iff _).2 ⟨.of _ (g, h) ⟨_, tmul_mem a b⟩, by simp⟩) x y

instance : GradedRing (deg 𝒜 ℬ) := { isInternal.chooseDecomposition with }

abbrev form (x : Form 𝒜) (y : Form ℬ) : Form (deg 𝒜 ℬ) := ⟨(x.g, y.g), x.x ⊗ₜ y.x, tmul_mem x.mem y.mem,
  fun z => z.inductionOn (fun _ _ => (x.central _).tmul (y.central _)) fun _ _ => .add_right⟩

abbrev one : Form 𝒜 := ⟨0, 1, SetLike.one_mem_graded 𝒜, .one_left⟩

@[irreducible] def index : Fin ((r + 1) * s + r + 1) ≃ Fin (r + 1) × Fin (s + 1) := (finProdFinEquiv (m := r + 1) (n := s + 1)).symm

variable (𝔸 : Axes 𝒜 r) (𝔹 : Axes ℬ s)

theorem strong (g i j) : ∃ n : ℕ, (𝔸.x i ⊗ₜ[ℤ] 𝔹.x j) ^ n ∈ Ideal.span (⋃ m : ℤ, (deg 𝒜 ℬ (g + m • (𝔸.h, 𝔹.h)) : Set (A ⊗[ℤ] B))) := by
  set I := Ideal.span (⋃ m : ℤ, (deg 𝒜 ℬ (g + m • (𝔸.h, 𝔹.h)) : Set (A ⊗[ℤ] B)))
  let J : Ideal (A ⊗[ℤ] B) :=
    { carrier := {w | ∀ᶠ k : ℕ in .atTop, w * (𝔸.x i ⊗ₜ[ℤ] 𝔹.x j) ^ k ∈ I}
      zero_mem' := .of_forall (by simp)
      add_mem' a b := (a.and b).mono fun _ h => by rw [add_mul]; exact add_mem h.1 h.2
      smul_mem' c _ a := a.mono fun _ h => by rw [smul_eq_mul, mul_assoc]; exact I.mul_mem_left c h }
  have key {u v} (a : u ∈ Ideal.span (⋃ m : ℤ, (𝒜 (g.1 + m • 𝔸.h) : Set A))) (b : v ∈ Ideal.span (⋃ m : ℤ, (ℬ (g.2 + m • 𝔹.h) : Set B))) :
      u ⊗ₜ v ∈ J := by
    refine Submodule.span_induction (p := fun u _ => u ⊗ₜ v ∈ J) (fun u a => ?_) (by simp) (fun _ _ _ _ a b => by simpa [add_tmul] using add_mem a b)
      (fun c _ _ a => by simpa using J.mul_mem_left (c ⊗ₜ 1) a) a
    refine Submodule.span_induction (p := fun v _ => u ⊗ₜ v ∈ J) (fun v b => ?_) (by simp) (fun _ _ _ _ a b => by simpa [tmul_add] using add_mem a b)
      (fun c _ _ a => by simpa using J.mul_mem_left (1 ⊗ₜ c) a) b
    obtain ⟨p, a⟩ := Set.mem_iUnion.1 a
    obtain ⟨q, b⟩ := Set.mem_iUnion.1 b
    obtain ⟨c, d, e⟩ : ∃ c d : ℕ, p + c = q + d := ⟨(q - p).toNat, (p - q).toNat, by omega⟩
    have m : (u * 𝔸.x i ^ c) ⊗ₜ (v * 𝔹.x j ^ d) ∈ I := Ideal.subset_span <| Set.mem_iUnion.2 ⟨p + c, tmul_mem
      (by simpa [add_smul, add_assoc] using SetLike.mul_mem_graded a (SetLike.pow_mem_graded c (𝔸.mem i)))
      (by simpa [e, add_smul, add_assoc] using SetLike.mul_mem_graded b (SetLike.pow_mem_graded d (𝔹.mem j)))⟩
    refine Filter.eventually_atTop.2 ⟨c + d, fun k l => ?_⟩
    convert I.mul_mem_left ((𝔸.x i ^ (k - c)) ⊗ₜ (𝔹.x j ^ (k - d))) m using 1
    simp only [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]
    rw [((𝔸.central i u).pow_left _).left_comm, ((𝔹.central j v).pow_left _).left_comm, pow_sub_mul_pow _ (by omega), pow_sub_mul_pow _ (by omega)]
  obtain ⟨n, a⟩ := 𝔸.strong g.1 i
  obtain ⟨m, b⟩ := 𝔹.strong g.2 j
  obtain ⟨k, h⟩ := Filter.Eventually.exists (J.mul_mem_left ((𝔸.x i ^ m) ⊗ₜ (𝔹.x j ^ n)) (key a b))
  exact ⟨m + n + k, by simpa [← pow_add, add_comm n m] using h⟩

abbrev axes : Axes (deg 𝒜 ℬ) ((r + 1) * s + r) where
  h := (𝔸.h, 𝔹.h)
  x i := 𝔸.x (index i).1 ⊗ₜ 𝔹.x (index i).2
  mem _ := (form (𝔸.form _) (𝔹.form _)).mem
  central _ := (form (𝔸.form _) (𝔹.form _)).central
  strong _ _ := strong ..

variable {C : Type*} [Category C] [Preadditive C]

theorem act_tmul (M : GrMod (deg 𝒜 ℬ) C) (a a' b b' x y) :
    M.act (a, b) (a', b) (x ⊗ₜ 1) ≫ M.act (a', b) (a', b') (1 ⊗ₜ y) = M.act (a, b) (a', b') (x ⊗ₜ y) := by
  refine ext₂ 𝒜 ℬ (f := fun x y => M.act (a, b) (a', b) (x ⊗ₜ 1) ≫ M.act (a', b) (a', b') (1 ⊗ₜ y)) (f' := fun x y => M.act _ _ (x ⊗ₜ y))
    (fun g h x p y q => ?_) x y
  have m := tmul_mem (g := (g, 0)) p (SetLike.one_mem_graded ℬ)
  by_cases e : g + a = a'
  · rw [← M.act_mul _ _ m (by simpa)]; simp
  · rw [M.act_of_ne m (by simpa), M.act_of_ne (tmul_mem (g := (g, h)) p q) (by simp [e]), zero_comp]

theorem act_tmul' (M : GrMod (deg 𝒜 ℬ) C) (a a' b b' x y) :
    M.act (a, b) (a, b') (1 ⊗ₜ y) ≫ M.act (a, b') (a', b') (x ⊗ₜ 1) = M.act (a, b) (a', b') (x ⊗ₜ y) := by
  refine ext₂ 𝒜 ℬ (f := fun x y => M.act (a, b) (a, b') (1 ⊗ₜ y) ≫ M.act (a, b') (a', b') (x ⊗ₜ 1)) (f' := fun x y => M.act _ _ (x ⊗ₜ y))
    (fun g h x p y q => ?_) x y
  have m := tmul_mem (g := (0, h)) (SetLike.one_mem_graded 𝒜) q
  by_cases e : h + b = b'
  · rw [← M.act_mul _ _ m (by simpa)]; simp
  · rw [M.act_of_ne m (by simpa), M.act_of_ne (tmul_mem (g := (g, h)) p q) (by simp [e]), zero_comp]

variable (𝒜 ℬ C)

abbrev slice (b : H) : GrMod (deg 𝒜 ℬ) C ⥤ GrMod 𝒜 C where
  obj M :=
    { obj a := M.obj (a, b)
      act _ _ := .mk' (fun x => M.act _ _ (x ⊗ₜ 1)) (by simp [add_tmul])
      act_of_ne {g _ _ _} m n := M.act_of_ne (tmul_mem (g := (g, 0)) m (SetLike.one_mem_graded ℬ)) (by simpa)
      act_one _ := M.act_one _
      act_mul {g _ a _} c y m e := .trans (by simp) (M.act_mul (b := (a, b)) (c, b) (y ⊗ₜ 1) (tmul_mem (g := (g, 0)) m (SetLike.one_mem_graded ℬ)) (by simpa)) }
  map f := ⟨fun _ => f.app _, fun _ _ _ => f.comm ..⟩

instance (b) : (slice 𝒜 ℬ C b).Additive where

abbrev curry : GrMod (deg 𝒜 ℬ) C ⥤ GrMod ℬ (GrMod 𝒜 C) where
  obj M :=
    { obj b := (slice 𝒜 ℬ C b).obj M
      act _ _ := .mk' (fun y => ⟨fun _ => M.act _ _ (1 ⊗ₜ y), fun _ _ _ => (act_tmul M ..).trans (act_tmul' M ..).symm⟩)
        fun _ _ => by ext; simp [tmul_add]
      act_of_ne {g _ _ _} m n := GrMod.hom_ext fun _ => M.act_of_ne (tmul_mem (g := (0, g)) (SetLike.one_mem_graded 𝒜) m) (by simpa)
      act_one _ := GrMod.hom_ext fun _ => M.act_one _
      act_mul {g _ b _} c y m e := GrMod.hom_ext fun a =>
        .trans (by simp) (M.act_mul (b := (a, b)) (a, c) (1 ⊗ₜ y) (tmul_mem (g := (0, g)) (SetLike.one_mem_graded 𝒜) m) (by simpa)) }
  map f := ⟨fun b => (slice 𝒜 ℬ C b).map f, fun _ _ _ => GrMod.hom_ext fun _ => f.comm ..⟩

instance : (curry 𝒜 ℬ C).Additive where

variable {𝒜 ℬ C} in
def both (N : GrMod ℬ (GrMod 𝒜 C)) (g h : G × H) : A ⊗[ℤ] B →+ ((N.obj g.2).obj g.1 ⟶ (N.obj h.2).obj h.1) :=
  liftAddHom (.mk' (fun x => .mk' (fun y => (N.obj g.2).act g.1 h.1 x ≫ (N.act g.2 h.2 y).app h.1) (by simp)) fun _ _ => by ext; simp)
    fun _ _ _ => by simp only [map_zsmul, AddMonoidHom.smul_apply]

variable {𝒜 ℬ C} in
theorem both_tmul (N : GrMod ℬ (GrMod 𝒜 C)) (g h x y) : both N g h (x ⊗ₜ y) = (N.obj g.2).act g.1 h.1 x ≫ (N.act g.2 h.2 y).app h.1 := (rfl)

variable {𝒜 ℬ C} in
theorem both_comm {N N' : GrMod ℬ (GrMod 𝒜 C)} (f : N ⟶ N') (g h z) : both N g h z ≫ (f.app h.2).app h.1 = (f.app g.2).app g.1 ≫ both N' g h z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ u v => simp [u, v]
  | tmul x y => rw [both_tmul, both_tmul, Category.assoc, ← GrMod.comp_app, f.comm, GrMod.comp_app, GrMod.Hom.comm_assoc]

abbrev uncurry : GrMod ℬ (GrMod 𝒜 C) ⥤ GrMod (deg 𝒜 ℬ) C where
  obj N :=
    { obj g := (N.obj g.2).obj g.1
      act := both N
      act_of_ne m n := AddMonoidHom.eqOn_closure (g := 0) (Set.forall_mem_image2.2 fun x p y q => by
        obtain n | n := not_and_or.1 (mt Prod.ext_iff.2 n)
        · simp [both_tmul, GrMod.act_of_ne _ p n]
        · simp [both_tmul, GrMod.act_of_ne _ q n]) m
      act_one _ := by simp [Algebra.TensorProduct.one_def, both_tmul]
      act_mul {_ a b _} c w m e := AddMonoidHom.eqOn_closure (f := (both N a c).comp (.mulLeft w))
        (g := (Preadditive.rightComp _ (both N b c w)).comp (both N a b)) (Set.forall_mem_image2.2 fun x p y q => by
          change both N a c (w * _) = both N a b _ ≫ _
          induction w using TensorProduct.inductionOn with
          | add _ _ u v => simp [add_mul, u, v]
          | tmul u v => simp [both_tmul, GrMod.act_mul _ _ _ p congr($(e).1), GrMod.act_mul _ _ _ q congr($(e).2)]) m }
  map f := ⟨fun g => (f.app g.2).app g.1, both_comm f⟩

instance : (uncurry 𝒜 ℬ C).Additive where

def equiv : GrMod ℬ (GrMod 𝒜 C) ≌ GrMod (deg 𝒜 ℬ) C := .mk (uncurry 𝒜 ℬ C) (curry 𝒜 ℬ C)
  (NatIso.ofComponents fun N => GrMod.isoMk (fun b => GrMod.isoMk (fun _ => .refl _) fun a a' x => by simpa using (both_tmul N (a, b) (a', b) x 1).symm)
    fun b b' y => GrMod.hom_ext fun a => by simpa using (both_tmul N (a, b) (a, b') 1 y).symm)
  (NatIso.ofComponents fun M => GrMod.isoMk (fun _ => .refl _) fun g h z => by
    induction z using TensorProduct.inductionOn with
    | add _ _ u v => simp_all
    | tmul x y => exact (Category.comp_id _).trans ((act_tmul M ..).trans (Category.id_comp _).symm))

instance : (curry 𝒜 ℬ C).IsEquivalence := (equiv 𝒜 ℬ C).isEquivalence_inverse

instance : (uncurry 𝒜 ℬ C).IsEquivalence := (equiv 𝒜 ℬ C).isEquivalence_functor

end FormsAsCovers.Shear.Segre
