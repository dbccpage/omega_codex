import Gln.GaussianModel.Varieties.CycleClasses.Smoothing

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory TensorProduct Finset
open Omega (rows)

variable {R κ κ' ν ν' : Type} [OpField R] [Algebra Qbar R] {S T : Blocks} [Fintype κ] [Fintype κ'] [Fintype ν] [Fintype ν'] (θ : R →ₐ[Qbar] R) (P : Pairing Qbar R R R)

def spread (A : Submodule R (ν → R)) : Submodule R (ν → R) := .span R ((θ ∘ ·) '' A)

theorem spread_ker (c : ν → ν' → R) {A : Submodule R (ν → R)} (h : ∀ z, z ∈ A ↔ ∀ q, ∑ p, z p * c p q = 0) (z) : z ∈ spread θ A ↔ ∀ q, ∑ p, z p * θ (c p q) = 0 := by
  classical
  let C := Matrix.of c
  replace h (z) : z ∈ A ↔ Matrix.vecMul z C = 0 := (h z).trans funext_iff.symm
  refine Iff.trans (b := Matrix.vecMul z (C.map θ) = 0) ⟨fun m => (Submodule.span_le (p := (C.map θ).vecMulLinear.ker)).2 ?_ m, fun k => ?_⟩ funext_iff
  · rintro _ ⟨z, m, rfl⟩; exact funext fun q => (θ.toRingHom.map_vecMul C z q).symm.trans (by rw [(h z).1 m]; exact map_zero _)
  obtain ⟨D, e⟩ := exists_quasi_matrix C
  rw [show z = Matrix.vecMul z ((1 - C * D).map θ.toRingHom) by simp [Matrix.map_sub, -AlgHom.toRingHom_eq_coe, Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, show Matrix.vecMul z (C.map θ.toRingHom) = 0 from k],
    Matrix.vecMul_eq_sum]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (h _).2 (congrFun (show (1 - C * D : Matrix ν ν R) * C = 0 by rw [Matrix.sub_mul, e, Matrix.one_mul, sub_self]) p), rfl⟩)

def Extends (V U : Submodule R (κ → R ⊗[Qbar] S.Ring)) (d : S.ι → ℤ) : Prop := U.comap (comb R κ d) = spread θ (V.comap (comb R κ d))

theorem extends_sols (u) {W : Problem S R κ} (h : W.Finite) (d) : Extends θ (sols u W) (sols u (W.map θ)) d := by
  have := h.fintype
  choose E k using fun m : S.Mark => Marked.exists_equations (R := R) (fun p => (S.basis d p).1) (((m.ideal u).map S.reduce).restrictScalars Qbar)
  have key (θ : R →ₐ[Qbar] R) (z) : comb R κ d z ∈ sols u (W.map θ) ↔ ∀ q : W × S.Index d, ∑ p, z p * θ (E q.1.1.1 p.2 q.2 • q.1.1.2 p.1) = 0 := by
    rw [mem_sols, Problem.map, Set.forall_mem_image, Prod.forall (α := W), Subtype.forall]
    refine forall₂_congr fun c _ => Iff.trans (iff_of_eq (congrArg (· ∈ _) ?_)) ((k c.1 fun p => ∑ a, z (a, p) * θ (c.2 a)).trans ?_)
    · simp only [comb_apply, Marked.combo_apply, sum_mul, sum_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]; exact sum_comm
    · simp only [Fintype.sum_prod_type_right, smul_sum, map_smul, mul_smul_comm]
  exact Submodule.ext fun z => (key θ z).trans (spread_ker θ _ (fun z => Iff.trans (by rw [show W.map (AlgHom.id Qbar R) = W from Set.image_id _]; rfl) (key (.id ..) z)) z).symm

omit [Fintype κ] in
theorem extends_extend (V : Submodule R (κ → R ⊗[Qbar] S.Ring)) (d) : Extends θ V (Omega.extend θ (rows S R κ d ⊓ V)) d := by
  refine Eq.trans (congrArg _ ?_) (Submodule.comap_map_eq_of_injective (comb_injective d) _)
  rw [spread, Submodule.map_span, Omega.extend, ← range_comb, ← Submodule.map_comap_eq, Submodule.map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr' fun z => funext <| by simp [comb_apply])

variable {X Y : Variety Qbar} {M : X.Rep R} {M' : Y.Rep R} {G : (X.prod Y).Rep R} {b : M → M' → G} (ι : M →ₗ[R] κ → R ⊗[Qbar] S.Ring) (ι' : M' →ₗ[R] κ' → R ⊗[Qbar] T.Ring)

def blend {A B : Type} [AddCommGroup A] [Module Qbar A] [AddCommGroup B] [Module Qbar B] : R ⊗[Qbar] A →ₗ[Qbar] R ⊗[Qbar] B →ₗ[Qbar] R ⊗[Qbar] (A ⊗[Qbar] B) :=
  map₂ ((LinearMap.mul Qbar R).compl₁₂ P.left.toLinearMap P.right.toLinearMap) (TensorProduct.mk ..)

@[simp] theorem blend_tmul {A B : Type} [AddCommGroup A] [Module Qbar A] [AddCommGroup B] [Module Qbar B] (r s) (a : A) (b : B) :
    blend P (r ⊗ₜ a) (s ⊗ₜ b) = (P.left r * P.right s) ⊗ₜ (a ⊗ₜ b) := rfl

theorem blend_mul {A B : Type} [CommRing A] [Algebra Qbar A] [CommRing B] [Algebra Qbar B] (v w) (a : A) (b : B) :
    blend P (v * 1 ⊗ₜ a) (w * 1 ⊗ₜ b) = blend P v w * 1 ⊗ₜ (a ⊗ₜ b) :=
  v.inductionOn (fun _ _ => w.inductionOn (by simp) fun _ _ a b => by simp only [add_mul, map_add, a, b]) fun _ _ a b => by simp only [add_mul, map_add, LinearMap.add_apply, a, b]

variable (b) in
def Ambient (C : G →ₗ[R] κ × κ' → R ⊗[Qbar] (S.Ring ⊗[Qbar] T.Ring)) : Prop := ∀ m m' k, C (b m m') k = blend P (ι m k.1) (ι' m' k.2)

variable {P} (B : P.Boxes M M' G b)
include B

omit [Fintype κ] [Fintype κ'] in
theorem exists_ambient : ∃ C, Ambient P b ι ι' C := by
  have k (r s : R) (v : R ⊗[Qbar] S.Ring) (w : R ⊗[Qbar] T.Ring) : blend P (r • v) (s • w) = (P.left r * P.right s) • blend P v w :=
    v.inductionOn (fun a _ => w.inductionOn (by simp [smul_tmul', (P.commute a s).mul_mul_mul_comm]) fun _ _ a b => by simp only [smul_add, map_add, a, b])
      fun _ _ a b => by simp only [smul_add, map_add, LinearMap.add_apply, a, b]
  exact (B.tensor.lift _ (fun m m' (k : κ × κ') => blend P (ι m k.1) (ι' m' k.2)) ⟨fun _ _ _ => funext <| by simp, fun _ _ _ => funext <| by simp,
    fun r _ _ => funext fun _ => by simpa using k r 1 .., fun r _ _ => funext fun _ => by simpa using k 1 r ..⟩).imp fun _ h _ _ => congrFun (h _ _)

variable {ι ι'} {C} (h : Ambient P b ι ι' C)
include h

theorem Ambient.smul [e : Embedded X S] [e' : Embedded Y T] (l : ∀ f m k, ι (e.reduce f • m) k = ι m k * 1 ⊗ₜ S.reduce f)
    (r : ∀ f m k, ι' (e'.reduce f • m) k = ι' m k * 1 ⊗ₜ T.reduce f) (φ : (X.prod Y).A →+ S.Ring ⊗[Qbar] T.Ring)
    (hφ : ∀ p q, φ (e.reduce p ⊗ₜ e'.reduce q) = S.reduce p ⊗ₜ T.reduce q) (a : (X.prod Y).A) (z k) : C (a • z) k = C z k * 1 ⊗ₜ φ a := by
  refine TensorProduct.inductionOn (motive := fun a : (X.prod Y).A => C (a • z) k = C z k * 1 ⊗ₜ φ a) a (e.surjective.forall.2 fun p => e'.surjective.forall.2 fun q => ?_)
    fun _ _ a b => by erw [add_smul, C.map_add, φ.map_add, tmul_add, mul_add, ← a, ← b]; rfl
  refine B.tensor.ext (f := .proj k ∘ₗ C ∘ₗ op G _) (g := .mulRight R _ ∘ₗ .proj k ∘ₗ C) (fun m m' => ?_) z
  have : op G (e.reduce p ⊗ₜ e'.reduce q) (b m m') = b (e.reduce p • m) (e'.reduce q • m') := by
    rw [B.left, B.right, smul_smul]; exact congrArg (op G · _) ((Algebra.TensorProduct.tmul_mul_tmul _ 1 1 _).trans (by rw [mul_one, one_mul])).symm
  simp only [LinearMap.comp_apply, this, LinearMap.proj_apply, LinearMap.mulRight_apply, h _ _ k, l, r, blend_mul, hφ]

theorem Ambient.coords [Spaced M] [Spaced M'] {g : (X.prod Y).G} {d d'} {j : M.Part g.1 →ₗ[R] _} {j' : M'.Part g.2 →ₗ[R] _} (i : Injective j) (i' : Injective j')
    (hj : ∀ m, comb R κ d (j m) = ι m.1) (hj' : ∀ m, comb R κ' d' (j' m) = ι' m.1) : ∃ J : G.Part g →ₗ[R] _ → _ → R, Injective J ∧
      (∀ z k, C z.1 k = ∑ q, ∑ p, J z (k.1, p) (k.2, q) ⊗ₜ ((S.basis d p).1 ⊗ₜ (T.basis d' q).1)) ∧
      ∀ z, z ∈ J.range ↔ (∀ q, (z · q) ∈ spread P.left j.range) ∧ ∀ p, z p ∈ spread P.right j'.range := by
  classical
  obtain ⟨g, g'⟩ := g
  have t' := B.part g g'
  obtain ⟨J, hJ'⟩ := t'.lift _ (fun m m' p q => P.left (j m p) * P.right (j' m' q)) ⟨fun _ _ _ => funext₂ <| by simp [add_mul], fun _ _ _ => funext₂ <| by simp [mul_add],
    fun _ _ _ => funext₂ <| by simp [mul_assoc], fun r _ _ => funext₂ <| by simp [(P.commute _ r).left_comm]⟩
  have ex {U ν : Type} [AddCommGroup U] [Module R U] [Module.Finite R U] [Fintype ν] (θ : R →ₐ[Qbar] R) (j : U →ₗ[R] ν → R) (i : Injective j) :
      ∃ v : ν → U, (∀ m, ∑ p, j m p • v p = m) ∧ ∀ z ∈ spread θ j.range, ∀ q, ∑ p, z p * θ (j (v p) q) = z q := by
    obtain ⟨r, h⟩ := exists_leftInverse j i
    have k (m) : ∑ p, j m p • r (fun q => if p = q then 1 else 0) = m := (r.pi_apply_eq_sum_univ _).symm.trans (LinearMap.congr_fun h m)
    refine ⟨_, k, fun z m q => Submodule.span_induction ?_ (by simp) (by simp +contextual [add_mul, sum_add_distrib]) (by simp +contextual [mul_assoc, ← mul_sum]) m⟩
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    simpa using congr(θ (j $(k m) q))
  obtain ⟨v, a, fix⟩ := ex P.left j i
  obtain ⟨v', a', fix'⟩ := ex P.right j' i'
  obtain ⟨β, hβ, t, hJ⟩ : ∃ β : M.Part g → M'.Part g' → G.Part (g, g'), (∀ m n, (β m n).1 = b m.1 n.1) ∧ IsTensor (P.left : R →+* R) (P.right : R →+* R) β ∧
      ∀ m n, J (β m n) = fun p q => P.left (j m p) * P.right (j' n q) := ⟨fun m n => ⟨_, B.mem m.2 n.2⟩, fun _ _ => rfl, t', hJ'⟩
  let K : (κ × S.Index d → κ' × T.Index d' → R) →ₗ[R] G.Part (g, g') := ∑ q, ∑ p, LinearMap.smulRight (S := R) ⟨⟨(· p q), fun _ _ => rfl⟩, fun _ _ => rfl⟩ (β (v p) (v' q))
  have hK (z) : K z = ∑ q, ∑ p, z p q • β (v p) (v' q) := by simp [K]
  refine ⟨J, LeftInverse.injective (g := K) (t.ext (f := K ∘ₗ J) (g := .id) fun m m' => ?_), fun z k => ?_, fun z => ⟨?_, fun m => ⟨K z, funext₂ fun p q => ?_⟩⟩⟩
  · refine (hK _).trans (Eq.trans (sum_congr rfl fun q _ => ?_) ((map_sum (AddMonoidHom.mk' _ (t.add_right m)) ..).symm.trans (congrArg (β m) (a' m'))))
    refine Eq.trans (sum_congr rfl fun p _ => ?_) ((map_sum (AddMonoidHom.mk' (β · (j' m' q • v' q)) (t.add_left · · _)) ..).symm.trans (congrArg (β · _) (a m)))
    simp only [AddMonoidHom.mk'_apply, hJ]; rw [t.smul_left, t.smul_right, mul_smul]; rfl
  · refine t.induction z (fun m m' => ?_) (fun y z a b => ?_) fun r z a => ?_
    · rw [hJ, hβ, h, ← hj, ← hj', comb_apply, comb_apply]; simp only [map_sum, LinearMap.sum_apply, blend_tmul]
    · simp only [map_add, Pi.add_apply, add_tmul, sum_add_distrib, ← a, ← b]; exact congrFun (C.map_add y.1 z.1) k
    · exact (congrFun (C.map_smul r z.1) k).trans (by simp only [Pi.smul_apply, a, smul_sum, map_smul]; rfl)
  · rintro ⟨z, rfl⟩
    refine t.induction z (fun m m' => ?_) (fun y z a b => ?_) fun r z a => ?_
    · rw [hJ]
      exact ⟨fun q => Set.mem_of_eq_of_mem (funext fun _ => P.commute ..) (Submodule.smul_mem _ (P.right (j' m' q)) (Submodule.subset_span ⟨_, ⟨m, rfl⟩, rfl⟩)),
        fun p => Submodule.smul_mem _ (P.left (j m p)) (Submodule.subset_span ⟨_, ⟨m', rfl⟩, rfl⟩)⟩
    · rw [map_add]; exact ⟨fun q => add_mem (a.1 q) (b.1 q), fun p => add_mem (a.2 p) (b.2 p)⟩
    · rw [map_smul]; exact ⟨fun q => Submodule.smul_mem _ r (a.1 q), fun p => Submodule.smul_mem _ r (a.2 p)⟩
  · simp only [hK, map_sum, map_smul, hJ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← sum_mul, fix _ (m.1 _), fix' _ (m.2 _)]

end GaussianVarieties.Class
