import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.Product

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian
open CategoryTheory AlgebraicGeometry MonObj Filter Topology

variable {K L L' : Type} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] [AddCommGroup W] [Module ℚ_[ℓ] W]
  {A B : AbelianVariety K} {ρ : Representation ℚ_[ℓ] Gal(L/K) V} {τ : Representation ℚ_[ℓ] Gal(L/K) W}

def specMap (e : L →ₐ[K] L') : specOver K L' ⟶ specOver K L :=
  Over.homMk (Spec.map (CommRingCat.ofHom (e : L →+* L'))) <| by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact e.commutes a

theorem specMap_comp {M : Type} [Field M] [Algebra K M] (e : L →ₐ[K] L') (f : L' →ₐ[K] M) :
    specMap f ≫ specMap e = specMap (f.comp e) := Over.OverMorphism.ext (Spec.map_comp _ _).symm

theorem specMap_id : specMap (AlgHom.id K L) = 𝟙 _ := Over.OverMorphism.ext (Spec.map_id _)

namespace TateModule
variable (S : TateModule A ρ)

def change (e : L ≃ₐ[K] L') : TateModule A (ρ.comp (AlgEquiv.autCongr e.symm).toMonoidHom) := by
  let E : (specOver K L ⟶ A.X) ≃* (specOver K L' ⟶ A.X) :=
    { toFun P := specMap e.toAlgHom ≫ P
      invFun P := specMap e.symm.toAlgHom ≫ P
      left_inv P := by simp [← Category.assoc, specMap_comp, specMap_id]
      right_inv P := by simp [← Category.assoc, specMap_comp, specMap_id]
      map_mul' P Q := MonObj.comp_mul .. }
  refine ⟨fun a => E (S.point a), fun a b => by rw [S.point_add, map_mul], fun P => ?_, ?_, fun σ a => ?_⟩
  · obtain ⟨P, rfl⟩ := E.surjective P
    simpa only [E.injective.eq_iff, ← map_pow, E.map_eq_one_iff] using S.range P
  · simpa only [E.map_eq_one_iff] using S.kernel
  · rw [MonoidHom.comp_apply, S.galois]
    change specMap e.toAlgHom ≫ specMap (AlgEquiv.autCongr e.symm σ).toAlgHom ≫ _ = specMap σ.toAlgHom ≫ specMap e.toAlgHom ≫ _
    simp only [← Category.assoc, specMap_comp]
    congr 2
    ext; simp

theorem point_sub (a b : V) : S.point (a - b) = S.point a / S.point b := by
  rw [eq_div_iff_mul_eq', ← S.point_add, sub_add_cancel]

theorem point_zsmul (n : ℤ) (a : V) : S.point (n • a) = S.point a ^ n :=
  map_zsmul (AddMonoidHom.mk' (fun a => Additive.ofMul (S.point a)) S.point_add) n a

theorem point_nsmul (n : ℕ) (a : V) : S.point (n • a) = S.point a ^ n := by
  simpa using S.point_zsmul n a

theorem linear_ext {f g : W →ₗ[ℚ_[ℓ]] V} (h : ∀ a, S.point (f a) = S.point (g a)) : f = g := by
  obtain ⟨n, b, hb⟩ := S.kernel
  refine LinearMap.ext fun a => sub_eq_zero.1 (b.ext_elem fun i => ?_)
  by_contra ne
  rw [map_zero, Finsupp.zero_apply] at ne
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℚ_[ℓ]
  have := (hb ((c / b.repr (f a - g a) i) • (f a - g a))).1
    (by rw [smul_sub, S.point_sub, ← map_smul, ← map_smul, h, div_self']) i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ ne] at this
  exact hc.not_ge this

theorem exists_vector (T : TateModule A τ) {a : V} (ha : ∀ c : ℚ_[ℓ], ‖c‖ ≤ 1 → S.point (c • a) = 1) :
    ∃ w, ∀ c : ℚ_[ℓ], T.point (c • w) = S.point (c • a) := by
  obtain ⟨n, b, hb⟩ := T.kernel
  have ne : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 hℓ.out.ne_zero
  let pt (x : Fin n → ℚ_[ℓ]) := T.point (b.equivFun.symm x)
  have eq (x y) : pt x = pt y ↔ ‖x - y‖ ≤ 1 := by
    rw [← div_eq_one, ← T.point_sub, ← map_sub, hb, pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [← b.equivFun_apply, b.equivFun.apply_symm_apply]
  have zero : pt 0 = 1 := by simp only [pt, map_zero, point_zero]
  let Z (c : ℚ_[ℓ]) := {x | pt (c • x) = S.point (c • a)}
  have mul (m : ℕ) (c) : Z c ⊆ Z (m * c) := fun x (hx : T.point _ = _) => by
    change T.point _ = _
    rw [mul_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul, T.point_nsmul, S.point_nsmul, hx]
  have ball (c) : ∃ y, Z c = {x | ‖c • x - y‖ ≤ 1} := by
    obtain ⟨y, hy⟩ := (T.range _).2 ((S.range _).1 ⟨c • a, rfl⟩)
    obtain ⟨y, rfl⟩ := b.equivFun.symm.surjective y
    exact ⟨y, by simp only [Z, ← hy, ← eq, pt]⟩
  have one : Z 1 = Metric.closedBall 0 1 := by
    ext x
    simp only [Z, ha 1 (by simp), ← zero, eq]
    simp
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun j => Z ((ℓ : ℚ_[ℓ]) ^ j)⁻¹)
    (fun j => by convert mul ℓ _ using 2; field_simp; ring)
    (fun j => by obtain ⟨y, hy⟩ := ball ((ℓ : ℚ_[ℓ]) ^ j)⁻¹; exact ⟨(ℓ : ℚ_[ℓ]) ^ j • y, by simp [hy, ne]⟩)
    (by simpa [one] using isCompact_closedBall _ _)
    (fun j => by obtain ⟨y, hy⟩ := ball ((ℓ : ℚ_[ℓ]) ^ j)⁻¹; rw [hy]; exact isClosed_le (by fun_prop) continuous_const)
  rw [Set.mem_iInter] at hx
  have small : ‖x‖ ≤ 1 := by simpa [one] using hx 0
  refine ⟨b.equivFun.symm x, fun c => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ‖(ℓ : ℚ_[ℓ]) ^ j * c‖ ≤ 1 :=
    (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).mul_const c).norm.eventually_le_const
      (by simp)).exists
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec j (⟨_, hj⟩ : ℤ_[ℓ]))
  generalize PadicInt.appr (⟨_, hj⟩ : ℤ_[ℓ]) j = m at hd
  have : (ℓ : ℚ_[ℓ]) ^ j * c - m = ℓ ^ j * d := congrArg Subtype.val hd
  obtain rfl : c = m * ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ + d := by field_simp; linear_combination this
  rw [add_smul, add_smul, T.point_add, S.point_add, ← map_smul, ← map_smul, ha d d.2, ← zero]
  exact congrArg₂ _ (mul m _ (hx j)) ((eq _ _).2 (by simpa [norm_smul] using (mul_le_of_le_one_left (norm_nonneg x) d.norm_le_one).trans small))

theorem exists_linear (T : TateModule A τ) : ∃ f : V →ₗ[ℚ_[ℓ]] W, ∀ a, T.point (f a) = S.point a := by
  classical
  obtain ⟨n, b, hb⟩ := S.kernel
  choose w hw using fun i => S.exists_vector T (a := b i) fun c hc => (hb _).2 fun j => by
    by_cases h : i = j <;> simp [h, hc]
  refine ⟨b.constr ℚ_[ℓ] w, fun a => ?_⟩
  rw [← b.sum_repr a]
  refine Finset.sum_induction _ (fun a => T.point (b.constr ℚ_[ℓ] w a) = S.point a) (fun x y hx hy => ?_) (by simp)
    fun i _ => by rw [map_smul, b.constr_basis, hw]
  rw [map_add, T.point_add, S.point_add, hx, hy]

theorem exists_equiv (T : TateModule A τ) : ∃ e : ρ.Equiv τ, ∀ a, T.point (e a) = S.point a := by
  obtain ⟨f, hf⟩ := S.exists_linear T
  obtain ⟨g, hg⟩ := T.exists_linear S
  exact ⟨.mk (.ofLinearMap f g (T.linear_ext (by simp [hf, hg])) (S.linear_ext (by simp [hf, hg])))
    fun σ => T.linear_ext (by simp [hf, S.galois, T.galois]), hf⟩

variable {S} {φ ψ : A.X ⟶ A.X} {f g : Module.End ℚ_[ℓ] V}

theorem Induces.unique (h : S.Induces S φ f) (h' : S.Induces S φ g) : f = g :=
  S.linear_ext fun a => (h a).symm.trans (h' a)

theorem Induces.commute (h : S.Induces S φ f) (σ) : Commute (ρ σ) f :=
  S.linear_ext fun a => by simp only [Module.End.mul_apply, S.galois, ← h _, Category.assoc]

theorem isMonHom_of (φ : A.X ⟶ A.X) (h : ∀ (T : Over (Spec (.of K))) (a b : T ⟶ A.X), (a * b) ≫ φ = a ≫ φ * b ≫ φ) :
    IsMonHom φ where
  one_hom := by rw [MonObj.one_eq_one]; simpa using (h (MonoidalCategoryStruct.tensorUnit _) 1 1).symm
  mul_hom := by rw [MonObj.mul_eq_mul, h, MonObj.comp_mul]; simp

variable (S)

def ring : Subring (Module.End ℚ_[ℓ] V) where
  carrier := {f | ∃ φ, IsMonHom φ ∧ S.Induces S φ f}
  one_mem' := ⟨𝟙 _, inferInstance, fun _ => Category.comp_id _⟩
  mul_mem' := fun ⟨φ, _, h⟩ ⟨ψ, _, h'⟩ => ⟨ψ ≫ φ, inferInstance, fun a => by rw [← Category.assoc, h', h]; rfl⟩
  zero_mem' := ⟨1, isMonHom_of _ (by simp), fun _ => by simp⟩
  add_mem' := fun ⟨φ, _, h⟩ ⟨ψ, _, h'⟩ => ⟨φ * ψ, isMonHom_of _ fun _ _ _ => by
    simp only [MonObj.comp_mul, MonObj.mul_comp]; exact _root_.mul_mul_mul_comm .., fun a => by
    rw [MonObj.comp_mul, h, h', ← S.point_add]; rfl⟩
  neg_mem' := fun {f} ⟨φ, _, h⟩ => ⟨φ⁻¹, isMonHom_of _ fun _ _ _ => by
    simp only [GrpObj.comp_inv, MonObj.mul_comp, _root_.mul_inv], fun a => by
    rw [GrpObj.comp_inv, h]; simpa using (S.point_sub 0 (f a)).symm⟩

def algebra : Subring (Module.End ℚ_[ℓ] V) where
  carrier := {f | ∃ m : ℕ, m ≠ 0 ∧ m • f ∈ S.ring}
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := fun ⟨m, hm, h⟩ ⟨n, hn, h'⟩ => ⟨m * n, mul_ne_zero hm hn, by rw [← smul_mul_smul_comm]; exact mul_mem h h'⟩
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := fun {f g} ⟨m, hm, h⟩ ⟨n, hn, h'⟩ => ⟨m * n, mul_ne_zero hm hn, by
    rw [smul_add, mul_smul, mul_smul, smul_comm m n f]; exact add_mem (nsmul_mem h _) (nsmul_mem h' _)⟩
  neg_mem' := fun ⟨m, hm, h⟩ => ⟨m, hm, by rw [smul_neg]; exact neg_mem h⟩

theorem ring_le : S.ring ≤ S.algebra := fun _ h => ⟨1, one_ne_zero, by rwa [one_smul]⟩

variable {S}

theorem smul_mem (q : ℚ) (h : f ∈ S.algebra) : (q : ℚ_[ℓ]) • f ∈ S.algebra := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨m * q.den, mul_ne_zero hm q.den_ne_zero, ?_⟩
  convert zsmul_mem h q.num using 1
  have : (q : ℚ_[ℓ]) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
  match_scalars
  linear_combination m * this

theorem exists_of_mem (h : f ∈ S.algebra) : ∃ (q : ℚ) (φ : A.X ⟶ A.X) (g : Module.End ℚ_[ℓ] V),
    q ≠ 0 ∧ IsMonHom φ ∧ S.Induces S φ g ∧ f = (q : ℚ_[ℓ]) • g := by
  obtain ⟨m, hm, φ, hφ, h⟩ := h
  exact ⟨m⁻¹, φ, _, by simpa, hφ, h, by rw [← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_smul]; simp [hm]⟩

theorem commute_of_mem (h : f ∈ S.algebra) (σ) : Commute (ρ σ) f := by
  obtain ⟨q, φ, g, -, -, i, rfl⟩ := exists_of_mem h
  exact (i.commute σ).smul_right _

end TateModule
end ShtukaTheory.Abelian
