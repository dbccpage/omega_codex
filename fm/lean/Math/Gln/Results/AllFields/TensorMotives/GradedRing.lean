import Gln.Results.AllFields.TensorMotives.Steps
import Gln.Results.AllFields.Kunneth.CohomologyRing
import Gln.Results.AllFields.TensorMotives.Grading
import Gln.Results.AllFields.ProperCorrespondences.AlgebraicFamilies

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (bcMap)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

open Category (mem_alg variety_bar pullTotal_lof)
open ProperChow.Algebraic (swap)

attribute [local instance] Place.prime

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct Chow.one pullTotal cupTotal totalPushPull integral push Family.IsAlgebraic

namespace Rings

section

variable {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ Qb) {d d' e : ℕ} {X Y Z : Scheme.{0}} {f : X ⟶ Spec (.of Qb)} {g : Y ⟶ Spec (.of Qb)} {z : Z ⟶ Spec (.of Qb)} {a : Z ⟶ X} {b : Z ⟶ Y}

theorem totalPushPull_adjoint (hf : IsVariety d f) (hg : IsVariety d' g) (hz : IsPure e z) (ha : a ≫ f = z) (hb : b ≫ g = z) (x y) :
    Tot.int d' h g (cupTotal ℓ Y (totalPushPull h e d' g a b x) y) = Tot.int d h f (cupTotal ℓ X x (totalPushPull h e d f b a y)) :=
  (Tot.adjoint h hg hz a hb x y).1.trans (Tot.adjoint h hf hz b ha y x).2.symm

theorem totalPushPull_degree {r : ℤ} (t : e + r = d') (i x) : totalPushPull h e d' g a b (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = 0 ∨
    ∃ (j : ℕ) (y : _), j = i + 2 * r ∧ totalPushPull h e d' g a b (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = lof ℚ_[ℓ] ℕ (H ℓ Y) j y := by
  by_cases s : 2 * e ≤ i + 2 * d'
  · obtain ⟨j, s⟩ := Nat.exists_eq_add_of_le' s
    exact .inr ⟨j, _, by omega, Tot.totalPushPull_lof h g a b s x⟩
  · exact .inl (Tot.totalPushPull_lof_eq_zero h g a b s x)

end

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] {X Y : Variety k} {r s : ℤ} {u u' : Fam E X Y}

variable (E) in
def gen (c : Roof X Y r) : Fam E X Y := Category.gen E c

theorem alg_gen (c : Roof X Y r) : Alg r (gen E c) := mem_alg.1 (Submodule.subset_span ⟨c, rfl⟩)

theorem alg_zero : Alg (E := E) (X := X) (Y := Y) r fun _ => 0 := mem_alg.1 (zero_mem _)

theorem alg_add (h : Alg r u) (h' : Alg r u') : Alg (X := X) (Y := Y) r fun v => u v + u' v := mem_alg.1 (add_mem (mem_alg.2 h) (mem_alg.2 h'))

theorem alg_smul (a : E) (h : Alg r u) : Alg (X := X) (Y := Y) r fun v => v.j a • u v := mem_alg.1 (Submodule.smul_mem _ a (mem_alg.2 h))

theorem ind {P : Fam E X Y → Prop} (h : Alg r u) (one : ∀ c : Roof X Y r, P (gen E c)) (zero : P fun _ => 0) (add : ∀ u u', P u → P u' → P fun v => u v + u' v)
    (smul : ∀ (a : E) u, P u → P fun v => v.j a • u v) : P u :=
  Submodule.span_induction (p := fun (u : Category.Fam E X Y) _ => P u) (fun _ m => m.elim fun c e => e ▸ one c) zero (fun u u' _ _ => add u u') (fun a u _ => smul a u) (mem_alg.2 h)

theorem gen_mem (c : Roof X Y r) (v : Place E) (n) : ∀ x ∈ X.degree v n, gen E c v x ∈ Y.degree v (n + 2 * r) :=
  Grade.map_mem (K := PadicAlgCl v.ℓ) (M := H v.ℓ X.bar) (N := H v.ℓ Y.bar) (u := c.act v.h) (totalPushPull_degree (X := X.bar) (Y := Y.bar) v.h c.degree) n

theorem act_swap (t : s + Y.d = r + X.d) (c : Roof X Y r) (v : Place E) (x y) :
    Y.integral v (Y.mul v (gen E c v x) y) = X.integral v (X.mul v x (gen E (swap t c) v y)) :=
  Base.adjoint (K := PadicAlgCl v.ℓ) (a := c.act v.h) (b := (swap t c).act v.h)
    (totalPushPull_adjoint (X := X.bar) (Y := Y.bar) (Z := UnitarySimilitudeShimura.bc c.g (algebraMap k Qb)) (a := bcMap _ c.a c.ha) (b := bcMap _ c.b c.hb) v.h (variety_bar X) (variety_bar Y)
      (((st_sheets k c.e c.Z).2 c.g c.pure).2.2.2 Qb (algebraMap k Qb)) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd _ _) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd _ _)) x y

theorem one_eq (X : Variety k) (v : Place E) : X.one v = (1 ⊗ₜ lof ℚ_[v.ℓ] ℕ (H v.ℓ X.bar) 0 (one v.ℓ X.bar) : X.V v) :=
  LinearMap.baseChange_tmul (lof ℚ_[v.ℓ] ℕ (H v.ℓ X.bar) 0) (1 : PadicAlgCl v.ℓ) _

theorem unit (X : Variety k) (v : Place E) (x) : X.mul v (X.one v) x = x ∧ X.mul v x (X.one v) = x :=
  one_eq X v ▸ Base.unit (K := PadicAlgCl v.ℓ) (fun x => ⟨Tot.one_cup (X := X.bar) x, Tot.cup_one x⟩) x

theorem pull_id (X : Variety k) (v : Place E) : Variety.pull (𝟙 X) v = .id :=
  (congrArg (LinearMap.baseChange _) ((congrArg (pullTotal (X := X.bar) (Z := X.bar) v.ℓ) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_id _)).trans Category.pullTotal_id)).trans LinearMap.baseChange_id

theorem pull_comp {W : Variety k} (a : W ⟶ Y) (b : Y ⟶ X) (v : Place E) : Variety.pull (a ≫ b) v = Variety.pull a v ∘ₗ Variety.pull b v :=
  (congrArg (LinearMap.baseChange _) ((congrArg (pullTotal (X := X.bar) (Z := W.bar) v.ℓ) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_comp a.1 b.1 a.2 b.2 _).symm).trans
    (Category.pullTotal_comp (X := W.bar) (Y := Y.bar) (Z := X.bar) _ _))).trans (LinearMap.baseChange_comp _ _)

theorem pull_mul (a : Y ⟶ X) (v : Place E) (x y) : Variety.pull a v (X.mul v x y) = Y.mul v (Variety.pull a v x) (Variety.pull a v y) :=
  Base.map_mul (K := PadicAlgCl v.ℓ) (Tot.pull_cup (X := X.bar) (Y := Y.bar) _) x y

theorem pull_one (a : Y ⟶ X) (v : Place E) : Variety.pull a v (X.one v) = Y.one v :=
  one_eq X v ▸ one_eq Y v ▸ (LinearMap.baseChange_tmul _ _ _).trans (congrArg _ (Tot.pull_one (X := X.bar) (Y := Y.bar) _))

theorem assoc (X : Variety k) (v : Place E) (x y z) : X.mul v (X.mul v x y) z = X.mul v x (X.mul v y z) :=
  Base.assoc (K := PadicAlgCl v.ℓ) (Tot.assoc (X := X.bar)) x y z

theorem comm (X : Variety k) (v : Place E) (i j : ℕ) : ∀ x ∈ X.degree v i, ∀ y ∈ X.degree v j, X.mul v x y = (-1) ^ (i * j) • X.mul v y x :=
  Grade.comm (K := PadicAlgCl v.ℓ) (M := H v.ℓ X.bar) (fun _ _ => Tot.comm) i j

theorem internal (X : Variety k) (v : Place E) : DirectSum.IsInternal (X.degree v) :=
  Grade.internal (F := ℚ_[v.ℓ]) (K := PadicAlgCl v.ℓ) (M := H v.ℓ X.bar)

theorem degree_nat (X : Variety k) (v : Place E) (i : ℕ) : X.degree v i = LinearMap.range (incl X v i) :=
  Grade.deg_nat (F := ℚ_[v.ℓ]) (PadicAlgCl v.ℓ) (H v.ℓ X.bar) i

theorem degree_bot (X : Variety k) (v : Place E) (n : ℤ) : n < 0 ∨ 2 * X.d < n → X.degree v n = ⊥ :=
  fun _ => Grade.deg_bot (F := ℚ_[v.ℓ]) (K := PadicAlgCl v.ℓ) (M := H v.ℓ X.bar) fun i e => (EtaleCohomologyTheory.W_fin (l := v.ℓ) _ X.d (variety_bar X).sp).2 i (by omega)

theorem one_mem (X : Variety k) (v : Place E) : X.one v ∈ X.degree v 0 :=
  one_eq X v ▸ Grade.mem (F := ℚ_[v.ℓ]) (K := PadicAlgCl v.ℓ) (M := H v.ℓ X.bar) (i := 0) rfl 1 _

theorem mul_mem (X : Variety k) (v : Place E) (i j : ℤ) : ∀ x ∈ X.degree v i, ∀ y ∈ X.degree v j, X.mul v x y ∈ X.degree v (i + j) :=
  Grade.mul_mem (K := PadicAlgCl v.ℓ) (M := H v.ℓ X.bar) (fun _ _ x y => ⟨_, Tot.cup_lof rfl x y⟩) i j

theorem integral_zero (X : Variety k) (v : Place E) (i : ℤ) : i ≠ 2 * X.d → ∀ x ∈ X.degree v i, X.integral v x = 0 :=
  fun _ => Grade.fn_zero (K := PadicAlgCl v.ℓ) (M := H v.ℓ X.bar) fun _ x _ => Tot.int_neg (X := X.bar) (d := X.d) v.h _ (by omega) x

theorem finite (X : Variety k) (v : Place E) : Module.Finite (PadicAlgCl v.ℓ) (X.Coh v) :=
  have := Category.finite X v.ℓ
  inferInstanceAs (Module.Finite _ (X.V v))

theorem perfect (X : Variety k) (v : Place E) (x) : ((∀ y, X.integral v (X.mul v x y) = 0) → x = 0) ∧ ((∀ y, X.integral v (X.mul v y x) = 0) → x = 0) :=
  ⟨Base.left (K := PadicAlgCl v.ℓ) (Tot.perfect (Y := X.bar) v.h (variety_bar X)).1 x, Base.right (K := PadicAlgCl v.ℓ) (Tot.perfect (Y := X.bar) v.h (variety_bar X)).2 x⟩

theorem galois_mul (X : Variety k) (v : Place E) (g x y) : gal X v g (X.mul v x y) = X.mul v (gal X v g x) (gal X v g y) :=
  Base.map_mul (K := PadicAlgCl v.ℓ) (a := X.galois v.ℓ g) (b := X.galois v.ℓ g) (Tot.pull_cup (X := X.bar) (Y := X.bar) _) x y

theorem galois_one (X : Variety k) (v : Place E) (g) : gal X v g (X.one v) = X.one v :=
  one_eq X v ▸ (LinearMap.baseChange_tmul _ _ _).trans (congrArg _ (Tot.pull_one (X := X.bar) (Y := X.bar) _))

theorem galois_mem (X : Variety k) (v : Place E) (g n) : ∀ x ∈ X.degree v n, gal X v g x ∈ X.degree v n :=
  fun x hx => add_zero n ▸ Grade.map_mem (K := PadicAlgCl v.ℓ) (M := H v.ℓ X.bar) (N := H v.ℓ X.bar) (u := X.galois v.ℓ g)
    (fun i x => .inr ⟨i, _, (add_zero _).symm, pullTotal_lof (X := X.bar) (Z := X.bar) _ i x⟩) n x hx

theorem galois_comm : Alg r u → ∀ v g x, gal Y v g (u v x) = χ v g ^ r • u v (gal X v g x) :=
  fun h => Category.equivariant roofs (mem_alg.2 h)

theorem alg_pull (a : Y ⟶ X) : Alg 0 (Variety.pull a : Fam E X Y) := Category.isAlgebraic_pull Leaves.push a.1 a.2

theorem alg_comp [CharZero E] {W : Variety k} {w : Fam E Y W} (h : Alg r u) (h' : Alg s w) : Alg (X := X) (Y := W) (r + s) fun v => w v ∘ₗ u v :=
  mem_alg.1 (Category.comp_mem roofs (mem_alg.2 h) (mem_alg.2 h'))

attribute [local irreducible] Variety.Coh Variety.mul Variety.integral Variety.degree Alg gen

theorem graded (h : Alg r u) (v n) : ∀ x ∈ X.degree v n, u v x ∈ Y.degree v (n + 2 * r) := fun x hx =>
  ind (P := fun u => u v x ∈ Y.degree v (n + 2 * r)) h (fun c => gen_mem c v n x hx) (zero_mem _) (fun _ _ => add_mem) fun _ _ => Submodule.smul_mem _ _

theorem transpose (h : Alg r u) (t : s + Y.d = r + X.d) : ∃ u' : Fam E Y X, Alg s u' ∧
    ∀ v x y, X.integral v (X.mul v (u' v y) x) = Y.integral v (Y.mul v y (u v x)) ∧ X.integral v (X.mul v x (u' v y)) = Y.integral v (Y.mul v (u v x) y) := by
  refine ind (P := fun u => ∃ u' : Fam E Y X, Alg s u' ∧ ∀ v x y, X.integral v (X.mul v (u' v y) x) = Y.integral v (Y.mul v y (u v x)) ∧
    X.integral v (X.mul v x (u' v y)) = Y.integral v (Y.mul v (u v x) y)) h (fun c => ⟨_, alg_gen (swap t c), fun v x y => ⟨act_swap t.symm (swap t c) v y x, (act_swap t c v x y).symm⟩⟩)
    ⟨_, alg_zero, fun v x y => ?_⟩ (fun _ _ ⟨_, a, e⟩ ⟨_, a', e'⟩ => ⟨_, alg_add a a', fun v x y => ?_⟩) fun q _ ⟨_, a, e⟩ => ⟨_, alg_smul q a, fun v x y => ?_⟩
  · simp only [LinearMap.zero_apply, map_zero, and_self]
  · simp only [LinearMap.add_apply, map_add, e, e', and_self]
  · simp only [LinearMap.smul_apply, map_smul, e, and_self]

end Rings

open Rings in
theorem ring (k : CharactersWithLocalConditions.Fld) (E : Type) [Field E] [CharZero E] : Ring k E :=
  ⟨pull_id, pull_comp, pull_mul, pull_one, assoc, fun X v x => (unit X v x).1, fun X v x => (unit X v x).2, Rings.comm, internal, degree_nat, degree_bot, Rings.one_mem, Rings.mul_mem,
    integral_zero, finite, perfect, galois_mul, galois_one, galois_mem, galois_comm, alg_pull, fun _ _ _ => alg_zero, fun a h h' => alg_add (alg_smul a h) h',
    fun h h' e => e ▸ alg_comp h h', graded, transpose⟩

end MainClauses.ArithmeticGeometry.Chow.Tensor
