import Gln.GaussianModel.Varieties.WeilCohomology.Cohomology
import Gln.GaussianModel.Varieties.WeilCohomology.Morphisms
import Gln.GaussianModel.Cohomology.Spreading.Equations

noncomputable section
namespace GaussianVarieties.Weil
open CategoryTheory MonoidalCategory RamanujanBound GaussianFoundations.Laurent GaussianCohomology Function MvPolynomial

section
open Variety TensorProduct
variable {X Y X' Y' : Variety Qbar} {S : Blocks}

theorem coord_regular (e : Embedded X S) (i j) : (e.system i).val j ∈ nonZeroDivisors X.A := mem_nonZeroDivisors_iff_left.2 fun a z => by
  let := Algebra.compHom X.A (algebraMap ℚ Qbar); have : IsScalarTower ℚ Qbar X.A := .of_algebraMap_eq' rfl
  obtain ⟨A, _, _, x, eqs, reg, map⟩ := exists_ring (S.factor i)
  obtain ⟨ψ, h⟩ := map X.A _ (e.aeval_system i)
  let φ := e.desc (B := X.A ⊗[ℚ] A) (aeval (Sigma.uncurry (update (fun i j => (e.system i).val j ⊗ₜ 1) i (1 ⊗ₜ x ·)))) <| Blocks.ideal_le_ker fun k f m => by
    obtain rfl | n := eq_or_ne k i
    · simp only [aeval_X, Sigma.uncurry, update_self]
      exact (@map_aeval_int _ _ _ _ _ _ (_) _ _ _ (Algebra.TensorProduct.includeRight (R := ℚ) (A := X.A)) x f).symm.trans (by rw [eqs f m, map_zero])
    · simp only [aeval_X, Sigma.uncurry, update_of_ne n]
      exact (@map_aeval_int _ _ _ _ _ _ (_) _ _ _ (Algebra.TensorProduct.includeLeftRingHom (R := ℚ) (B := A)) (e.system k).val f).symm.trans (by rw [e.aeval_system k f m, map_zero])
  let ρ := Algebra.TensorProduct.productLeftAlgHom (.id Qbar X.A) ψ
  have : (ρ.comp φ).comp e.reduce = e.reduce := algHom_ext fun ⟨k, j⟩ => by obtain rfl | n := eq_or_ne k i <;> simp [φ, ρ, Sigma.uncurry, Embedded.system, *]
  obtain ⟨a, rfl⟩ := e.surjective a
  refine (AlgHom.congr_fun this a).symm.trans ((congrArg ρ (tmul_regular (x := 1) (by simp) (reg j) _ ?_)).trans (map_zero ρ))
  simpa [φ, Sigma.uncurry, Embedded.system] using congrArg φ z

theorem torsion_eq_bot (e : Embedded X S) : X.torsion X.A = ⊥ := eq_bot_iff.2 fun _ h =>
  have ⟨n, z⟩ := h (∏ i, (e.system i).val 0) (e.irr_eq ▸ Ideal.prod_mem_prod fun _ _ => Ideal.subset_span ⟨0, rfl⟩)
  (pow_mem (prod_mem fun i _ => coord_regular e i 0) n).1 _ z

theorem eq_of_coords [e : Embedded X S] {g} {a b : X.A} (ha : a ∈ X.deg g) (hb : b ∈ X.deg g) (h : ∀ v : X.Coords Qbar, v.eval a = v.eval b) : a = b := by
  have := X.homog_span (s := {c | (∃ g, c ∈ X.deg g) ∧ c * (a - b) = 0}) fun _ m => m.1
  have := (zeros_eq_empty_iff (I := .span {c | (∃ g, c ∈ X.deg g) ∧ c * (a - b) = 0})).1 <| Set.eq_empty_of_forall_notMem fun x z => by
    obtain ⟨y, l, m⟩ := x.exists_isMin_le
    obtain ⟨c, n, e⟩ := (Point.mem_isMin_iff m l (a := a - b)).1 (by_contra fun n => by simpa [h] using Point.exists_coords_ne n)
    obtain ⟨s, n, e⟩ := X.O.exists_form_smul_mem (S := ⊥) (sub_mem ha hb) n e
    exact n (z (Ideal.subset_span ⟨⟨_, s.mem⟩, e⟩))
  exact sub_eq_zero.1 ((torsion_eq_bot e).le fun c m => (this m).imp fun _ m =>
    (Ideal.span_le (I := (LinearMap.mulRight X.A (a - b)).ker)).2 (fun _ m => m.2) m)

theorem exists_coords (e : Embedded X S) (x : S.Var → Qbar) (n : ∀ i, ∃ j, x ⟨i, j⟩ ≠ 0) (z : ∀ i, ∀ f ∈ (S.factor i).eqs, aeval (x ⟨i, ·⟩) f = 0) :
    ∃ v : X.Coords Qbar, ∀ s, v.eval (e.reduce (.X s)) = x s :=
  let φ := e.desc (aeval x) (Blocks.ideal_le_ker (by simpa)); have := RingHom.ker_isPrime φ
  ⟨⟨φ, by rw [e.irr_le_iff]; simpa [φ]⟩, by simp [φ]⟩

structure Same (f : Map Y X) [f.Linear] : Prop where
  irr : X.irr.map f.ring ≤ Y.irr.radical
  ample : ∃ h, Y.Ample (f.deg h)
  forms (g) : Y.deg (f.deg g) ≤ (X.deg g).map f.alg.toLinearMap
  points (v : X.Coords Qbar) : ∃ φ : Y.A →ₐ[Qbar] Qbar, ∀ a, φ (f.ring a) = v.eval a

theorem fst_mul_snd (x y) : (X.fst Y).ring x * (X.snd Y).ring y = x ⊗ₜ y := (Algebra.TensorProduct.tmul_mul_tmul x 1 1 y).trans (by simp)

theorem same_id [X.Projective] : Same (.id X) := ⟨Map.Affine.out, X.exists_ample, fun _ a m => ⟨a, m, rfl⟩, fun v => ⟨v.eval, fun _ => rfl⟩⟩

theorem Same.prod {f : Map Y X} {g : Map Y' X'} [f.Linear] [g.Linear] (a : Same f) (b : Same g) : Same (f.prodMap g) := by
  have e (x y) : (f.prodMap g).ring (x ⊗ₜ y) = f.ring x ⊗ₜ g.ring y := fst_mul_snd ..
  refine ⟨?_, ?_, fun d c m => ?_, fun v => ?_⟩
  · change Ideal.map _ (X.irr.map (X.fst X').ring * X'.irr.map (X.snd X').ring) ≤ (Y.irr.map (Y.fst Y').ring * Y'.irr.map (Y.snd Y').ring).radical
    rw [Ideal.map_mul, Ideal.radical_mul, Ideal.map_map, Ideal.map_map, ← Map.comp_ring, ← Map.comp_ring, Map.fst_pair, Map.snd_pair, Map.comp_ring,
      Map.comp_ring, ← Ideal.map_map, ← Ideal.map_map]
    exact Ideal.mul_le_inf.trans (inf_le_inf ((Ideal.map_mono a.irr).trans (Ideal.map_radical_le _)) ((Ideal.map_mono b.irr).trans (Ideal.map_radical_le _)))
  · obtain ⟨⟨h, p⟩, k, q⟩ := And.intro a.ample b.ample
    exact ⟨(h, k), show (Y.prod Y').Ample (f.deg h + 0, 0 + g.deg k) by simpa using p.prod q⟩
  · refine prod_induction m (fun x p y q => ?_) fun _ _ => Submodule.add_mem _
    obtain ⟨x, p', rfl⟩ := a.forms d.1 (add_zero (f.deg d.1) ▸ show x ∈ Y.deg (f.deg d.1 + 0) from p)
    obtain ⟨y, q', rfl⟩ := b.forms d.2 (zero_add (g.deg d.2) ▸ show y ∈ Y'.deg (0 + g.deg d.2) from q)
    exact ⟨_, Submodule.apply_mem_map₂ _ p' q', e x y⟩
  · obtain ⟨⟨φ, p⟩, ψ, q⟩ := And.intro (a.points (v.map (X.fst X'))) (b.points (v.map (X.snd X')))
    refine ⟨Algebra.TensorProduct.productMap φ ψ, AlgHom.congr_fun (φ₁ := .comp (Algebra.TensorProduct.productMap φ ψ) (f.prodMap g).alg) (Algebra.TensorProduct.ext' fun x y => ?_)⟩
    exact (congrArg (Algebra.TensorProduct.productMap φ ψ) (e x y)).trans <| congr($(p x) * $(q y)).trans <| (map_mul v.eval ..).symm.trans (congrArg v.eval (fst_mul_snd x y))

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R]

theorem Same.inverse [Embedded X S] [Y.Projective] {f : Map Y X} [f.Linear] (s : Same f) :
    (∀ x : ClassSpace X R, ClassSpace.push f (ClassSpace.pull f x) = x) ∧ ∀ y : ClassSpace Y R, ClassSpace.pull f (ClassSpace.push f y) = y := by
  have h {Y : Variety Qbar} {f : Map Y X} [f.Linear] (s : Same f) := Spread.identifies_toCut f ⊥ (by simp) s.irr s.ample
    (fun x _ g a m z => ⟨1, x.ideal.one_notMem, Ideal.mul_mem_left _ _ (eq_of_coords m (zero_mem _) fun v => by obtain ⟨φ, h⟩ := s.points v; simp [← h a, z])⟩)
    fun x _ g b m => ⟨1, x.ideal.one_notMem, by simpa using! s.forms g m⟩
  have a := h s; have b := h (same_id (X := X)); have := a.finiteTor; have := b.finiteTor
  have e : f.toCut ⊥ (by simp) = ((Map.id X).toCut ⊥ (by simp)).comp f := Map.ext (Ideal.Quotient.ringHom_ext rfl) rfl
  have p (x : ClassSpace X R) := (ClassSpace.pull_pull _ f _).symm.trans (congrArg (ClassSpace.pull f) (b.pull_push x))
  simp only [← e] at p
  exact ⟨fun x => by rw [← b.pull_push (ClassSpace.push f _), ClassSpace.push_push, ← e, ← p, a.push_pull, b.pull_push], fun y => by rw [← p, ClassSpace.push_push, ← e, a.pull_push]⟩

end

open CartesianMonoidalCategory Super
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R) {V W X Y : Obj} {P Q : Factor}

theorem Same.tensor {f : X ⟶ Y} {g : V ⟶ W} (a : Same f.map) (b : Same g.map) : Same (f ⊗ₘ g).map := have := a.prod b; this

theorem Same.leftInverse {f : X ⟶ Y} (s : Same f.map) (d : X.dim = Y.dim) : LeftInverse (Λ.push (γ := γ) f.map) (Λ.pull f.map) ∧ LeftInverse (Λ.pull (γ := γ) f.map) (Λ.push f.map) :=
  have v (n) : X.S.volAt n = Y.S.volAt n := by simp [Blocks.volAt, Obj.vol, d]
  have ⟨a, b⟩ := s.inverse (R := R)
  ⟨fun x => ((x.lim.pull f.map).push f.map).unique x.lim fun _ => by rw [v, a, div_self (γ.volAt_ne _ _), one_smul],
    fun x => ((x.lim.push f.map).pull f.map).unique x.lim fun _ => by rw [v, div_self (γ.volAt_ne _ _), one_smul, b]⟩

theorem Same.bijective {f : X ⟶ Y} (s : Same f.map) (d : X.dim = Y.dim) : Bijective (H.pull (T := super γ) f) := by
  have h {X Y : Obj} (f : X ⟶ Y) (s : Same f.map) (d : X.dim = Y.dim) : Bijective ((super γ).pull f) :=
    have : Bijective (Λ.pull (γ := γ) f.map) := ⟨(s.leftInverse γ d).1.injective, (s.leftInverse γ d).2.surjective⟩
    (scaledCurve γ).bijective (f := f) this
  refine H.pull_bijective (h f s d) (h (lift (fst X E ≫ f) (snd ..)) ?_ (by rw [Obj.dim_tensor, d, Obj.dim_tensor]))
  simpa only [Category.comp_id, ← lift_fst_comp_snd_comp] using s.tensor (g := 𝟙 E) same_id

theorem Same.chi {f : X ⟶ Y} (s : Same f.map) (d : X.dim = Y.dim) (y : (super γ).H Y) : (H.pull f y).chi = y.chi := by
  simpa [show Λ.push (γ := γ) f.map 1 = 1 by simpa using (s.leftInverse γ d).1 1] using (chi_push_mul γ f 1 y).symm

abbrev obj (P : Factor) : Obj := ⟨P.blocks.var Qbar⟩

@[simp] theorem dim_obj : (obj P).dim = P.d := by simp [Obj.dim]

class Obj.Moving (X : Obj) : Prop where
  out (i) : X.S.moving i

instance : (obj P).Moving := ⟨fun _ => rfl⟩
instance [a : X.Moving] [b : Y.Moving] : (X ⊗ Y).Moving := ⟨Sum.rec a.out b.out⟩

abbrev Obj.Pt (X : Obj) := X.var.Coords Qbar

theorem exists_pair_pt (x : X.Pt) (y : Y.Pt) : ∃ v : (X ⊗ Y).Pt, v.map (fst X Y).map = x ∧ v.map (snd X Y).map = y := by
  open Algebra.TensorProduct in refine ⟨⟨productMap x.eval y.eval, fun h => ?_⟩, Variety.Coords.ext (productMap_left ..), Variety.Coords.ext (productMap_right ..)⟩
  obtain ⟨⟨a, p, m⟩, b, q, n⟩ := And.intro (SetLike.not_le_iff_exists.1 x.relevant) (SetLike.not_le_iff_exists.1 y.relevant)
  exact mul_ne_zero m n (h (Set.mem_of_eq_of_mem (fst_mul_snd a b).symm (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ p) (Ideal.mem_map_of_mem _ q))))

def degree (g : W ⟶ obj P) : W.var.G := g.map.deg ((obj P).e.system ()).deg
def form (g : W ⟶ obj P) (j : P.Var) : W.var.A := g.map.ring (((obj P).e.system ()).val j)
def value (g : W ⟶ obj P) (v : W.Pt) (j : P.Var) : Qbar := v.eval (form g j)

variable (f : V ⟶ W) (g : W ⟶ obj P)

theorem form_mem (j) : form g j ∈ W.var.deg (degree g) := g.map.map_mem (((obj P).e.system ()).mem j)
@[simp] theorem eval_form (v : W.Pt) (j) : v.eval (form g j) = value g v j := rfl
@[simp] theorem map_degree : f.map.deg (degree g) = degree (f ≫ g) := rfl
@[simp] theorem value_map (v : V.Pt) : value g (v.map f.map) = value (f ≫ g) v := rfl

theorem exists_value (v) : ∃ j, value g v j ≠ 0 := by
  have := RingHom.ker_isPrime (v.map g.map).eval
  exact not_forall.1 fun h => (v.map g.map).relevant ((obj P).e.irr_le_iff.2 ⟨(), h⟩)

theorem aeval_value_eq_zero (v) : ∀ f ∈ P.eqs, aeval (value g v) f = 0 := fun f m =>
  (map_aeval_int (v.map g.map).eval ((obj P).e.system ()).val f).symm.trans ((congrArg _ ((obj P).e.aeval_system () f m)).trans (map_zero _))

variable {g} in
theorem value_ext {h : W ⟶ obj P} (d : degree g = degree h) (e : ∀ v j, value g v j = value h v j) : g = h :=
  Hom.ext <| (obj P).e.hom_ext (fun j => eq_of_coords (form_mem g j.2) (d ▸ form_mem h j.2) fun v => e v j.2) fun _ => d

theorem aeval_mem {V : Variety Qbar} {ι : Type} {s : ι → V.A} {d n} (m : ∀ j, s j ∈ V.deg d) {φ : MvPolynomial ι Qbar} (h : φ.IsHomogeneous n) : aeval s φ ∈ V.deg (n • d) := by
  simpa using V.aeval_mem (zmultiplesHom _ d) (w := 1) (v := s) (p := φ) (g := n) (by simpa) fun _ m => by simp [← h m, Finsupp.weight_apply, Finsupp.sum]

theorem exists_hom [w : W.Moving] {d} (s : P.Var → W.var.A) (m : ∀ j, s j ∈ W.var.deg d) (n : ∀ v : W.Pt, ∃ j, v.eval (s j) ≠ 0)
    (z : ∀ v : W.Pt, ∀ f ∈ P.eqs, aeval (v.eval <| s ·) f = 0) : ∃ g : W ⟶ obj P, degree g = d ∧ ∀ v j, value g v j = v.eval (s j) := by
  have := W.var.homog_span (s := .range s) (Set.forall_mem_range.2 fun j => ⟨_, m j⟩)
  let t : W.var.System P.Var := ⟨d, s, m, Variety.zeros_eq_empty_iff.1 <| Set.eq_empty_of_forall_notMem fun x z =>
    have ⟨v, l, _⟩ := x.exists_coords_ne x.ideal.one_notMem; have ⟨j, n⟩ := n v
    n ((v.mem_pt (m j)).1 (l (z (Ideal.subset_span ⟨j, rfl⟩))))⟩
  have h (f) (o : f ∈ P.eqs) : aeval s f = 0 := by
    obtain ⟨k, h⟩ := P.homogeneous o
    have := aeval_mem m (h.map (algebraMap ℤ Qbar))
    rw [aeval_map_algebraMap] at this
    exact eq_of_coords this (zero_mem _) fun v => by rw [map_aeval_int, z v f o, map_zero]
  have {V : Variety Qbar} (e : Embedded V P.blocks) : ∃ g : W.var.Map V, g.Linear ∧ g.deg (e.system ()).deg = d ∧ ∀ j, g.ring ((e.system ()).val j) = s j :=
    ⟨e.lift (fun _ => t) fun _ => h, inferInstance, (e.lift_degree _ _ _).trans (by simp [t]), fun _ => (e.lift_reduce _ _ _).trans (aeval_X ..)⟩
  obtain ⟨g, _, a, b⟩ := this (obj P).e
  exact ⟨{ map := g, moderate := Variety.Map.moderate_of_moving _ w.out }, a, fun v j => congrArg v.eval (b j)⟩

theorem exists_matrix [W.Moving] {d} (s : P.Var → Q.Var → W.var.A) (m : ∀ i j, s i j ∈ W.var.deg d) (n : ∀ v : W.Pt, ∃ i j, v.eval (s i j) ≠ 0)
    (z : ∀ v : W.Pt, IsSegre P Q (v.eval <| s · ·)) : ∃ g : W ⟶ obj (segre P Q), degree g = d ∧ ∀ v i j, value g v (cell (i, j)) = v.eval (s i j) :=
  have n (v : W.Pt) : ∃ k, v.eval (s (cell.symm k).1 (cell.symm k).2) ≠ 0 := cell.surjective.exists.2 (by simpa using n v)
  (exists_hom (P := segre P Q) _ (fun _ => m ..) n fun v => (segre_equations_vanish_iff_isSegre (n v)).2 (by simpa using z v)).imp fun _ h => ⟨h.1, by simp [h.2]⟩

variable (P Q)

theorem coord_mem_irr (j) : form (𝟙 (obj P)) j ∈ (obj P).var.irr := by rw [(obj P).e.irr_eq, Fintype.prod_unique]; exact Ideal.subset_span ⟨j, rfl⟩

theorem exists_seg : ∃ g : obj P ⊗ obj Q ⟶ obj (segre P Q), degree g = degree (fst ..) + degree (snd ..) ∧
    ∀ v i j, value g v (cell (i, j)) = value (fst ..) v i * value (snd ..) v j := by
  simpa using exists_matrix (form (fst (obj P) (obj Q)) · * form (snd ..) ·) (fun i j => SetLike.mul_mem_graded (form_mem _ i) (form_mem _ j))
    (fun v => by simpa using ⟨exists_value _ v, exists_value _ v⟩) fun v => by simpa using isSegre_mul (aeval_value_eq_zero (fst ..) v) (aeval_value_eq_zero (snd ..) v)

@[irreducible] def seg : obj P ⊗ obj Q ⟶ obj (segre P Q) := (exists_seg P Q).choose

unseal seg in
@[simp] theorem degree_seg (f : W ⟶ _) : degree (f ≫ seg P Q) = degree (f ≫ fst ..) + degree (f ≫ snd ..) :=
  (congrArg f.map.deg (exists_seg P Q).choose_spec.1).trans (map_add ..)

unseal seg in
@[simp] theorem value_seg (f : W ⟶ _) (v i j) : value (f ≫ seg P Q) v (cell (i, j)) = value (f ≫ fst ..) v i * value (f ≫ snd ..) v j :=
  (exists_seg P Q).choose_spec.2 (v.map f.map) i j

variable {P} in
theorem exists_pt {x : P.Var → Qbar} (n : ∃ j, x j ≠ 0) (z : ∀ f ∈ P.eqs, aeval x f = 0) : ∃ v, value (𝟙 (obj P)) v = x :=
  (exists_coords (obj P).e (x ·.2) (fun _ => n) fun _ => z).imp fun _ h => funext fun j => h ⟨(), j⟩

variable {P} in
theorem aeval_rename_snd {V : Variety Qbar} (e : Embedded V P.blocks) (f) : aeval (e.system ()).val (rename (fun s : P.blocks.Var => (s.2 : P.Var)) f) = e.reduce f := by
  induction f using MvPolynomial.induction_on <;> simp_all [Embedded.system]

variable {P} in
theorem exists_poly {n : ℤ} {c} (m : c ∈ (obj P).var.deg (n • degree (𝟙 _))) :
    ∃ f : MvPolynomial _ Qbar, f.IsHomogeneous n.toNat ∧ (n < 0 → f = 0) ∧ aeval (form (𝟙 (obj P))) f = c := by
  have {V : Variety Qbar} (e : Embedded V P.blocks) {c} (m : c ∈ V.deg (e.degree (n • Pi.single () 1))) :
      ∃ f : MvPolynomial _ Qbar, f.IsHomogeneous n.toNat ∧ (n < 0 → f = 0) ∧ aeval (e.system ()).val f = c := by
    obtain ⟨f, h, rfl⟩ := (e.deg_eq _).le m
    have w {d} (o : f.coeff d ≠ 0) : (d.weight 1 : ℕ) = n := by simpa [Finsupp.weight_apply, Finsupp.sum] using congrFun (h o) ()
    exact ⟨rename (fun s : P.blocks.Var => (s.2 : P.Var)) f, IsHomogeneous.rename_isHomogeneous fun d o => by simp [← w o],
      fun l => by rw [eq_zero_iff (p := f) |>.2 fun d => by_contra fun o => by have := w o; omega, map_zero],
      by rw [aeval_rename_snd]; rfl⟩
  exact this (obj P).e m

theorem exists_product {A ι κ σ : Type} [CommRing A] [Algebra Qbar A] {x : ι → A} {y : κ → A} {z : σ → A} (h : ∀ i j, ∃ k, z k = x i * y j) {n f g}
    (a : IsHomogeneous (R := Qbar) f n) (b : IsHomogeneous (R := Qbar) g n) : ∃ p : MvPolynomial σ Qbar, p.IsHomogeneous n ∧ aeval z p = aeval x f * aeval y g := by
  have e {ι} (x : ι → A) : (homogeneousSubmodule ι Qbar n).map (aeval x).toLinearMap = .span Qbar (.range x) ^ n := by
    rw [← homogeneousSubmodule_one_pow, Submodule.map_pow, homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]; simp [comp_def]
  have : Submodule.span Qbar (.range x) ^ n * .span Qbar (.range y) ^ n ≤ .span Qbar (.range z) ^ n := by
    rw [← mul_pow, Submodule.span_mul_span]; gcongr; simpa [Set.mul_subset_iff]
  exact (e z).ge (this (Submodule.mul_mem_mul ((e x).le ⟨f, a, rfl⟩) ((e y).le ⟨g, b, rfl⟩)))

theorem same_seg : Same (seg P Q).map := by
  have d := degree_seg P Q (𝟙 _); have e := value_seg P Q (𝟙 _)
  simp only [Category.id_comp] at d e
  have f (i j) : form (seg P Q) (cell (i, j)) = form (fst ..) i * form (snd ..) j :=
    eq_of_coords (form_mem ..) (d ▸ SetLike.mul_mem_graded (form_mem _ i) (form_mem _ j)) (by simp [e])
  have amp (P) : (obj P).var.Ample ((obj P).e.system ()).deg := ((obj P).e.polarises (u := 1) fun _ => one_pos).ample
  replace d : degree (seg P Q) = (((obj P).e.system ()).deg, ((obj Q).e.system ()).deg) := d.trans (Prod.ext (add_zero _) (zero_add _))
  refine ⟨?_, ⟨_, (congrArg _ d).mpr ((amp P).prod (amp Q))⟩, fun g => ?_, fun v => ?_⟩
  · refine le_trans ?_ Ideal.le_radical
    rw [(obj _).e.irr_eq, Fintype.prod_unique, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.range_subset_iff]
    exact cell.surjective.forall.2 fun (i, j) => Set.mem_of_eq_of_mem (s := (obj P ⊗ obj Q).var.irr) (f i j)
      (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (coord_mem_irr P i)) (Ideal.mem_map_of_mem _ (coord_mem_irr Q j)))
  · obtain ⟨n, rfl⟩ : ∃ n : ℤ, g = n • ((obj (segre P Q)).e.system ()).deg := ⟨g (), funext fun _ => (mul_one (g ())).symm⟩
    rw [map_zsmul, ← degree, d]
    refine Submodule.map₂_le.2 fun a ha b hb => ?_
    obtain ⟨⟨a, p, z, rfl⟩, b, q, -, rfl⟩ := And.intro (exists_poly (n := n) ha) (exists_poly (n := n) hb)
    obtain l | l := lt_or_ge n 0
    · rw [z l, map_zero, LinearMap.map_zero₂]; exact Submodule.zero_mem _
    lift n to ℕ using l
    obtain ⟨c, h, e⟩ := exists_product (fun i j => ⟨_, f i j⟩) p q
    exact ⟨_, natCast_zsmul (degree (𝟙 _)) n ▸ aeval_mem (form_mem (𝟙 _)) h, (comp_aeval_apply _ (seg P Q).map.alg c).trans <| e.trans <|
      .trans congr($(comp_aeval_apply _ (fst (obj P) (obj Q)).map.alg a) * $(comp_aeval_apply _ (snd (obj P) (obj Q)).map.alg b)).symm (fst_mul_snd ..)⟩
  · have s := (segre_equations_vanish_iff_isSegre (exists_value (𝟙 _) v)).1 (aeval_value_eq_zero (𝟙 _) v)
    obtain ⟨⟨k, l⟩, n⟩ := cell.surjective.exists.1 (exists_value (𝟙 _) v)
    obtain ⟨x, p⟩ := exists_pt (x := fun i => value (𝟙 _) v (cell (i, l))) ⟨k, n⟩ (s.col l)
    obtain ⟨y, q⟩ := exists_pt (x := fun j => (value (𝟙 _) v (cell (k, l)))⁻¹ * value (𝟙 _) v (cell (k, j))) ⟨l, by simpa⟩ fun f m => aeval_mul_eq_zero_of_mem_eqs m (s.row k f m) _
    obtain ⟨w, rfl, rfl⟩ := exists_pair_pt x y
    refine ⟨w.eval, (obj _).e.surjective.forall.2 (AlgHom.congr_fun (algHom_ext (f := (w.map (seg P Q).map).eval.comp (obj _).e.reduce) (g := v.eval.comp (obj _).e.reduce) ?_))⟩
    refine Sigma.forall.2 fun _ => cell.surjective.forall.2 fun (i, j) => (e w i j).trans <| congr($p i * $q j).trans (?_ : _ = value (𝟙 _) v (cell (i, j)))
    field_simp; linear_combination -s.minor i j k l

end GaussianVarieties.Weil
