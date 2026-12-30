import Gln.Results.Clauses.Motives.HomologicalMotives.ChowStatement
import Gln.Results.Clauses.Motives.Chow.DegreeZeroCorrespondences
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.TateTwists

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory TensorProduct DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.LocalGlobalCompatibility

namespace MainClauses.ArithmeticGeometry.Chow

attribute [local instance] Place.prime

attribute [local irreducible] EtaleCohomologyTheory.W gysin totalPushPull pullTotal

namespace Category

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] {X Y W : Variety k} {r s : ℤ}

variable (E X Y) in
def Fam : Type := Family E X Y

instance : AddCommGroup (Fam E X Y) := Pi.addCommGroup

instance : Module E (Fam E X Y) := @Pi.module (Place E) (fun v => X.V v →ₗ[PadicAlgCl v.ℓ] Y.V v) E _ _ fun v => Module.compHom _ v.j

variable (E) in
def gen (c : Roof X Y r) : Fam E X Y := fun v => (c.act v.h).baseChange (PadicAlgCl v.ℓ)

variable (E X Y r) in
def alg : Submodule E (Fam E X Y) := Submodule.span E (Set.range (gen E (r := r)))

theorem sum_apply (p : Roof X Y r →₀ E) (v : Place E) : (p.sum fun c a => a • gen E c) v = p.sum fun c a => v.j a • (c.act v.h).baseChange (PadicAlgCl v.ℓ) :=
  Finset.sum_apply v p.support fun c => (p c • gen E c : Fam E X Y)

theorem mem_alg {u : Fam E X Y} : u ∈ alg E X Y r ↔ Family.IsAlgebraic r u :=
  Finsupp.mem_span_range_iff_exists_finsupp.trans (exists_congr fun p =>
    ⟨fun e v => (congrFun e v).symm.trans (sum_apply p v), fun e => funext fun v => (sum_apply p v).trans (e v).symm⟩)

def comp : Fam E Y W →ₗ[E] Fam E X Y →ₗ[E] Fam E X W :=
  LinearMap.mk₂ E (fun w u v => w v ∘ₗ u v) (fun w w' u => funext fun v => LinearMap.add_comp (u v) (w' v) (w v)) (fun a w u => funext fun v => LinearMap.smul_comp (v.j a) (w v) (u v))
    (fun w u u' => funext fun v => LinearMap.comp_add (u v) (u' v) (w v)) fun a w u => funext fun v => LinearMap.comp_smul (w v) (v.j a) (u v)

theorem baseChange_sum {F K V T : Type} {I : Type*} [Field F] [CharZero F] [Field K] [Algebra F K] [CharZero E] [AddCommMonoid V] [Module F V] [AddCommMonoid T] [Module F T]
    (u : I → V →ₗ[F] T) (j : E →+* K) (p : I →₀ ℚ) :
    (p.sum fun z q => (q : F) • u z).baseChange K = (p.mapRange (Rat.cast : ℚ → E) Rat.cast_zero).sum fun c a => j a • (u c).baseChange K := by
  rw [Finsupp.sum_mapRange_index fun _ => by rw [map_zero, zero_smul]]
  refine (map_finsuppSum (LinearMap.baseChangeHom F K V T) _ _).trans (Finsupp.sum_congr fun c _ => ?_)
  rw [map_smul, LinearMap.baseChangeHom_apply, map_ratCast, ← algebraMap_smul K, map_ratCast]

theorem comp_mem [CharZero E] (roofs : Roofs) {u : Fam E X Y} (hu : u ∈ alg E X Y r) {w : Fam E Y W} (hw : w ∈ alg E Y W s) : comp w u ∈ alg E X W (r + s) := by
  refine Submodule.map₂_le.1 (show Submodule.map₂ comp (alg E Y W s) (alg E X Y r) ≤ _ from ?_) w hw u hu
  refine (Submodule.map₂_span_span _ _ _ _).trans_le (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨c', rfl⟩, _, ⟨c, rfl⟩, rfl⟩
  obtain ⟨p, e⟩ := (roofs k X Y r c).2 W s c'
  exact mem_alg.2 ⟨p.mapRange (Rat.cast : ℚ → E) Rat.cast_zero, fun v =>
    ((LinearMap.baseChange_comp (A := PadicAlgCl v.ℓ) (c.act v.h) (c'.act v.h)).symm.trans (congrArg (LinearMap.baseChange (PadicAlgCl v.ℓ)) (e v.ℓ v.h))).trans
      (baseChange_sum (fun z : Roof X W (r + s) => z.act v.h) v.j p)⟩

theorem baseChange_twist {F K V T : Type} [Field F] [Field K] [Algebra F K] [AddCommMonoid V] [Module F V] [AddCommMonoid T] [Module F T]
    {u : V →ₗ[F] T} {g : V →ₗ[F] V} {g' : T →ₗ[F] T} {c : F} {r : ℤ} (e : g' ∘ₗ u = c⁻¹ ^ r • (u ∘ₗ g)) (x : K ⊗[F] V) :
    g'.baseChange K (u.baseChange K x) = (algebraMap F K c)⁻¹ ^ r • u.baseChange K (g.baseChange K x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, e, LinearMap.baseChange_smul, LinearMap.baseChange_comp, LinearMap.smul_apply, LinearMap.comp_apply,
    ← algebraMap_smul K, map_zpow₀, map_inv₀]

section

variable {K V T : Type} [Field K] [AddCommMonoid V] [Module K V] [AddCommMonoid T] [Module K T] {g : T →ₗ[K] T} {u u' : V →ₗ[K] T} {c : K} {x y : V}

theorem twist_zero : g ((0 : V →ₗ[K] T) x) = c • (0 : V →ₗ[K] T) y := by simp

theorem twist_add (h : g (u x) = c • u y) (h' : g (u' x) = c • u' y) : g ((u + u') x) = c • (u + u') y := by simp [h, h']

theorem twist_smul (a : K) (h : g (u x) = c • u y) : g ((a • u) x) = c • (a • u) y := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h, smul_comm]

end

theorem equivariant (roofs : Roofs) {u : Fam E X Y} (hu : u ∈ alg E X Y r) (v : Place E) (g : Gal(CharactersWithLocalConditions.Qb/k)) (x : X.V v) :
    (Y.galois v.ℓ g).baseChange (PadicAlgCl v.ℓ) (u v x) = (kappa v.ℓ (g.restrictScalars ℚ))⁻¹ ^ r • u v ((X.galois v.ℓ g).baseChange (PadicAlgCl v.ℓ) x) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨c, rfl⟩ := hu
    rw [kappa, IsScalarTower.algebraMap_apply ℤ_[v.ℓ] ℚ_[v.ℓ] (PadicAlgCl v.ℓ)]
    exact baseChange_twist ((roofs k X Y r c).1 v.ℓ v.h g) x
  | zero => exact twist_zero
  | add u u' _ _ h h' => exact twist_add h h'
  | smul a u _ h => exact twist_smul (v.j a) h

theorem base_comm {F K V T : Type} [Field F] [Field K] [Algebra F K] [AddCommMonoid V] [Module F V] [AddCommMonoid T] [Module F T] {ι : V →ₗ[F] T}
    {w : T →ₗ[F] T} {u : V →ₗ[F] V} (e : w ∘ₗ ι = ι ∘ₗ u) (x : K ⊗[F] V) : w.baseChange K (ι.baseChange K x) = ι.baseChange K (u.baseChange K x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, e, LinearMap.baseChange_comp, LinearMap.comp_apply]

theorem act_incl (push : St_push) (c : Roof X X 0) (v : Place E) (i : ℕ) (x : PadicAlgCl v.ℓ ⊗[ℚ_[v.ℓ]] Projector.Cohomology X.f v.ℓ i) :
    (c.act v.h).baseChange (PadicAlgCl v.ℓ) (X.incl v i x) = X.incl v i (((correspondence c).act v.ℓ i).baseChange (PadicAlgCl v.ℓ) x) := by
  have h := base_comm (act_lof push c v.h i) x
  unfold Variety.incl
  exact h

theorem sum_incl (push : St_push) (p : Roof X X 0 →₀ E) (v : Place E) (i : ℕ) {w : X.V v →ₗ[PadicAlgCl v.ℓ] X.V v}
    (hw : w = p.sum fun c a => v.j a • (c.act v.h).baseChange (PadicAlgCl v.ℓ)) (x : PadicAlgCl v.ℓ ⊗[ℚ_[v.ℓ]] Projector.Cohomology X.f v.ℓ i) :
    w (X.incl v i x) = X.incl v i (Projector.combination (Correspondence.act v.ℓ i) (p.mapDomain correspondence) v.j x) := by
  rw [hw, Projector.combination, Finsupp.sum_mapDomain_index (fun _ => by rw [map_zero, zero_smul]) fun _ _ _ => by rw [map_add, add_smul]]
  simp only [Finsupp.sum, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, act_incl push]

theorem incl_injective (v : Place E) (i : ℕ) : Function.Injective (X.incl v i) := by
  have h := lof_injective (F := ℚ_[v.ℓ]) (PadicAlgCl v.ℓ) (H v.ℓ X.bar) i
  unfold Variety.incl
  exact h

theorem idempotent_incl (v : Place E) (i : ℕ) {w : X.V v →ₗ[PadicAlgCl v.ℓ] X.V v} {u : Projector.Operator X.f v.ℓ i} (e : ∀ x, w (X.incl v i x) = X.incl v i (u x))
    (hw : w ∘ₗ w = w) : IsIdempotentElem u := by
  refine LinearMap.ext fun x => incl_injective v i ?_
  rw [Module.End.mul_apply, ← e, ← e, ← LinearMap.comp_apply w, hw]

theorem of_places (hyper : St_hyper) {Q : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (E →+* PadicAlgCl ℓ) → Prop} (h : ∀ v : Place E, Q v.ℓ v.j) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (j) : Q ℓ j :=
  (hyper CharactersWithLocalConditions.Qb ℓ (Nat.cast_ne_zero.2 hℓ.1.ne_zero)).elim fun a => h ⟨ℓ, j, a⟩

theorem exists_of_forall [NumberField E] {Q : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (E →+* PadicAlgCl ℓ) → Prop} (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), Q ℓ j) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (j : E →+* PadicAlgCl ℓ), Q ℓ j :=
  ⟨2, inferInstance, (IsAlgClosed.lift : E →ₐ[ℚ] PadicAlgCl 2).toRingHom, h 2 _⟩

theorem exists_sum (push : St_push) (M : Motive k E) (i : ℕ) : ∃ p : Correspondence M.X.d M.X.f →₀ E,
    ∀ (v : Place E) x, M.p v (M.X.incl v i x) = M.X.incl v i (Projector.combination (Correspondence.act v.ℓ i) p v.j x) := by
  obtain ⟨p, hp⟩ := M.algebraic
  exact ⟨p.mapDomain correspondence, fun v => sum_incl push p v i (hp v)⟩

theorem idempotent_sum (hyper : St_hyper) (M : Motive k E) (i : ℕ) (p : Correspondence M.X.d M.X.f →₀ E)
    (e : ∀ (v : Place E) x, M.p v (M.X.incl v i x) = M.X.incl v i (Projector.combination (Correspondence.act v.ℓ i) p v.j x)) :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : E →+* PadicAlgCl ℓ), IsIdempotentElem (Projector.combination (Correspondence.act ℓ i) p j) :=
  of_places hyper (Q := fun ℓ _ j => IsIdempotentElem (Projector.combination (Correspondence.act ℓ i) p j)) fun v => idempotent_incl v i (e v) (M.projector v)

variable {M N P : Motive k E}

variable (M N) in
def motiveHomSubmodule : Submodule E (Fam E M.X N.X) := alg E _ _ (M.m - N.m) ⊓ LinearMap.eqLocus (comp (N.p : Fam E _ _) ∘ₗ comp.flip (M.p : Fam E _ _)) LinearMap.id

theorem mem_homs {u : Fam E M.X N.X} : u ∈ motiveHomSubmodule M N ↔ Family.IsAlgebraic (M.m - N.m) u ∧ ∀ v, N.p v ∘ₗ u v ∘ₗ M.p v = u v :=
  and_congr mem_alg funext_iff

theorem left (u : motiveHomSubmodule M N) (v : Place E) : N.p v ∘ₗ u.1 v = u.1 v := by
  rw [← (mem_homs.1 u.2).2 v, ← LinearMap.comp_assoc, N.projector]

theorem right (u : motiveHomSubmodule M N) (v : Place E) : u.1 v ∘ₗ M.p v = u.1 v := by
  rw [← (mem_homs.1 u.2).2 v, LinearMap.comp_assoc, LinearMap.comp_assoc, M.projector]

variable (M) in
def unit : motiveHomSubmodule M M := ⟨M.p, mem_homs.2 ⟨(sub_self M.m).symm ▸ M.algebraic, fun v => by rw [M.projector, M.projector]⟩⟩

variable (M) in
def proj : Fam E M.X M.X := M.p

theorem mem_homs' {u : Fam E M.X N.X} (a : u ∈ alg E M.X N.X (M.m - N.m)) (e : comp (proj N) (comp u (proj M)) = u) : u ∈ motiveHomSubmodule M N := ⟨a, e⟩

theorem left' {u : Fam E M.X N.X} (h : u ∈ motiveHomSubmodule M N) : comp (proj N) u = u := funext (left ⟨u, h⟩)

theorem right' {u : Fam E M.X N.X} (h : u ∈ motiveHomSubmodule M N) : comp u (proj M) = u := funext (right ⟨u, h⟩)

def image (q : Fam E X X) (m : ℤ) (a : q ∈ alg E X X 0) (idem : comp q q = q) : Motive k E := ⟨X, q, m, mem_alg.1 a, congrFun idem⟩

theorem split (q : Fam E M.X M.X) (hq : q ∈ motiveHomSubmodule M M) (idem : comp q q = q) :
    ∃ (N : Motive k E) (i : Fam E N.X M.X) (e : Fam E M.X N.X), i ∈ motiveHomSubmodule N M ∧ e ∈ motiveHomSubmodule M N ∧ comp e i = proj N ∧ comp i e = q := by
  have a : q ∈ alg E M.X M.X (M.m - M.m) := hq.1
  have a₀ : q ∈ alg E M.X M.X 0 := by rwa [sub_self] at a
  have l : comp (proj M) (comp q q) = q := by rw [idem, left' hq]
  have r : comp q (comp q (proj M)) = q := by rw [right' hq, idem]
  exact ⟨image q M.m a₀ idem, q, q, mem_homs' a l, mem_homs' a r, idem, idem⟩

theorem galois_comm (roofs : Roofs) (u : motiveHomSubmodule M N) (v : Place E) (g : Gal(CharactersWithLocalConditions.Qb/k)) (x : M.X.V v) : u.1 v (M.galois v g x) = N.galois v g (u.1 v x) := by
  rw [Motive.galois, Motive.galois, LinearMap.smul_apply, LinearMap.smul_apply, equivariant roofs u.2.1, smul_smul, ← zpow_add₀ (inv_ne_zero (kappa_ne_zero _)),
    add_sub_cancel, map_smul]

variable (M) in
def total (v : Place E) : Representation (PadicAlgCl v.ℓ) Gal(CharactersWithLocalConditions.Qb/k) (M.X.V v) where
  toFun := M.galois v
  map_one' := by
    show (kappa v.ℓ 1)⁻¹ ^ M.m • (M.X.galois v.ℓ 1).baseChange (PadicAlgCl v.ℓ) = 1
    rw [PureGeometricRepresentations.kappa_one, inv_one, one_zpow, one_smul, galois_one, LinearMap.baseChange_id]
    rfl
  map_mul' a b := by
    show (kappa v.ℓ (a.restrictScalars ℚ * b.restrictScalars ℚ))⁻¹ ^ M.m • (M.X.galois v.ℓ (a * b)).baseChange (PadicAlgCl v.ℓ) = (_ • _) * (_ • _)
    rw [kappa_mul, galois_mul, LinearMap.baseChange_comp, mul_inv, mul_zpow, smul_mul_smul_comm]
    rfl

variable [CharZero E] [roofs : Fact Roofs]

instance category : CategoryTheory.Category.{0} (Motive k E) where
  Hom M N := motiveHomSubmodule M N
  id := unit
  comp {M N P} u w := ⟨comp w.1 u.1, mem_homs.2 ⟨mem_alg.1 (sub_add_sub_cancel M.m N.m P.m ▸ comp_mem roofs.1 u.2.1 w.2.1), fun v => by
    show P.p v ∘ₗ (w.1 v ∘ₗ u.1 v) ∘ₗ M.p v = w.1 v ∘ₗ u.1 v
    rw [LinearMap.comp_assoc, right, ← LinearMap.comp_assoc, left]⟩⟩
  id_comp u := Subtype.ext (funext (right u))
  comp_id u := Subtype.ext (funext (left u))
  assoc _ _ _ := rfl

instance preadditive : Preadditive (Motive k E) where
  homGroup M N := (motiveHomSubmodule M N).addCommGroup
  add_comp _ _ _ u u' w := Subtype.ext (map_add (comp w.1) u.1 u'.1)
  comp_add _ _ _ u w w' := Subtype.ext (map_add (comp.flip u.1) w.1 w'.1)

instance linear : Linear E (Motive k E) where
  homModule M N := (motiveHomSubmodule M N).module
  smul_comp _ _ _ a u w := Subtype.ext (map_smul (comp w.1) a u.1)
  comp_smul _ _ _ u a w := Subtype.ext (map_smul (comp.flip u.1) a w.1)

theorem complete : IsIdempotentComplete (Motive k E) where
  idempotents_split M q hq := by
    obtain ⟨N, i, e, hi, he, one, two⟩ := split (M := M) q.1 q.2 (congrArg Subtype.val hq)
    exact ⟨N, ⟨i, hi⟩, ⟨e, he⟩, Subtype.ext one, Subtype.ext two⟩

def realisation (v : Place E) : Motive k E ⥤ Rep.{0} (PadicAlgCl v.ℓ) Gal(CharactersWithLocalConditions.Qb/k) where
  obj M := Rep.of ((total M v).subrepresentation (LinearMap.range (M.p v)) fun g _ ⟨x, e⟩ => ⟨M.galois v g x, (galois_comm roofs.1 (unit M) v g x).trans (congrArg (M.galois v g) e)⟩)
  map u := Rep.ofHom ⟨(u.1 v).restrict fun x _ => ⟨u.1 v x, LinearMap.congr_fun (left u v) x⟩, fun g => LinearMap.ext fun x => Subtype.ext (galois_comm roofs.1 u v g x.1)⟩
  map_id M := Rep.hom_injective (DFunLike.ext _ _ fun ⟨_, x, e⟩ => Subtype.ext (((congrArg (M.p v) e).symm.trans (LinearMap.congr_fun (M.projector v) x)).trans e))
  map_comp _ _ := Rep.hom_injective (DFunLike.ext _ _ fun _ => rfl)

end Category

open Category in
theorem homologicalMotiveRealisations_of (_cup : Cup) (push : St_push) (roofs : Roofs) : HomologicalMotiveRealisations := by
  intro k E _ _
  have : Fact Roofs := ⟨roofs⟩
  refine ⟨fun X Y => isAlgebraic_pull push, category, preadditive, linear, fun M N => Equiv.subtypeEquivRight fun _ => mem_homs, complete, fun _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun v => ⟨realisation v, fun M => (LinearMap.range (M.p v)).subtype,
      fun M => ⟨?_, Subtype.val_injective, Submodule.range_subtype _, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩⟩
  have := finite M.X v.ℓ
  exact Module.Finite.range (M.p v)

open Category in
theorem automorphy_of (res : Result) (hyper : St_hyper) (push : St_push) : Automorphy := by
  intro k _ E _ _ M i
  obtain ⟨p, key⟩ := exists_sum push M i
  have idem := idempotent_sum hyper M i p key
  have aut := res.2.2.2.2.2 k M.X.X M.X.f M.X.d M.X.variety E p i M.m
    (exists_of_forall (Q := fun ℓ _ j => IsIdempotentElem (Projector.combination (Correspondence.act ℓ i) p j)) @idem)
  refine ⟨fun ℓ _ => Projector.combination (Correspondence.act ℓ i) p, ?_, ?_, ?_⟩
  · exact @idem
  · exact key
  · exact aut

end MainClauses.ArithmeticGeometry.Chow
