import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.FibrewiseSmoothness
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
section
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.UnipotentMonoidEngel
open Module
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {F V : Type} [Field F] [CharZero F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def SpanSubOne (S : Submonoid (Module.End F V)) : Submodule F (Module.End F V) :=
  Submodule.span F ((fun s => s - 1) '' (S : Set (Module.End F V)))

theorem gen_mem (S : Submonoid (Module.End F V)) {s} (hs : s ∈ S) : s - 1 ∈ SpanSubOne S :=
  Submodule.subset_span ⟨s, hs, rfl⟩

theorem mul_mem_augmentationSpan (S : Submonoid (Module.End F V)) : ∀ x ∈ SpanSubOne S, ∀ y ∈ SpanSubOne S, x * y ∈ SpanSubOne S := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ h1 h2 => rw [add_mul]; exact (SpanSubOne S).add_mem h1 h2
  | smul a x _ h1 => rw [smul_mul_assoc]; exact (SpanSubOne S).smul_mem a h1
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add x x' _ _ h1 h2 => rw [mul_add]; exact (SpanSubOne S).add_mem h1 h2
    | smul a x _ h1 => rw [mul_smul_comm]; exact (SpanSubOne S).smul_mem a h1
    | mem y hy =>
      obtain ⟨t, ht, rfl⟩ := hy
      have e : (s - 1) * (t - 1) = (s * t - 1) - (s - 1) - (t - 1) := by noncomm_ring
      show (s - 1) * (t - 1) ∈ SpanSubOne S
      rw [e]
      exact (SpanSubOne S).sub_mem ((SpanSubOne S).sub_mem (gen_mem S (S.mul_mem hs ht)) (gen_mem S hs)) (gen_mem S ht)

theorem trace_eq_zero_of_mem_spanJ_of_unipotent (S : Submonoid (Module.End F V)) (h : ∀ s ∈ S, IsNilpotent (s - 1)) :
    ∀ x ∈ SpanSubOne S, LinearMap.trace F V x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    exact (LinearMap.isNilpotent_trace_of_isNilpotent (h s hs)).eq_zero
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

def LieSubalgebraSpanSubOne (S : Submonoid (Module.End F V)) : LieSubalgebra F (Module.End F V) :=
  { SpanSubOne S with
    lie_mem' := fun {x y} hx hy => by
      rw [Ring.lie_def]
      exact (SpanSubOne S).sub_mem (mul_mem_augmentationSpan S _ hx _ hy) (mul_mem_augmentationSpan S _ hy _ hx) }

theorem nilp (S : Submonoid (Module.End F V)) (h : ∀ s ∈ S, IsNilpotent (s - 1)) :
    LieModule.IsNilpotent (LieSubalgebraSpanSubOne S) V := by
  have pw : ∀ x ∈ SpanSubOne S, ∀ k : ℕ, 0 < k → x ^ k ∈ SpanSubOne S := by
    intro x hx k hk
    induction k, hk using Nat.le_induction with
    | base => simpa using hx
    | succ k _ ih => rw [pow_succ]; exact mul_mem_augmentationSpan S _ ih _ hx
  have np : ∀ x : LieSubalgebraSpanSubOne S, IsNilpotent (LieModule.toEnd F (LieSubalgebraSpanSubOne S) V x) := fun x =>
    Crystallinity.KolchinFixedTorsion.nil_of_trace (x : Module.End F V) (fun k hk => trace_eq_zero_of_mem_spanJ_of_unipotent S h _ (pw _ x.2 k hk))
  exact (LieModule.isNilpotent_iff_forall' (R := F)).2 np

end EichlerShimuraIwahori.UnipotentMonoidEngel
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.FlagPreservingOperators
open Module EichlerShimuraIwahori.UnipotentMonoidEngel
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {F V : Type} [Field F] [CharZero F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def LowerCentralFlag (S : Submonoid (Module.End F V)) (i : ℕ) : Submodule F V :=
  (LieModule.lowerCentralSeries F (LieSubalgebraSpanSubOne S) V i).toSubmodule

def Pres (S : Submonoid (Module.End F V)) (y : Module.End F V) : Prop := ∀ i, ∀ v ∈ LowerCentralFlag S i, y v ∈ LowerCentralFlag S i
def Lowers (S : Submonoid (Module.End F V)) (y : Module.End F V) : Prop := ∀ i, ∀ v ∈ LowerCentralFlag S i, y v ∈ LowerCentralFlag S (i + 1)

theorem low_of_mem (S : Submonoid (Module.End F V)) {x} (hx : x ∈ SpanSubOne S) : Lowers S x := by
  intro i v hv
  have : ⁅(⟨x, hx⟩ : LieSubalgebraSpanSubOne S), v⁆ ∈ LieModule.lowerCentralSeries F (LieSubalgebraSpanSubOne S) V (i + 1) := by
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hv
  exact this

theorem conj_mem (S : Submonoid (Module.End F V)) (f : (Module.End F V)ˣ)
    (hn : ∀ s ∈ S, (f : Module.End F V) * s * ↑f⁻¹ ∈ S) : ∀ x ∈ SpanSubOne S, (f : Module.End F V) * x * ↑f⁻¹ ∈ SpanSubOne S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    have e : (f : Module.End F V) * (s - 1) * ↑f⁻¹ = f * s * ↑f⁻¹ - 1 := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e]; exact gen_mem S (hn s hs)
  | zero => simp
  | add x y _ _ h1 h2 => rw [mul_add, add_mul]; exact (SpanSubOne S).add_mem h1 h2
  | smul a x _ h1 => rw [mul_smul_comm, smul_mul_assoc]; exact (SpanSubOne S).smul_mem a h1

theorem pres_unit (S : Submonoid (Module.End F V)) (f : (Module.End F V)ˣ)
    (hn : ∀ s ∈ S, (f : Module.End F V) * s * ↑f⁻¹ ∈ S) : Pres S f := by
  intro i
  induction i with
  | zero => intro v _; simp [LowerCentralFlag]
  | succ i ih =>
    intro v hv
    have hv' : v ∈ (⁅(⊤ : LieIdeal F (LieSubalgebraSpanSubOne S)), LieModule.lowerCentralSeries F (LieSubalgebraSpanSubOne S) V i⁆).toSubmodule := by
      have := hv; simp only [LowerCentralFlag, LieModule.lowerCentralSeries_succ] at this; exact this
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hv'
    clear hv
    induction hv' using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨⟨x, -⟩, ⟨n, hn'⟩, rfl⟩ := hm
      have e : (f : Module.End F V) ((x : Module.End F V) n) =
          ((f : Module.End F V) * x * ↑f⁻¹) ((f : Module.End F V) n) := by
        simp only [Module.End.mul_apply]
        rw [← Module.End.mul_apply (↑f⁻¹ : Module.End F V), Units.inv_mul, Module.End.one_apply]
      show (f : Module.End F V) ((x : Module.End F V) n) ∈ LowerCentralFlag S (i + 1)
      rw [e]
      exact low_of_mem S (conj_mem S f hn _ x.2) i _ (ih n hn')
    | zero => simp
    | add a b _ _ h1 h2 => rw [map_add]; exact (LowerCentralFlag S (i + 1)).add_mem h1 h2
    | smul c a _ h1 => rw [map_smul]; exact (LowerCentralFlag S (i + 1)).smul_mem c h1

end EichlerShimuraIwahori.FlagPreservingOperators
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.FlagLoweringOperators
open Module Polynomial EichlerShimuraIwahori.UnipotentMonoidEngel EichlerShimuraIwahori.FlagPreservingOperators
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {F V : Type} [Field F] [CharZero F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem nil_of_low (S : Submonoid (Module.End F V)) (h : ∀ s ∈ S, IsNilpotent (s - 1)) {y : Module.End F V}
    (hy : Lowers S y) : IsNilpotent y := by
  obtain ⟨d, hd⟩ := (LieModule.isNilpotent_iff F (LieSubalgebraSpanSubOne S) V).1 (nilp S h)
  have pw : ∀ k (v : V), (y ^ k) v ∈ LowerCentralFlag S k := by
    intro k
    induction k with
    | zero => intro v; simp [LowerCentralFlag]
    | succ k ih => intro v; rw [pow_succ', Module.End.mul_apply]; exact hy k _ (ih v)
  refine ⟨d, LinearMap.ext fun v => ?_⟩
  have := pw d v
  simp only [LowerCentralFlag, hd] at this
  simpa using this

theorem low_mul (S : Submonoid (Module.End F V)) {a b : Module.End F V} (ha : Pres S a) (hb : Lowers S b) :
    Lowers S (a * b) := fun i v hv => ha (i + 1) _ (hb i v hv)

theorem low_mul' (S : Submonoid (Module.End F V)) {a b : Module.End F V} (ha : Lowers S a) (hb : Pres S b) :
    Lowers S (a * b) := fun i v hv => ha i _ (hb i v hv)

theorem det_one_add (N : Module.End F V) (hN : IsNilpotent N) : LinearMap.det (1 + N) = 1 := by
  have hc := (hN.neg).charpoly_eq_X_pow_finrank
  have e := LinearMap.eval_charpoly (-N) (1 : F)
  rw [hc] at e
  simp only [eval_pow, eval_X, one_pow, map_one, sub_neg_eq_add] at e
  exact e.symm

theorem pres_inv (S : Submonoid (Module.End F V)) (u : (Module.End F V)ˣ) (hu : Pres S u) :
    Pres S (↑u⁻¹ : Module.End F V) := by
  intro i v hv
  let r : LowerCentralFlag S i →ₗ[F] LowerCentralFlag S i := (u : Module.End F V).restrict (hu i)
  have hi : Function.Injective r := by
    intro a b hab
    have : (u : Module.End F V) a = (u : Module.End F V) b := congrArg Subtype.val hab
    have hinj : Function.Injective (u : Module.End F V) := fun x y hxy => by
      have := congrArg (↑u⁻¹ : Module.End F V) hxy
      simpa [← Module.End.mul_apply] using this
    exact Subtype.ext (hinj this)
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hi) ⟨v, hv⟩
  have e : (u : Module.End F V) w = v := congrArg Subtype.val hw
  rw [← e, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
  exact w.2

theorem det_add_unit (S : Submonoid (Module.End F V)) (h : ∀ s ∈ S, IsNilpotent (s - 1))
    (u : (Module.End F V)ˣ) (hu : Pres S u) {D : Module.End F V} (hD : Lowers S D) :
    LinearMap.det ((u : Module.End F V) + D) = LinearMap.det (u : Module.End F V) := by
  have e : (u : Module.End F V) + D = u * (1 + ↑u⁻¹ * D) := by
    rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  rw [e, map_mul, det_one_add _ (nil_of_low S h (low_mul S (pres_inv S u hu) hD)), mul_one]

end EichlerShimuraIwahori.FlagLoweringOperators
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.CharpolyMulUnipotent
open Module Polynomial EichlerShimuraIwahori.UnipotentMonoidEngel EichlerShimuraIwahori.FlagPreservingOperators EichlerShimuraIwahori.FlagLoweringOperators
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {F V : Type} [Field F] [CharZero F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem det_add_low (S : Submonoid (Module.End F V)) (h : ∀ s ∈ S, IsNilpotent (s - 1))
    {g D : Module.End F V} (hg : Pres S g) (hD : Lowers S D) : LinearMap.det (g + D) = LinearMap.det g := by
  by_cases hu : IsUnit g
  · obtain ⟨u, rfl⟩ := hu
    exact det_add_unit S h u hg hD
  · have h0 : LinearMap.det g = 0 := by
      by_contra hne
      exact hu ((LinearMap.isUnit_iff_isUnit_det g).2 (isUnit_iff_ne_zero.2 hne))
    rw [h0]
    by_contra hne
    obtain ⟨u, hu'⟩ := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne)
    have pu : Pres S u := by
      intro i v hv
      rw [hu', LinearMap.add_apply]
      have hle := LieModule.antitone_lowerCentralSeries F (LieSubalgebraSpanSubOne S) V (Nat.le_succ i)
      exact (LowerCentralFlag S i).add_mem (hg i v hv) (hle (hD i v hv))
    have lD : Lowers S (-D) := fun i v hv => by rw [LinearMap.neg_apply]; exact (LowerCentralFlag S (i + 1)).neg_mem (hD i v hv)
    have e := det_add_unit S h u pu lD
    rw [hu', add_neg_cancel_right, h0] at e
    exact hne e.symm

theorem charpoly_mul (S : Submonoid (Module.End F V)) (h : ∀ s ∈ S, IsNilpotent (s - 1))
    (f : (Module.End F V)ˣ) (hn : ∀ s ∈ S, (f : Module.End F V) * s * ↑f⁻¹ ∈ S) {s : Module.End F V} (hs : s ∈ S) :
    LinearMap.charpoly (s * (f : Module.End F V)) = LinearMap.charpoly (f : Module.End F V) := by
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  apply Polynomial.funext
  intro t
  rw [LinearMap.eval_charpoly, LinearMap.eval_charpoly]
  have e : algebraMap F (Module.End F V) t - s * f =
      (algebraMap F (Module.End F V) t - f) + (-((s - 1) * f)) := by
    rw [sub_mul, one_mul]; abel
  rw [e]
  refine det_add_low S h ?_ ?_
  · intro i v hv
    rw [LinearMap.sub_apply, Module.algebraMap_end_apply]
    exact (LowerCentralFlag S i).sub_mem ((LowerCentralFlag S i).smul_mem t hv) (pres_unit S f hn i v hv)
  · intro i v hv
    rw [LinearMap.neg_apply]
    exact (LowerCentralFlag S (i + 1)).neg_mem (low_mul' S (low_of_mem S (gen_mem S hs)) (pres_unit S f hn) i v hv)

section mat
variable {m : ℕ}
theorem charpoly_toLin_eq (M : Matrix (Fin m) (Fin m) F) : LinearMap.charpoly (Matrix.toLin' M) = M.charpoly := by
  rw [← LinearMap.charpoly_toMatrix (Matrix.toLin' M) (Pi.basisFun F (Fin m)), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

theorem charpoly_mul_mat (S : Submonoid (Matrix (Fin m) (Fin m) F)) (h : ∀ s ∈ S, IsNilpotent (s - 1))
    (f : (Matrix (Fin m) (Fin m) F)ˣ) (hn : ∀ s ∈ S, (f : Matrix (Fin m) (Fin m) F) * s * (↑(f⁻¹) : Matrix (Fin m) (Fin m) F) ∈ S)
    {s : Matrix (Fin m) (Fin m) F} (hs : s ∈ S) : (s * (f : Matrix (Fin m) (Fin m) F)).charpoly =
      (f : Matrix (Fin m) (Fin m) F).charpoly := by
  let E : Matrix (Fin m) (Fin m) F ≃ₐ[F] Module.End F (Fin m → F) := Matrix.toLinAlgEquiv'
  let S' : Submonoid (Module.End F (Fin m → F)) := S.map E.toRingEquiv.toMonoidHom
  have h' : ∀ s ∈ S', IsNilpotent (s - 1) := by
    rintro _ ⟨a, ha, rfl⟩
    have := (h a ha).map E.toRingEquiv.toRingHom
    simpa [map_sub, map_one] using this
  let f' := Units.map E.toRingEquiv.toMonoidHom f
  have hn' : ∀ s ∈ S', (f' : Module.End F (Fin m → F)) * s * ↑f'⁻¹ ∈ S' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨_, hn a ha, ?_⟩
    simp [f', map_mul]
  have key := charpoly_mul S' h' f' hn' (s := E s) ⟨s, hs, rfl⟩
  have e1 : E s * (f' : Module.End F (Fin m → F)) = Matrix.toLin' (s * (f : Matrix (Fin m) (Fin m) F)) := by
    simp [E, f']
    rfl
  have e2 : (f' : Module.End F (Fin m → F)) = Matrix.toLin' (f : Matrix (Fin m) (Fin m) F) := by
    simp [E, f']
    rfl
  rw [e1, e2, charpoly_toLin_eq, charpoly_toLin_eq] at key
  exact key
end mat

end EichlerShimuraIwahori.CharpolyMulUnipotent
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.InertiaMonoidCharpoly
variable {k : Fld} {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem gen_mul (r : Rep m (Ol p)) (hr : IsHom (Gal k) r) {a b : G} (ha : a ∈ Gal k) (hb : b ∈ Gal k) :
    gen r (a * b) = gen r a * gen r b := by
  simp only [gen]; rw [hr a ha b hb, map_mul]

theorem gen_one (r : Rep m (Ol p)) (hr : IsHom (Gal k) r) : gen r 1 = 1 := by
  have h := gen_mul r hr (one_mem (Gal k)) (one_mem (Gal k))
  rw [mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem gen_inv (r : Rep m (Ol p)) (hr : IsHom (Gal k) r) {a : G} (ha : a ∈ Gal k) :
    gen r a⁻¹ = (gen r a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← gen_mul r hr ((Gal k).inv_mem ha) ha, inv_mul_cancel, gen_one r hr]

def InMon (k : Fld) (P : Ideal Zb) (r : Rep m (Ol p)) (hr : IsHom (Gal k) r) :
    Submonoid (Matrix (Fin m) (Fin m) (Ql p)) where
  carrier := {M | ∃ s ∈ Ine P ⊓ Gal k, M = (gen r s).val}
  one_mem' := ⟨1, one_mem _, by rw [gen_one r hr]; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem ha hb, by rw [gen_mul r hr ha.2 hb.2]; rfl⟩

theorem charpoly_inertia_mul_eq {P : Ideal Zb} (r : Rep m (Ol p)) (hr : IsHom (Gal k) r)
    (hu : ∀ s ∈ Ine P ⊓ Gal k, IsNilpotent ((gen r s).val - 1)) {g t : G} (hg : g ∈ Dec P ⊓ Gal k)
    (ht : t ∈ Ine P ⊓ Gal k) : (gen r (t * g)).val.charpoly = (gen r g).val.charpoly := by
  have h : ∀ s ∈ InMon k P r hr, IsNilpotent (s - 1) := by
    rintro _ ⟨a, ha, rfl⟩; exact hu a ha
  have hn : ∀ s ∈ InMon k P r hr, ((gen r g : GL (Fin m) (Ql p)) : Matrix (Fin m) (Fin m) (Ql p)) * s *
      (↑((gen r g)⁻¹) : Matrix (Fin m) (Fin m) (Ql p)) ∈ InMon k P r hr := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨g * a * g⁻¹, ⟨LocalLiftingRing.B.conj_mem_inertia₅ hg.1 ha.1, (Gal k).mul_mem ((Gal k).mul_mem hg.2 ha.2) ((Gal k).inv_mem hg.2)⟩, ?_⟩
    rw [gen_mul r hr ((Gal k).mul_mem hg.2 ha.2) ((Gal k).inv_mem hg.2), gen_mul r hr hg.2 ha.2, gen_inv r hr hg.2]
    simp only [Units.val_mul]
  have key := EichlerShimuraIwahori.CharpolyMulUnipotent.charpoly_mul_mat (InMon k P r hr) h (gen r g) hn (s := (gen r t).val) ⟨t, ht, rfl⟩
  rw [gen_mul r hr ht.2 hg.2, Units.val_mul]
  exact key

end EichlerShimuraIwahori.InertiaMonoidCharpoly
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace EichlerShimuraIwahori.HeckeFiniteInfinite
open UnitarySimilitudeShimura
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {C : AdConj k} {l : ℕ} [Fact l.Prime] {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {V : Type} [AddCommGroup V] [Module ℚ_[l] V]

theorem hecke_apply_eq_sum (ρ : UnitarySimilitudeGroupType B C →* Module.End ℚ_[l] V) (φ : UnitarySimilitudeGroupType B C → ℤ) (F : Finset (UnitarySimilitudeGroupType B C ⧸ K))
    (hF : ∀ δ : UnitarySimilitudeGroupType B C ⧸ K, φ δ.out ≠ 0 → δ ∈ F) (x : V) : hk K ρ φ x = ∑ δ ∈ F, φ δ.out • ρ δ.out x := by
  unfold hk
  rw [finsum_eq_sum_of_support_subset _ (s := F) ?_, LinearMap.sum_apply]
  · rfl
  · intro δ hδ
    rw [Function.mem_support] at hδ
    exact hF δ fun h0 => hδ (by rw [h0, zero_smul])

theorem hecke_eq_zero_of_infinite_support [Nontrivial V] (ρ : UnitarySimilitudeGroupType B C →* Module.End ℚ_[l] V) (φ : UnitarySimilitudeGroupType B C → ℤ)
    (hinf : {δ : UnitarySimilitudeGroupType B C ⧸ K | φ δ.out ≠ 0}.Infinite) : hk K ρ φ = 0 := by
  unfold hk
  refine finsum_of_infinite_support (hinf.mono fun δ hδ => ?_)
  rw [Function.mem_support]
  intro h0
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have e := LinearMap.congr_fun h0 (ρ δ.out⁻¹ x)
  rw [LinearMap.smul_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
    LinearMap.zero_apply, ← Int.cast_smul_eq_zsmul ℚ_[l], smul_eq_zero] at e
  rcases e with e | e
  · exact hδ (by exact_mod_cast e)
  · exact hx e
end EichlerShimuraIwahori.HeckeFiniteInfinite
end
end
