import Gln.GaussianModel.Ramanujan.Pairing.EulerTorsionSections
import Gln.GaussianModel.Ramanujan.Pairing.TorAcyclic
import Gln.GaussianModel.Ramanujan.Descent.SupportedModules
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Families

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Limits Slicing Pretriangulated Variety Axes Descent

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (σ : Stability D) {P : ObjectProperty D} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] (cut : ∀ θ E, P E → P (σ.lo θ E))

include cut in
theorem prop_hi (θ) (E : P.FullSubcategory) : P (σ.hi θ E.obj) :=
  P.ext_of_isTriangulatedClosed₃ _ (σ.isTri θ E.obj).choose_spec (cut θ _ E.property) E.property

def subStability : Stability P.FullSubcategory where
  below θ E := σ.below θ E.obj
  above θ E := σ.above θ E.obj
  below_iff {θ A} := ⟨fun h _ k => (Perp.map_iff P.ι).1 (h.perp k), fun h => isZero_hi.1 <| (IsZero.iff_id_eq_zero _).2 <| (σ.above_hi ..).hom_ext <| by
    simpa using (Perp.map_iff P.ι).2 (h ⟨_, prop_hi σ cut θ A⟩ (σ.above_hi ..)) (σ.hiπ θ _)⟩
  above_iff {θ A} := ⟨fun h _ k => (Perp.map_iff P.ι).1 (k.perp h), fun h => isZero_lo.1 <| (IsZero.iff_id_eq_zero _).2 <| (σ.below_lo ..).hom_ext <| by
    simpa using (Perp.map_iff P.ι).2 (h ⟨_, cut θ _ A.property⟩ (σ.below_lo ..)) (σ.loι θ _)⟩
  below_mono h l := h.mono l
  below_shift_one := (below_congr ((P.ι.commShiftIso (1 : ℤ)).app _)).trans σ.below_shift_one
  exists_cut θ E := ⟨⟨_, cut θ _ E.property⟩, ⟨_, prop_hi σ cut θ E⟩, (isExt_map_iff P.ι).1 (σ.isExt ..), σ.below_lo .., σ.above_hi ..⟩
  exists_below _ := σ.exists_below _
  exists_above _ := σ.exists_above _
  Z E := σ.Z E.obj
  additive := σ.additive.comp P.ι
  sector a b l n := σ.sector a b l (mt (IsZero.of_full_of_faithful_of_isZero P.ι _) n)

theorem mass_subStability (E) : (subStability σ cut).mass E = σ.mass E.obj := by
  simpa using ((subStability σ cut).mass_map (τ := σ) (F := P.ι.obj) (a := 0) (z := 1)
    (fun θ _ _ _ h => (add_zero θ).symm ▸ ⟨h.1.map P.ι, h.2, h.3⟩) (fun _ => (one_mul _).symm) E).symm

end

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {x y : Subring.center B} {g e : G} {E C : 𝔸.Large R}

variable (x g E) in
def mulBy : E ⟶ (𝔸.twist R g).obj E := (𝔸.toTwist R x g).app E

@[reassoc] theorem comp_mulBy (f : E ⟶ C) : f ≫ mulBy x g C = mulBy x g E ≫ (𝔸.twist R g).map f := (𝔸.toTwist R x g).naturality f

theorem mulBy_mul (h : x.1 ∈ 𝒜 g) {c} (w : e + g = c) :
    mulBy (x * y) c E = mulBy x g E ≫ (𝔸.twist R g).map (mulBy y e E) ≫ (𝔸.twistAdd R e g c w).hom.app E := by
  simp only [mulBy]; rw [twist_map_toTwist, toTwist_comp]; exact h

theorem mulBy_twist : mulBy x g ((𝔸.twist R g).obj E) = (𝔸.twist R g).map (mulBy x g E) := by
  rw [← cancel_mono ((𝔸.twistAdd R g g _ rfl).hom.app E), mulBy, mulBy, twist_map_toTwist, toTwist_twist]

theorem mulBy_shift (n : ℤ) : mulBy x g (E⟦n⟧) = (mulBy x g E)⟦n⟧' ≫ ((𝔸.twist R g).commShiftIso n).inv.app E := by
  simpa [mulBy] using NatTrans.app_shift (𝔸.toTwist R x g) n E

theorem off_cone (hy : y.1 ∈ 𝒜 e) {u} (h : mulBy x g E ≫ u = mulBy y e E) {p : _ ⟶ C} (t : IsTri (mulBy x g E) p) : Off y C := by
  have : mulBy y e _ = u ≫ (𝔸.twist R e).map (mulBy x g E) := by
    have w := comp_mulBy_assoc (x := x) (g := g) u ((𝔸.twistAdd R e g _ (add_comm e g)).hom.app E)
    rw [mulBy_twist, ← Functor.map_comp_assoc, h, mulBy, mulBy, twist_map_toTwist, toTwist_twist] at w
    rw [← cancel_mono ((𝔸.twistAdd R g e _ rfl).hom.app E), Category.assoc, mulBy, mulBy, twist_map_toTwist, toTwist_twist, w]
  have z : p ≫ mulBy y e C = 0 := by rw [comp_mulBy, this, Category.assoc, ← Functor.map_comp, t.zero]; simp
  obtain ⟨δ, t⟩ := t
  obtain ⟨w, z⟩ := (show IsTri p δ from isTri_of_mem (rot_of_distTriang _ t)).desc _ z
  have o : δ ≫ (mulBy x g E)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ t
  have : mulBy y e C ≫ (𝔸.twist R e).map (δ ≫ w) = 0 := by rw [Functor.map_comp, ← comp_mulBy_assoc, mulBy_shift, ← h]; simp [reassoc_of% o]
  rw [z] at this
  refine off_of_hrank (k := 2) (g := e + e) (sq y.1 ▸ SetLike.mul_mem_graded hy hy) fun n j => ?_
  rw [← mulBy, sq, mulBy_mul hy rfl, reassoc_of% this]; simp

variable {k : Type} [Field k] {P : Variety k} [Algebra P.A B] (β : 𝔸.Base P) (T : P.Params)

variable (B) in
def toCentre : P.A →+* Subring.center B := (algebraMap P.A B).codRestrict _ fun a => Subring.mem_center_iff.2 fun b => (Algebra.commutes a b).symm

include β in
theorem isZero_of_off {S : Set P.A} (mem : ∀ a ∈ S, ∃ g, a ∈ P.deg g) (free : ∀ x : P.Point, ∃ a ∈ S, a ∉ x.ideal) (h : ∀ a ∈ S, Off (toCentre B a) E) :
    IsZero E := by
  obtain ⟨K, rfl⟩ := E.exists_Q
  have := P.homog_span mem
  have le : P.irr ≤ (Ideal.span S).radical :=
    zeros_eq_empty_iff.1 (Set.eq_empty_of_forall_notMem fun x l => let ⟨a, m, n⟩ := free x; n (l (Ideal.subset_span m)))
  refine isZero_Q_iff.2 fun j i => ?_
  have key {S : Set P.A} (h : ∀ a ∈ S, faint 𝒜 R (algebraMap P.A B a * 𝔸.x i) (K.homology j)) {b : B} {n : ℕ} (m : b ^ n ∈ Ideal.span (algebraMap P.A B '' S)) :
      faint 𝒜 R (b * 𝔸.x i) (K.homology j) := by
    refine Faint.of_mem (S := (algebraMap P.A B · * 𝔸.x i) '' S) (Set.forall_mem_image.2 fun a _ b => (Algebra.commute_algebraMap_left a b).mul_left (𝔸.central i b))
      (Set.forall_mem_image.2 h) (n := n + 1) ?_
    rw [← (𝔸.central i b).eq, (𝔸.central i b).mul_pow, pow_succ, pow_succ', mul_assoc, 𝔸.central i, mul_assoc]
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)
    simpa [Set.image_image] using Submodule.apply_mem_span_image_of_mem_span (LinearMap.toSpanSingleton B B (𝔸.x i)) m
  refine Faint.of_mem (S := {𝔸.x i * 𝔸.x i}) (by simp [𝔸.central]) (forall_eq.2 ?_) (n := 2) (Ideal.subset_span (sq _))
  exact key (fun a m => key (fun a m => h a m K (.refl _) i j) (n := (le m).choose)
    (by rw [← map_pow, ← Ideal.map_span]; exact Ideal.mem_map_of_mem _ (le m).choose_spec)) (β.irr_mem i).choose_spec

abbrev lead (j : T.ι) (E : 𝔸.Large R) := mulBy (toCentre B (T.lead j)) (β.deg (T.deg j)) E

abbrev eqn (v : T.τ) (E : 𝔸.Large R) := mulBy (toCentre B (T.eqn v)) (β.deg (T.deg (T.block v))) E

theorem isIso_lead (h : ∀ v, ∃ (n : ℕ) (e : G) (u : _), algebraMap P.A B (T.eqn v) ^ n ∈ 𝒜 e ∧
    lead β T (T.block v) E ≫ u = mulBy (toCentre B (T.eqn v) ^ n) e E) (j) : IsIso (lead β T j E) := by
  obtain ⟨C, p, t⟩ := IsTri.cone (lead β T j E)
  refine t.isIso_left.2 (isZero_of_off β (S := insert (T.lead j) (T.eqn '' {v | T.block v = j})) ?_ (fun x => ?_) ?_)
  · rintro _ (rfl | ⟨v, -, rfl⟩); exacts [⟨_, T.lead_mem j⟩, ⟨_, T.eqn_mem v⟩]
  · exact (em (T.lead j ∈ x.ideal)).elim (fun m => let ⟨v, e, n⟩ := T.free x j m; ⟨_, .inr ⟨v, e, rfl⟩, n⟩) (⟨_, .inl rfl, ·⟩)
  · rintro _ (rfl | ⟨v, rfl, rfl⟩)
    · exact off_cone (β.mem (T.lead_mem j)) (Category.comp_id _) t
    · obtain ⟨n, e, u, m, h⟩ := h v
      exact (off_cone (y := _ ^ n) m h t).of_pow

variable (R) in
def chart : ObjectProperty (𝔸.Mod R) := fun E => ∀ j, IsIso (lead β T j E.obj)

theorem isIso_mulBy (i : E ≅ C) (_ : IsIso (mulBy x g E)) : IsIso (mulBy x g C) := .of_isIso_fac_left (comp_mulBy i.hom)

instance : (chart R β T).IsClosedUnderIsomorphisms := ⟨fun i h j => isIso_mulBy ((isFin _).ι.mapIso i) (h j)⟩

open ZeroObject in
instance : (chart R β T).IsTriangulated where
  exists_zero := have z := FinPart.isZero_iff.1 (isZero_zero (𝔸.Mod R)); ⟨0, isZero_zero _, fun _ => z.isIso (Functor.map_isZero _ z) _⟩
  isStableUnderShiftBy n := ⟨fun E h j => have := h j; isIso_mulBy (FinPart.shiftIso E n).symm (by rw [mulBy_shift]; infer_instance)⟩
  toIsTriangulatedClosed₂ := .mk' fun S t a b j =>
    have t := (isFin _).ι.map_distinguished S t
    isIso₂_of_isIso₁₃ (T' := (𝔸.twist R (β.deg (T.deg j))).mapTriangle.obj _)
      (Triangle.homMk _ _ (lead β T j _) (lead β T j _) (lead β T j _) (comp_mulBy _) (comp_mulBy _) (by
        generalize (isFin _).ι.mapTriangle.obj S = S
        dsimp; rw [← comp_mulBy_assoc, mulBy_shift]; simp)) t (Functor.map_distinguished _ _ t) (a j) (b j)

variable (R) in
abbrev Chart := (chart R β T).FullSubcategory

variable (R) in
abbrev Chart.ι : Chart R β T ⥤ 𝔸.Large R := (chart R β T).ι ⋙ (isFin _).ι

instance (E : Chart R β T) (j) : IsIso (lead β T j E.obj.obj) := E.property j

variable (R) in
def param (v : T.τ) : CatCenter (Chart R β T) where
  app (E : Chart R β T) := ObjectProperty.homMk (ObjectProperty.homMk (eqn β T v E.obj.obj ≫ inv (lead β T _ E.obj.obj)))
  naturality E F f := by ext; simp [← cancel_mono (lead β T (T.block v) F.obj.obj), comp_mulBy f.hom.hom]

variable {β T}

@[reassoc] theorem param_lead (v) (E : Chart R β T) : ((param R β T v).app E).hom.hom ≫ lead β T (T.block v) _ = eqn β T v E.obj.obj :=
  (IsIso.eq_comp_inv _).1 rfl

theorem param_pow {v} {E : Chart R β T} {n : ℕ} (h : mulBy (toCentre B (T.eqn v) ^ n) (n • β.deg (T.deg (T.block v))) E.obj.obj = 0) :
    (param R β T v ^ n).app E = 0 := by
  suffices ∀ f : E ⟶ E, f.hom.hom ≫ mulBy (toCentre B (T.eqn v) ^ n) (n • β.deg (T.deg (T.block v))) _ = 0 → f ≫ (param R β T v ^ n).app E = 0 by
    simpa using this (𝟙 _) (by simp [h])
  clear h
  induction n with
  | zero =>
    rw [zero_smul]
    intro f z
    simp only [pow_zero, mulBy, toTwist_eq, mul_of_one, Category.comp_id] at z
    rw [show f = 0 by ext; exact zero_of_comp_mono _ z, zero_comp]
  | succ n ih =>
    intro f z
    rw [pow_succ', CatCenter.mul_app, ← Category.assoc]
    rw [pow_succ, mulBy_mul (x := _ ^ n) (SetLike.pow_mem_graded n (β.mem (T.eqn_mem v))) (succ_nsmul' ..).symm, ← eqn, ← param_lead,
      Functor.map_comp_assoc, ← comp_mulBy_assoc] at z
    simp only [← Category.assoc] at z
    exact ih _ (zero_of_comp_mono _ (zero_of_comp_mono _ z))

theorem chart_lo {S : Stability (𝔸.Mod R)} {ε : ℝ} (small : ε ≤ Real.pi)
    (turns : ∀ j, S.Turns S.toSlicing (FinPart.map (𝔸.twist R (β.deg (T.deg j)))).obj ε) (θ E) (h : chart R β T E) : chart R β T (S.lo θ E) :=
  isIso_lead β T fun v => by
    let t : E ⟶ E := ((param R β T v).app ⟨E, h⟩).hom
    refine ⟨1, _, (𝔸.twist R _).map (S.loMap θ t).hom, by simpa using β.mem (T.eqn_mem v), ?_⟩
    rw [pow_one, ← comp_mulBy]
    refine ((FinPart.isTri_iff.1 (S.isTri θ E)).map (𝔸.twist R _)).cancel_left
      (((turns _).above (S.above_hi θ E)).upper.shift (θ := θ) (-1) (by angles) _ (S.below_lo θ E)) ?_
    have e : (S.loMap θ t).hom ≫ (S.loι θ E).hom = (S.loι θ E).hom ≫ t.hom := congr($(S.loMap_ι θ t).hom)
    rw [Category.assoc, ← comp_mulBy, ← comp_mulBy, reassoc_of% e]
    exact _ ≫= param_lead v (⟨E, h⟩ : Chart R β T)

end RamanujanBound.Pairing
