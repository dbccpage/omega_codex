import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.InverseImage
import Gln.GaussianModel.Ramanujan.Module.Defs
import Gln.GaussianModel.Ramanujan.Lifting.NineLemma

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Limits Variety Axes Slicing Real Pretriangulated
open scoped ModuleCat.Algebra

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {s : Scale r}

section
variable {R : Type} [Ring R] [BigLength R] {E F K : 𝔸.Large R} {v w : ℤ → ℝ}

variable (s) in
def PureOn (E : 𝔸.Large R) (w : ℤ → ℝ) : Prop := ∀ n ∈ Finset.Icc s.b₀ s.b₁, ∀ j, E.hl (n • 𝔸.h) j ≤ if j = 0 then .ofReal (w n) else 0

theorem PureOn.between [NeZero r] {S : Stability (𝔸.Mod R)} (std : Standard s S) {E : 𝔸.Mod R} (h : PureOn s E.obj w) : S.Between (-(π / 4)) (π / 4) E := by
  have z {J : Set ℤ} (n : 0 ∉ J) : E.obj.hsum s J = 0 :=
    Finset.sum_eq_zero fun a m => ENNReal.tsum_eq_zero.2 fun j => by simpa [ne_of_mem_of_not_mem j.2 n] using h a m j
  have := s.le
  have := two_le_pi
  exact Between.mono (a := -s.ε) (b := s.ε) ⟨isZero_lo.1 (S.isZero_of_mass (by simpa [z] using std.mass_lo_le E)),
    isZero_hi.1 (S.isZero_of_mass (by simpa [z] using std.mass_hi_le E))⟩

theorem PureOn.cone (h : PureOn s E v) (h' : PureOn s F w) {f : E ⟶ F} {g : F ⟶ K} (t : IsTri f g) (pos : ∀ n, 0 ≤ v n)
    (le : ∀ n ∈ Finset.Icc s.b₀ s.b₁, .ofReal (v n) ≤ Large.hrank f (n • 𝔸.h) 0) : PureOn s K fun n => w n - v n := fun n m j => by
  have a := Large.cohomologyLength_eq_hrank_add t (n • 𝔸.h) j ▸ h' n m j
  obtain ⟨δ, t⟩ := t
  replace t := rot_of_distTriang _ t
  have b := Large.cohomologyLength_eq_hrank_add (show IsTri δ (-f⟦(1 : ℤ)⟧') from isTri_of_mem (rot_of_distTriang _ t)) (n • 𝔸.h) j
  rw [Large.cohomologyLength_shift₂, Large.hrank_neg, Large.hrank_shift] at b
  replace b := b ▸ h n m (j + 1)
  have z : Large.hrank δ (n • 𝔸.h) j = 0 := by
    split_ifs at b with e
    · grw [e, ← le n m] at b; simpa using ENNReal.le_sub_of_add_le_right (by simp) b
    · exact le_bot_iff.1 (le_self_add.trans b)
  rw [Large.cohomologyLength_eq_hrank_add (show IsTri g δ from isTri_of_mem t), z, add_zero]
  split_ifs at a ⊢ with e
  · subst e; grw [← le n m] at a; rw [ENNReal.ofReal_sub _ (pos n)]; exact ENNReal.le_sub_of_add_le_left (by simp) a
  · exact le_add_self.trans a

end

variable {k : Type} [Field k] {C : LenCat k} {W : Enlargement C} {M : GrMod 𝒜 C}

theorem cohomologyLength_regular {a} (h : 𝔸.Good (M.map W.F) a) (j) : ((𝔸.of W.R).obj (M.map W.F)).hl a j = if j = 0 then .ofReal (len (M.obj a)) else 0 := by
  rw [Large.cohomologyLength_of_good₂ h, W.elen_obj]

theorem isFin_regular (h : ∀ n : ℕ, 𝔸.Good (M.map W.F) (n • 𝔸.h)) : isFin _ ((𝔸.of W.R).obj (M.map W.F)) := by
  rw [isFin, Large.esize_eq 0 fun j l n _ => by rw [cohomologyLength_regular (h n), ite_eq_right (by simpa using l)]]
  simp only [cohomologyLength_regular (h _)]; simp

variable {G₀ B₀ σ₀ : Type} [AddCommGroup G₀] [DecidableEq G₀] [Ring B₀] [SetLike σ₀ B₀] [AddSubgroupClass σ₀ B₀] {𝒜₀ : G₀ → σ₀} [GradedRing 𝒜₀]
  {𝔸₀ : Axes 𝒜₀ r} {X : Variety k} [Algebra X.A B] {β : 𝔸.Base X} {T : X.Params} {φ : Hom 𝔸 𝔸₀} {P : ObjectProperty (GrMod 𝒜 C)}

variable (𝔸 W T P) in
structure RegularTorsion : Prop where
  good : ∀ {M}, P M → ∀ n : ℕ, 𝔸.Good (M.map W.F) (n • 𝔸.h)
  nil : ∀ {M}, P M → ∀ v, ∃ d : ℕ, ∀ a b, M.act a b (algebraMap X.A B (T.eqn v) ^ d) = 0

namespace RegularTorsion
variable (h : RegularTorsion 𝔸 W T P) (β)
include h

theorem exists_pow (p : P M) (v) : ∃ d : ℕ, mulBy (toCentre B (T.eqn v) ^ d) (d • β.deg (T.deg (T.block v))) ((𝔸.of W.R).obj (M.map W.F)) = 0 :=
  (h.nil p v).imp fun d z => by
    rw [← cancel_mono ((𝔸.twistOf W.R _).hom.app _), mulBy, toTwist_of, zero_comp]
    exact ((𝔸.of W.R).congr_map (g := 0) (GrMod.hom_ext fun a => (W.F.congr_map (z ..)).trans (W.F.map_zero ..))).trans (Functor.map_zero ..)

abbrev toChart : P.FullSubcategory ⥤ Chart W.R β T :=
  (chart W.R β T).lift ((isFin _).lift (P.ι ⋙ GrMod.mapCoefficientsFunctor 𝒜 W.F ⋙ 𝔸.of W.R) fun M => isFin_regular (h.good M.property)) fun M => isIso_lead β T fun v =>
    let ⟨d, z⟩ := h.exists_pow β M.property v; ⟨d, _, 0, SetLike.pow_mem_graded d (β.mem (T.eqn_mem v)), comp_zero.trans z.symm⟩

theorem linear : (h.toChart β).Linear k :=
  have : (GrMod.mapCoefficientsFunctor 𝒜 W.F).Linear k := ⟨fun _ _ => GrMod.hom_ext fun _ => W.F.map_smul ..⟩
  have : (HomologicalComplex.single (GrMod 𝒜 (ModuleCat W.R)) (.up ℤ) 0).Linear k :=
    ⟨fun _ _ => HomologicalComplex.from_single_hom_ext (by simp [HomologicalComplex.single_map_f_self])⟩
  ⟨fun f c => by ext; exact (GrMod.mapCoefficientsFunctor 𝒜 W.F ⋙ 𝔸.of W.R).map_smul c f.hom⟩

variable [NeZero r] {S : Stability (𝔸.Mod W.R)} (std : Standard s S) (start : s.b₀ = 0)
include std start

theorem exists_functor (cut : ∀ θ E, chart W.R β T E → chart W.R β T (S.lo θ E)) (H : Reduction W.R T φ) {S₀ : Stability (𝔸₀.Mod W.R)} (std₀ : Standard s S₀)
    {α₀ : 𝔸₀.Mod W.R → ℝ} (add : TriAdditive α₀) {c : ℝ} (pos : 0 ≤ c) (le : ∀ E, |α₀ E| ≤ c * ‖E‖) :
    ∃ (D : LenCat k) (Φ : P.FullSubcategory ⥤ D), Φ.Additive ∧
      (∀ M (E : 𝔸₀.Mod W.R), ((φ.push W.R).obj E.obj ≅ (𝔸.of W.R).obj (M.obj.map W.F)) →
        len (Φ.obj M) = ∑ n : Fin (r + 1), 4 * c * s.C * (s.coef n).re * len (M.obj.obj (n.1 • 𝔸.h)) + α₀ E) ∧
      ∀ m {Y : ℕ → P.FullSubcategory} (d : ∀ j, Y j ⟶ Y (j + 1)), (∀ j, d j ≫ d (j + 1) = 0) →
        (∀ n ∈ Finset.Icc 0 s.b₁, Lift.Resolves m (X := fun j => (Y j).obj.obj (n • 𝔸.h)) fun j => (d j).hom.app _) →
        Lift.Resolves m (X := fun j => Φ.obj (Y j)) fun j => Φ.map (d j) := by
  have := s.one_le_C
  have good (M : P.FullSubcategory) {n} (m : n ∈ Finset.Icc s.b₀ s.b₁) : 𝔸.Good (M.obj.map W.F) (n • 𝔸.h) := by
    lift n to ℕ using start ▸ (Finset.mem_Icc.1 m).1
    rw [natCast_zsmul]; exact h.good M.property n
  let J := h.toChart β
  let Sec := Sector (param W.R β T) (subStability S cut)
  have pure M : PureOn s (J.obj M).obj.obj fun n => len (M.obj.obj (n • 𝔸.h)) := fun n m j => (cohomologyLength_regular (good M m) j).le
  have sec {K : Chart W.R β T} {w} (n : Nilp (param W.R β T) K) (p : PureOn s K.obj.obj w) : Sec K := ⟨n, (p.between std).1, (p.between std).2⟩
  have sector M : Sec (J.obj M) := sec (fun v => (h.exists_pow β M.property v).imp fun _ => param_pow) (pure M)
  obtain ⟨L, fibre⟩ := H.exists_isFibre β
  obtain ⟨α, add, le, eq⟩ := fibre.exists_extension (σ := subStability S cut) (σ₀ := S₀) (ε := s.ε)
    ⟨(std₀.turns_push φ std).1, (std₀.turns_push φ std).2⟩ ⟨s.pos.le, by linarith [s.le, two_le_pi]⟩
    (fun E => (std.Z_eq ⟨(φ.push W.R).obj E.obj, _⟩).trans (.trans (by simp [Large.chi, φ.deg_h]) (std₀.Z_eq E).symm)) add (c := c * s.C) (by positivity)
    (fun E => by
      grw [le, mass_subStability, mul_assoc, ← std.norm_le]
      exact congr(c * ENNReal.toReal $(φ.esize_push _ E.obj)).ge) (-(π / 4))
  have : J.Linear k := h.linear β
  have : J.Additive := ⟨fun {_ _ f g} => by ext; exact (GrMod.mapCoefficientsFunctor 𝒜 W.F ⋙ 𝔸.of W.R).map_add (f := f.hom) (g := g.hom)⟩
  obtain ⟨D, Φ, _, -, ln, mono, exact⟩ := exists_phi (by positivity) k J sector α add le
  refine ⟨D, Φ, ‹_›, fun M E i => ?_, fun m Y d dd res => ?_⟩
  · have (n : ℕ) : (J.obj M).obj.obj.chi (n • 𝔸.h) = len (M.obj.obj (n • 𝔸.h)) := by
      have e : ∀ j, (J.obj M).obj.obj.hl _ j = _ := cohomologyLength_regular (h.good M.property n)
      simp only [Large.chi, e]
      rw [finsum_eq_single _ 0 (by simp +contextual)]; simp
    rw [ln, eq (sector M).heart.obj E (ObjectProperty.isoMk _ (ObjectProperty.isoMk _ i)), show (subStability S cut).Z _ = _ from std.Z_eq _]
    simp only [this, Complex.re_sum, Complex.re_mul_ofReal, Finset.mul_sum]
    congr! 2; ring
  have cancel {K₀ K K₁ K'} {i : K₀ ⟶ K} {p : K ⟶ K₁} (t : IsTri i p) (k : Sec K₀) (k' : (subStability S cut).above (-(π / 4)) K') {u : K₁ ⟶ K'}
    (z : p ≫ u = 0) : u = 0 := t.cancel_right ((k.between.below.shift (θ := -(π / 4)) 1).perp k') (z.trans comp_zero.symm)
  have next {M N} (f : M ⟶ N) {K} {p : _ ⟶ K} {i} (e : p ≫ i = J.map f) (k : Sec K) (w : PureOn s K.obj.obj fun n => rank (f.hom.app (n • 𝔸.h))) :
      ∃ (K' : _) (q : _ ⟶ K'), IsTri i q ∧ Sec K' ∧ PureOn s K'.obj.obj fun n => len (N.obj.obj (n • 𝔸.h)) - rank (f.hom.app (n • 𝔸.h)) := by
    obtain ⟨K', q, t⟩ := IsTri.cone i
    have w' := w.cone (pure N) (t.map (Chart.ι W.R β T)) (fun _ => rank_nonneg _) fun n m => by
      have := (good_iff.1 (good M m)).1
      have := (good_iff.1 (good N m)).1
      exact ((W.erank_map _).symm.trans ((Large.hrank_of_map_eq_imageLength (𝔸 := 𝔸) ((GrMod.mapCoefficientsFunctor 𝒜 W.F).map f.hom) _).symm.trans
        congr(Large.hrank ($e.symm).hom.hom _ 0))).trans_le (Large.hrank_comp_le_right p.hom.hom ..)
    exact ⟨K', q, t, sec (fun v => ((sector N).nilp v).imp fun _ z => cancel t k (w'.between std).1 (by rw [CatCenter.naturality, z, zero_comp])) w', w'⟩
  rw [← start] at res
  have first : PureOn s (J.obj (Y 0)).obj.obj fun n => rank ((d 0).hom.app (n • 𝔸.h)) := fun n m => by
    have := (res n m).1
    simpa only [rank_of_mono] using pure (Y 0) n m
  let Stage j := ∃ (K₀ K₁ : _) (i : K₀ ⟶ _) (p : _ ⟶ K₁) (i' : _), IsTri i p ∧ p ≫ i' = J.map (d j) ∧ Sec K₀ ∧ Sec K₁ ∧
    PureOn s K₁.obj.obj fun n => rank ((d j).hom.app (n • 𝔸.h))
  have step {j} (l : j < m) : Stage j → Stage (j + 1) ∧ Lift.Exact (Φ.map (d j)) (Φ.map (d (j + 1))) := by
    rintro ⟨K₀, K₁, i₁, p₁, i₂, t₁, e, k₀, k₁, w⟩
    obtain ⟨K₂, p₂, t₂, k₂, w⟩ := next _ e k₁ w
    obtain ⟨i₃, e'⟩ := t₂.desc (J.map (d (j + 1))) (cancel t₁ k₀ (sector _).between.1 (by rw [← Category.assoc, e, ← J.map_comp, dd, J.map_zero]))
    replace w : PureOn s K₂.obj.obj fun n => rank ((d (j + 1)).hom.app (n • 𝔸.h)) := fun n m => by
      simpa only [len_of_exact ((res n m).2 j l).2, add_sub_cancel_left] using w n m
    obtain ⟨K₃, p₃, t₃, k₃, -⟩ := next _ e' k₂ w
    exact ⟨⟨_, _, _, _, _, t₂, e', k₁, k₂, w⟩, _, exact (.mk _ _ (dd j)) _ _ _ _ _ _ e e' t₁ t₂ t₃ k₀ k₁ k₂ k₃⟩
  obtain ⟨_, q, t, k, -⟩ := next _ (Category.id_comp _) (sector _) first
  refine ⟨mono _ q t k, fun j l => (step l ?_).2⟩
  induction j with
  | succ j ih => exact (step (by omega) (ih (by omega))).1
  | zero =>
    obtain ⟨O, z⟩ := HasZeroObject.zero (C := Chart W.R β T)
    exact ⟨O, _, _, _, _, .zero_id z _, Category.id_comp _, ⟨fun _ => ⟨0, z.eq_of_src ..⟩, .zero z⟩, sector _, first⟩

end RegularTorsion
end RamanujanBound.Pairing
