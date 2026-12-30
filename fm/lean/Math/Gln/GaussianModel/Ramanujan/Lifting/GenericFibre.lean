import Gln.GaussianModel.Ramanujan.Lifting.Defs
import Gln.GaussianModel.Ramanujan.Sheaf.FormalSections
import Gln.GaussianModel.Ramanujan.Sheaf.RayOfDegrees
import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GenericFibre
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Defs

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Variety TensorProduct Function Bundles GrMod
open scoped PowerSeries LaurentSeries

section
variable {k k' : Type} [CommRing k] [CommRing k'] {P : Variety k} {Y : Variety k'} (f : Map Y P)

theorem flatOn_of_fractions [af : f.Affine] (frac : ∀ y m, ∃ (u : P.Form) (s : P.A), u.val ∉ (f.pt y).ideal ∧ f.ring s = f.ring u.val * m)
    (ker : ∀ y s, f.ring s = 0 → ∃ u : P.Form, u.val ∉ (f.pt y).ideal ∧ u.val * s = 0) {M : P.Mod} {N : Y.Mod} {r : M →ₛₗ[f.ring] N}
    (bij : Bijective r) {Z : Set P.Point} (flat : Y.FlatOn {y | ∃ x ∈ Z, f.pt y ≤ x} N) : P.FlatOn Z M := by
  refine fun x hx => flatAt_iff.1 (flatAt_of_rel fun n a m rel => ?_)
  let T : Submodule Y.A (Fin n → N) := .span Y.A {v | ∃ (b : Fin n → P.A) (y : N), ∑ i, a i * b i = 0 ∧ (fun i => f.ring (b i) • y) = v}
  have back {v} (h : v ∈ T) (t : Y.A) : ∃ w ∈ trivialRel M fun _ : Unit => a, r ∘ w = t • v := by
    induction h using Submodule.span_induction generalizing t with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ _ _ u v =>
      obtain ⟨⟨u, h, e⟩, v, h', e'⟩ := And.intro (u t) (v t)
      exact ⟨_, add_mem h h', by rw [smul_add, ← e, ← e']; ext; simp⟩
    | smul c _ _ h => exact mul_smul t c (_ : Fin n → N) ▸ h _
    | mem _ h =>
      obtain ⟨b, y, h, rfl⟩ := h
      obtain ⟨w, e⟩ := bij.2 (t • y)
      exact ⟨_, smul_mem_trivialRel (fun _ => h) w, funext fun i => by simp [e, smul_comm t]⟩
  by_contra! no
  obtain ⟨q, _, le, dis⟩ := Ideal.exists_le_prime_disjoint (T.comap (.toSpanSingleton Y.A _ (r ∘ m))) (x.ideal.primeCompl.map f.ring) <|
    Set.disjoint_right.2 <| by
      rintro _ ⟨t, ht, rfl⟩ h
      obtain ⟨w, h, e⟩ := back h 1
      exact no t ht (bij.1.comp_left (e.trans (by ext; simp : _ = r ∘ (t • m))) ▸ h)
  have sub : q.comap f.ring ≤ x.ideal := fun t h => by_contra fun n => Set.disjoint_left.1 dis h ⟨t, n, rfl⟩
  have ne : ¬ Y.irr ≤ q := fun l => x.relevant ((Ideal.map_le_iff_le_comap.1 (af.out.trans (‹q.IsPrime›.radical_le_iff.2 l))).trans sub)
  have out {u : P.Form} (h : u.val ∉ (f.pt (.of q ne)).ideal) : f.ring u.val ∈ q.primeCompl :=
    fun i => h ((f.mem_pt u.mem).2 ((mem_core (f.map_mem u.mem)).2 i))
  obtain ⟨t, ht, h⟩ := (flatAt_iff.2 (flat.flat_prime q ne ⟨x, hx, core_le.trans ((Ideal.comap_mono core_le).trans sub)⟩)).rel
    (a := fun (_ : Unit) i => f.ring (a i)) (m := r ∘ m) fun _ => by simpa using congrArg r rel
  suffices ∃ s ∈ q.primeCompl, s • t • (r ∘ m) ∈ T from this.elim fun s h => mul_mem h.1 ht (le (by simpa [mul_smul] using h.2))
  refine trivialRel_induction h (fun b y h => ?_) fun v w ⟨s, hs, h⟩ ⟨s', hs', h'⟩ => ⟨_, mul_mem hs hs', ?_⟩; swap
  · rw [smul_add, mul_smul, mul_smul, smul_comm]; exact add_mem (T.smul_mem _ h) (T.smul_mem _ h')
  choose u s hu e using fun i => frac (.of q ne) (b i)
  have c (i) : f.ring ((∏ j ∈ .erase .univ i, (u j).val) * s i) = (∏ j, f.ring (u j).val) * b i := by
    rw [map_mul, e, map_prod, ← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  obtain ⟨v, hv, z⟩ := ker (.of q ne) (∑ i, a i * ((∏ j ∈ .erase .univ i, (u j).val) * s i)) <| by
    simp only [map_sum, f.ring.map_mul (a _), c, mul_left_comm (f.ring (a _)), ← Finset.mul_sum, h (), mul_zero]
  refine ⟨_, mul_mem (out hv) (prod_mem (t := .univ) fun j _ => out (hu j)), Submodule.subset_span
    ⟨fun i => v.val * ((∏ j ∈ .erase .univ i, (u j).val) * s i), y, by simpa only [mul_left_comm (a _) v.val, ← Finset.mul_sum], funext fun i => ?_⟩⟩
  rw [f.ring.map_mul v.val, c, Pi.smul_apply, smul_smul, mul_assoc]

theorem exists_restrict {D : Type} [SmallCategory D] [Abelian D] (E : Y.Sheaf D) (onto : Bijective f.deg) :
    letI M : P.Sheaf D := E.restrict f.deg f.ring fun _ _ => f.map_mem
    ∃ r : M.el →ₛₗ[f.ring] E.el, Bijective r ∧ ∀ g, ∀ m ∈ M.el.deg g, r m ∈ E.el.deg (f.deg g) := by
  set M : P.Sheaf D := E.restrict f.deg f.ring fun _ _ => f.map_mem
  let r := M.desc (FreydMitchellEmbedding D) fun a => E.of (FreydMitchellEmbedding D) (f.deg a)
  have e (a m) : r (M.of _ a m) = E.of (FreydMitchellEmbedding D) (f.deg a) m := M.desc_of ..
  have part (a m) : E.part (FreydMitchellEmbedding D) (f.deg a) (r m) = M.part _ a m := by
    induction m using mod_induction with
    | add _ _ u v => simp only [map_add, u, v]
    | of b m =>
      obtain rfl | n := eq_or_ne b a
      · rw [e, M.part_of]; exact E.part_of ..
      · rw [e, M.part_of_ne _ n]; exact E.part_of_ne _ (onto.1.ne n) _
  refine ⟨⟨r, fun x m => show r _ = _ • r m from ?_⟩, ⟨fun m n (h : r m = r n) => M.part_ext (FreydMitchellEmbedding D) fun a => by rw [← part, h, part], fun m => ?_⟩, fun g m d => ?_⟩
  · induction m using mod_induction with
    | add _ _ u v => simp only [smul_add, map_add, u, v]
    | of a m =>
      induction x using P.O.induction with
      | add _ _ u v => simp only [add_smul, map_add, u, v]
      | mem g x d => rw [M.smul_of _ d rfl, e, e, restrict_act _ _ _ _ (by simpa using d)]; exact (E.smul_of _ (f.map_mem d) (map_add ..).symm _).symm
  · induction m using mod_induction with
    | add _ _ u v => exact r.range.add_mem u v
    | of a m => obtain ⟨a, rfl⟩ := onto.2 a; exact ⟨_, e a m⟩
  · obtain ⟨m, rfl⟩ := (mem_deg ..).1 d
    exact (E.mem_deg _).2 ⟨m, (e g m).symm⟩

end

variable {k 𝕂 : Type} [Field k] [Field 𝕂] [Algebra k 𝕂] {P : Variety k}

theorem exists_on_fibre {K ι : Type} [Field K] {D : LenCat K} (F : P.Family ι) (t : ι → 𝕂) (ψ : 𝕂 →+* K) (E : P.Sheaf D)
    (scalar : ∀ a b x, E.act a b (algebraMap k P.A x) = ψ (algebraMap k 𝕂 x) • E.act a b 1) (eqn : ∀ a b i, E.act a b (F.num i) = ψ (t i) • E.act a b (F.den i)) :
    ∃ N : (F.fibre t).Sheaf D, N.restrict (F.fibreMap t).deg (F.fibreMap t).ring (fun _ _ => (F.fibreMap t).map_mem) = E ∧
      ∀ a b c, N.act a b (algebraMap 𝕂 _ c) = ψ c • N.act a b 1 := by
  let m (a b) : 𝕂 ⊗[k] P.A →+ (E.obj a ⟶ E.obj b) := liftAddHom (.mk' (fun c => ψ c • E.act a b) fun _ _ => by rw [map_add, add_smul]) fun r c x => by
    simp [Algebra.smul_def, E.act_mul b x (SetLike.algebraMap_mem_graded P.deg r) (zero_add a), mul_comm _ x, scalar, smul_smul, mul_comm]
  have tmul (a b c x) : m a b (c ⊗ₜ x) = ψ c • E.act a b x := rfl
  have ind {g y} (h : y ∈ (P.extend 𝕂).deg g) (a b) : (g + a ≠ b → m a b y = 0) ∧ (g + a = b → ∀ c r, m a c (r * y) = m a b y ≫ m b c r) := by
    obtain ⟨y, rfl⟩ := h
    induction y with
    | add _ _ u v => exact ⟨fun n => by simp [u.1 n, v.1 n], fun e => by simp [mul_add, u.2 e, v.2 e]⟩
    | tmul l x =>
      refine ⟨fun n => by simp [tmul, E.act_of_ne x.2 n], fun e c r => ?_⟩
      induction r with
      | add _ _ u v => simp only [add_mul, map_add, Preadditive.comp_add, u, v]
      | tmul => rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]; simp [tmul, E.act_mul c _ x.2 e, smul_smul]
  have kill (a b) : ∀ y ∈ (F.extend 𝕂).ideal t, m a b y = 0 := fun y h => by
    obtain ⟨r, rfl⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 h
    refine (map_sum ..).trans (Finset.sum_eq_zero fun i _ => ((ind ((F.extend 𝕂).form t i).mem a _).2 rfl b _).trans ?_)
    rw [show ((F.extend 𝕂).form t i).val = 1 ⊗ₜ F.num i - (t i * 1) ⊗ₜ F.den i from rfl]; simp [tmul, eqn]
  let N : (F.fibre t).Sheaf D := {
    obj := E.obj
    act a b := QuotientAddGroup.lift ((F.extend 𝕂).ideal t).toAddSubgroup (m a b) (kill a b)
    act_of_ne := by rintro g a b _ ⟨y, h, rfl⟩; exact (ind h a b).1
    act_one a := (tmul a a 1 1).trans (by simp)
    act_mul := by rintro g a b _ c ⟨r⟩ ⟨y, h, rfl⟩ e; exact (ind h a b).2 e c r }
  refine ⟨N, ?_, fun a b c => (tmul a b c 1).trans (congrArg _ ((tmul a b 1 1).trans (by simp)).symm)⟩
  have ext {M : P.Sheaf D} (o : M.obj = E.obj) (e : HEq M.act E.act) : M = E := by cases M; cases o; cases e; rfl
  refine ext rfl (heq_of_eq (funext₂ fun a b => AddMonoidHom.ext fun x => ?_))
  induction x using P.O.induction with
  | add _ _ u v => exact (map_add ..).trans ((congrArg₂ _ u v).trans (map_add ..).symm)
  | mem g x d =>
    obtain e | n := eq_or_ne (g + a) b
    · exact (restrict_act _ _ _ N (eq_sub_of_add_eq e ▸ d)).trans ((tmul a b 1 x).trans (by rw [map_one, one_smul]; rfl))
    · exact (act_of_ne _ d n).trans (E.act_of_ne d n).symm

variable [P.Projective] [P.Integral] {B : P.Params} {a : B.τ → k⟦X⟧} {t : B.τ → 𝕂} {h : P.G} {c : ℕ} {size : P.G → ℝ} {D : LenCat k⸨X⸩}
  {E : P.Sheaf D}

open Average (family)

theorem IsLift.exists_fibre (l : IsLift B a h c size E) (ht : IsGeneric k t) (dom : (family B).Horizontal P.generic) (hh : P.Polarises h)
    (ψ : 𝕂 →+* k⸨X⸩) (const : ∀ x, ψ (algebraMap k 𝕂 x) = algebraMap k⟦X⟧ _ (.C x)) (coord : ∀ v, ψ (t v) = algebraMap k⟦X⟧ _ (a v)) :
    letI Y := (family B).fibre t; letI f := (family B).fibreMap t
    ∃ N : Y.Sheaf D, N.restrict f.deg f.ring (fun _ _ => f.map_mem) = E ∧ (∀ b b' x, N.act b b' (algebraMap 𝕂 _ x) = ψ x • N.act b b' 1) ∧
      N.IsRegular ∧ N.el.Regular h (c • h) ∧ N.el.Deep Y.dim h (-(c • h)) := by
  obtain ⟨N, rfl, lin⟩ := exists_on_fibre (family B) t ψ E (by simpa only [const] using l.scalar) fun b b' v => coord v ▸ l.eqn b b' v
  obtain ⟨r, bij, mem⟩ := exists_restrict ((family B).fibreMap t) N bijective_id
  have tight := ((family B).fibreMap t).tight_of_le (N := N.el) Map.Affine.out
  have same := tight.same injective_id r bij mem
  have := (family B).integral_fibre ht dom
  have dim := (family B).dim_pt_fibre ht ((family B).fibre t).generic ▸ Point.dim_le _
  rw [dim_generic] at dim
  have reg : N.el.Regular h (c • h) := fun n => same.good.2 (l.regular n)
  refine ⟨N, rfl, lin, isRegular_of_ray (Mod.saturated_iff.2 ((Bijective.of_comp_iff _ bij).1 ?_)) ((hh.extend 𝕂).cut _) reg, reg,
    fun i lt n => same.H_eq_bot.2 (l.deep i (by omega) n)⟩
  simpa only [comp_def, Map.mapH_toH] using (tight.bijective r bij 0).comp (Mod.saturated_iff.1 l.saturated)

theorem flatOn_of_fibre {ι : Type} [Fintype ι] {F : P.Family ι} {t : ι → 𝕂} (ht : IsGeneric k t) (dom : F.Horizontal P.generic) (hh : P.Polarises h)
    {I : Ideal P.A} (smooth : P.SmoothAlong I) {M : P.Mod} {N : (F.fibre t).Mod} {r : M →ₛₗ[(F.fibreMap t).ring] N} (bij : Bijective r) {g g' : P.G}
    (reg : N.Regular h g) (deep : N.Deep (F.fibre t).dim h g') : P.FlatOn (P.zeros I) M := by
  have := F.integral_fibre ht dom
  refine flatOn_of_fractions (F.fibreMap t) (fun y m => ?_) (fun y s z => ?_) bij fun y ⟨x, z, le⟩ => ?_
  · obtain ⟨u, s, n, e⟩ := F.exists_fraction ht m
    exact ⟨u, s, ((F.fibreMap t).mem_pt u.mem).not.2 (n y), e⟩
  · have : P.O.Homog (RingHom.ker (F.fibreMap t).ring) := P.O.homog_of_proj fun g m (z : _ = 0) =>
      (P.O.proj_comm (F.fibre t).O (F.fibreMap t).ring injective_id (fun _ _ => (F.fibreMap t).map_mem) g m).symm.trans ((congrArg _ z).trans (map_zero _))
    refine P.O.exists_form_of_deg (S := ⊥) (T := RingHom.ker (F.fibreMap t).ring) (fun _ s _ (z : _ = 0) => ?_) z
    obtain ⟨u, e⟩ := (IsLocalization.map_eq_zero_iff ((F.fibreMap t).pt y).ideal.primeCompl ((F.fibreMap t).pt y).Ring s).1 <|
      (F.bijective_localMap y ht.independent ht.exists_mul).1 (by rw [F.localMap_algebraMap, z, map_zero, map_zero])
    exact ⟨u, u.2, e⟩
  obtain ⟨y', le', max, sm⟩ := Point.exists_isMax_mem (x := y) (isOpen_smooth.preimage (F.fibreMap t).continuous_pt)
    (Point.mem_of_isOpen (X := P) isOpen_smooth (smooth x z) le)
  refine (deep.flatOn ((hh.extend 𝕂).cut _) (isClosed_zeros y'.ideal) (fun w l => ?_) reg).generise (T := {y}) (fun _ e => ⟨y', le_refl y'.ideal, e ▸ le'⟩) y rfl
  obtain rfl := max.eq_of_le l
  have : Algebra.IsSmoothAt k ((F.fibreMap t).pt y').ideal := sm
  have := RegularLocal.of_formallySmooth (R := ((F.fibreMap t).pt y').Ring) k
  exact .of_ringEquiv (F.nonempty_ringEquiv ht y').some

theorem IsLift.flatOn (l : IsLift B a h c size E) (arc : IsArc a) (dom : (family B).Horizontal P.generic) (hh : P.Polarises h) {I : Ideal P.A}
    (smooth : P.SmoothAlong I) : P.FlatOn (P.zeros I) E.el := by
  obtain ⟨𝕂, _, _, t, ψ, ht, const, coord⟩ : ∃ (𝕂 : Type) (_ : Field 𝕂) (_ : Algebra k 𝕂) (t : B.τ → 𝕂) (ψ : 𝕂 →+* k⸨X⸩), IsGeneric k t ∧
      (∀ x, ψ (algebraMap k 𝕂 x) = algebraMap k⟦X⟧ _ (.C x)) ∧ ∀ v, ψ (t v) = algebraMap k⟦X⟧ _ (a v) :=
    ⟨FractionRing (MvPolynomial B.τ k), _, _, _, IsFractionRing.lift (A := MvPolynomial B.τ k)
      (g := (algebraMap k⟦X⟧ _).comp (MvPolynomial.aeval (R := k) a).toRingHom) ((IsFractionRing.injective k⟦X⟧ k⸨X⸩).comp arc.independent), isGeneric,
      fun x => by simp [IsScalarTower.algebraMap_apply k (MvPolynomial B.τ k) (FractionRing _)], by simp⟩
  obtain ⟨N, rfl, -, -, reg, deep⟩ := l.exists_fibre ht dom hh ψ const coord
  obtain ⟨r, bij, -⟩ := exists_restrict ((family B).fibreMap t) N bijective_id
  exact flatOn_of_fibre ht dom hh smooth bij reg deep

end RamanujanBound.Lift
