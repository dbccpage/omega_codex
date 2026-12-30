import Gln.GaussianModel.Ramanujan.Pairing.Main
import Gln.GaussianModel.Ramanujan.Descent.SupportedModules

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Function TensorProduct Pairing Descent

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {M M' : GrMod 𝒜 (ModuleCat.{0} R)} {k : Type} [Field k] {X Y : Variety k} [Algebra X.A B]

namespace Form

variable (y : Form 𝒜)

theorem away_tensor (M : GrMod 𝒜 (ModuleCat.{0} R)) (V : X.Mod) :
    (∀ z, (lin X (y.toAway M)).rTensor V z = 0 → ∃ n : ℕ, y.x ^ n • z = 0) ∧ (∀ z, ∃ (n : ℕ) (w : _), y.x ^ n • z = (lin X (y.toAway M)).rTensor V w) ∧
      ∀ (n : ℕ) (z : Tot ((y.away R).obj M) ⊗[X.A] V), y.x ^ n • z = 0 → z = 0 := by
  let Z := Subalgebra.center X.A B
  let S := Submonoid.powers (⟨y.x, y.cen.2⟩ : Z)
  let f : Tot M →ₗ[Z] Tot ((y.away R).obj M) := { Tot.map (y.toAway M) with map_smul' z := Tot.map_smul _ z.1 }
  have : IsLocalizedModule S f := by
    refine ⟨?_, fun t => ?_, fun {s t} e => ?_⟩
    · rintro ⟨_, n, rfl⟩; exact (Module.End.isUnit_iff _).2 (y.away_bij M n)
    · obtain ⟨n, m, e⟩ := y.away_surj t; exact ⟨⟨m, _, n, rfl⟩, e⟩
    · obtain ⟨n, e⟩ := y.toAway_eq_zero.1 ((f.map_sub s t).trans (sub_eq_zero.2 e))
      exact ⟨⟨_, n, rfl⟩, sub_eq_zero.1 ((smul_sub (y.x ^ n) s t).symm.trans e)⟩
  let F := AlgebraTensorModule.rTensor X.A V f
  refine ⟨fun z e => ?_, fun z => ?_, fun n z e => IsLocalizedModule.smul_injective F (⟨_, n, rfl⟩ : S) (e.trans (smul_zero (y.x ^ n)).symm)⟩
  · obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalizedModule.eq_zero_iff S F).1 e; exact ⟨n, e⟩
  · obtain ⟨⟨w, _, n, rfl⟩, e⟩ := IsLocalizedModule.surj S F z; exact ⟨n, w, e⟩

theorem acyclic_away {Z : Set X.Point} {N} (h : 𝔸.acyclic R Z N M) : 𝔸.acyclic R Z N ((y.away R).obj M) := fun U V _ u v i e s t o z hz l => by
  obtain ⟨n, w, hw⟩ := (y.away_tensor M U).2.1 z
  obtain ⟨m, hm⟩ := (y.away_tensor M V).1 (u.hom.lTensor _ w) <| by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, ← hw, lTensor_smul, hz, smul_zero]
  refine (h u v i e s t o (y.x ^ m • w) (by rwa [lTensor_smul]) l).imp fun j e => (y.away_tensor M U).2.2 (m + n) _ ?_
  rw [← mul_smul, (y.central _).pow_left, mul_smul, pow_add, mul_smul, hw]
  simpa only [rTensor_smul (lin X (y.toAway M)) (Tot.map_smul _), map_zero] using congr((lin X (y.toAway M)).rTensor U $e)

end Form

variable [BigLength R] {E : 𝔸.Large R} {K : GradedComplex 𝒜 R}

theorem faint_mul_of_nilp {u : B} (h : nilp R u M) (i) : faint 𝒜 R (u * 𝔸.x i) M :=
  Faint.of_torsion fun t => (nilp_iff.1 h t).imp fun n e => by rw [← (𝔸.central i u).eq, (𝔸.central i u).mul_pow, mul_smul, e, smul_zero]

namespace Form

variable (y : Form 𝒜)

theorem faint_away {u : B} (h : faint 𝒜 R (y.x * u) M) : faint 𝒜 R u ((y.away R).obj M) := by
  have c : faint 𝒜 R (y.x * u) (cokernel (y.toAway M)) := Faint.of_torsion fun t =>
    (nilp_iff.1 (nilp_cokernel _ y.away_surj) t).imp fun n e => by rw [(y.central u).eq, (y.central u).symm.mul_pow, mul_smul, e, smul_zero]
  have c := (faint 𝒜 R (y.x * u)).prop_X₂_of_exact (ShortComplex.exact_cokernel (y.toAway M)) h c
  refine Faint.of_maps (ι := Unit) (s := fun _ => y.x * u) (fun _ => c) (fun _ => .id) fun t z =>
    (z ()).imp fun n e => y.away_cancel n ?_
  rwa [smul_zero, ← mul_smul, ← (y.central u).mul_pow]

theorem isIso_toTwist_Q (e : (𝔸.Q R).obj K ≅ E) {x g} :
    IsIso ((𝔸.toTwist R x g).app E) ↔ IsIso ((𝔸.Q R).map (((toTwistF 𝒜 _ x g).mapHomologicalComplex _).app K)) := by
  rw [← NatTrans.isIso_app_iff_of_iso _ e, ← toTwist_Q]; exact (isIso_comp_right_iff ..).symm

theorem off_cancel (h : IsIso ((𝔸.toTwist R y.cen y.g).app E)) {s} (o : Off (y.cen * s) E) : Off s E := fun K e i j => by
  have pow (n : ℕ) : IsIso ((𝔸.toTwist R (y.cen ^ (n + 1)) ((n + 1) • y.g)).app E) := by
    induction n with
    | zero => rwa [zero_add, pow_one, one_smul]
    | succ n ih =>
      rw [pow_succ, ← 𝔸.toTwist_comp R (x := y.cen ^ (n + 1)) (h := y.pow_mem (n + 1) rfl), ← 𝔸.twist_map_toTwist R (h := (succ_nsmul' y.g (n + 1)).symm)]; infer_instance
  let f (n : ℕ) := (toTwistF 𝒜 _ (y.cen ^ (n + 1)) ((n + 1) • y.g)).app (K.homology j)
  have small n : 𝔸.negligible R (kernel (f n)) := by
    have := ((isIso_Q_iff _).1 ((isIso_toTwist_Q e).1 (pow n)) j).1
    change (𝔸.negligible R).monoModSerre (ShortComplex.homologyMap ((K.sc j).mapNatTrans (toTwistF 𝒜 _ (y.cen ^ (n + 1)) ((n + 1) • y.g)))) at this
    rwa [ShortComplex.homologyMap_mapNatTrans, MorphismProperty.cancel_left_of_respectsIso (ObjectProperty.monoModSerre _),
      MorphismProperty.cancel_right_of_respectsIso (ObjectProperty.monoModSerre _)] at this
  let ι : (∐ fun n => kernel (f n)) ⟶ K.homology j := Sigma.desc fun n => kernel.ι (f n)
  refine Faint.of_exact _ _ (Tot.map_smul ι) (Tot.map_smul (y.toAway _)) (fun t z => ?_) (faint_colimit _ fun n => faint_of_negligible (small n.as) s i)
    (y.faint_away (mul_assoc y.x .. ▸ o K e i j))
  obtain ⟨n, z⟩ := y.toAway_eq_zero.1 z
  obtain ⟨t, rfl⟩ := (exact_iff_tot _).1 (ShortComplex.exact_kernel (f n)) t <| (Tot.untwist ..).map_eq_zero_iff.1 <|
    (Tot.untwist_toTwist (x := y.cen ^ (n + 1)) (y.pow_mem _ rfl) t).trans (show y.x ^ (n + 1) • t = 0 by rw [pow_succ', mul_smul, z, smul_zero])
  exact ⟨Tot.map (Sigma.ι (fun n => kernel (f n)) n) t, by rw [← LinearMap.comp_apply, ← Tot.map_comp, Sigma.ι_comp_desc]⟩

end Form

theorem Base.isZero_of_off (β : 𝔸.Base X) (h : ∀ w : X.Point, ∃ (s : X.Form) (x : Subring.center B), algebraMap X.A B s.val = x ∧
    (s.val ∉ w.ideal ∧ Off x E ∨ s.val ∈ w.ideal ∧ IsIso ((𝔸.toTwist R x (β.deg s.deg)).app E))) : IsZero E := by
  let c : X.A →+* Subring.center B := (algebraMap X.A B).codRestrict _ fun a => Subring.mem_center_iff.2 fun b => (Algebra.commutes a b).symm
  let T := {a | Off (c a) E}
  have key {x : Subring.center B} {n : ℕ} (m : x.1 ^ n ∈ (Ideal.span T).map (algebraMap X.A B)) : Off x E := fun K e i j => by
    refine Faint.of_mem (S := (fun a => (c a).1 * 𝔸.x i) '' T) (n := n + 1) (Set.forall_mem_image.2 fun a _ => center_commute (c a * 𝔸.cen i))
      (Set.forall_mem_image.2 fun _ o => o K e i j) ?_
    rw [(center_commute x _).mul_pow, pow_succ (𝔸.x i), ← mul_assoc, ← (𝔸.central i _).pow_left, pow_succ', ← mul_assoc, mul_assoc]
    rw [Ideal.map_span] at m
    exact Ideal.mul_mem_left _ _ ((Submodule.span_le (p := .comap (LinearMap.toSpanSingleton B B (𝔸.x i)) (Ideal.span _))).2
      (Set.image_subset_iff.2 fun a o => Ideal.subset_span (Set.mem_image_of_mem (fun a => (c a).1 * 𝔸.x i) o)) m)
  have rad {a} (m : a ∈ (Ideal.span T).radical) : Off (c a) E := key (map_pow (algebraMap X.A B) a _ ▸ Ideal.mem_map_of_mem _ m.choose_spec)
  have irr : X.irr ≤ .span T := fun a m => Ideal.subset_span <| by_contra fun no => by
    let S : Submonoid X.A :=
      { carrier := {u | ∀ t, Off (c (u * t)) E → Off (c (a * t)) E}
        one_mem' t o := rad (Ideal.le_radical (Ideal.mul_mem_left _ _ (Ideal.subset_span (one_mul t ▸ o))))
        mul_mem' {u v} hu hv t o := rad ⟨2, (show a * (a * t) * t = (a * t) ^ 2 by ring) ▸
          Ideal.mul_mem_right _ _ (Ideal.subset_span (hv _ (mul_left_comm a v t ▸ hu _ (mul_assoc u v t ▸ o))))⟩ }
    obtain ⟨q, _, le, d⟩ := (Ideal.span T).exists_le_prime_disjoint S <| Set.disjoint_left.2 fun u m s =>
      no (mul_one a ▸ s 1 ((mul_one u).symm ▸ rad (Ideal.le_radical m)))
    obtain ⟨s, x, e, o⟩ := h (.of q fun l => Set.disjoint_left.1 d (l m) fun _ => id)
    obtain rfl : c s.val = x := Subtype.ext e
    obtain ⟨n, o⟩ | ⟨m, i⟩ := o
    · exact n ((Variety.mem_core s.mem).2 (le (Ideal.subset_span o)))
    · exact Set.disjoint_left.1 d (Variety.core_le m) fun t o =>
        rad (Ideal.le_radical (Ideal.mul_mem_left _ _ (Ideal.subset_span <|
          Form.off_cancel ⟨_, _, β.mem s.mem, Algebra.commute_algebraMap_left _⟩ i (s := c t) (show Off (c s.val * c t) E from map_mul c .. ▸ o))))
  obtain ⟨K, rfl⟩ := E.exists_Q
  refine isZero_Q_iff.2 fun j i => Faint.of_maps (ι := Unit) (fun _ => key (x := 𝔸.cen i) (Ideal.map_mono irr (β.irr_mem i).choose_spec) K (.refl _) i j)
    (fun _ => .id) fun t z => ?_
  obtain ⟨n, z⟩ := z ()
  exact ⟨2 * n, by rwa [pow_mul, sq]⟩

namespace Setting.Admits

variable [IsNoetherianRing X.A] {s : 𝔸.Setting X} {J : Ideal X.A} {V : X.Mod} (v : s.Admits J V) (y : Form 𝒜)
include v

theorem off_tensor (h : Off y.cen E) : Off y.cen (s.tensor V E) := by
  have p := s.presents E
  have := v.finite
  let P := ((y.away R).mapHomologicalComplex _).obj (s.res E)
  have z : IsZero ((𝔸.Q R).obj P) := isZero_Q_iff.2 fun j i =>
    Serre.Within.map (P := faint 𝒜 R (y.x * 𝔸.x i)) (P' := faint 𝒜 R (𝔸.x i)) (h _ p.iso.some i) _ (fun _ => y.faint_away) j
  have b := (s.toBase.exists_esize_le v.tame).choose_spec R P fun n => y.acyclic_away (p.acyclic n)
  rw [esize_eq_zero.2 z, mul_zero, nonpos_iff_eq_zero, esize_eq_zero, isZero_Q_iff] at b
  refine off_Q fun i j => ?_
  let f : s.res E ⟶ P := ((y.awayNat R).mapHomologicalComplex _).app _
  have terms M : (faint 𝒜 R (y.x * 𝔸.x i)).isoModSerre ((s.times R V).map (y.toAway M)) :=
    ⟨faint_mul_of_nilp (nilp_kernel _ fun t z => ((y.away_tensor M V).1 (s.el M V t) (by rw [← s.elementMap_map, z, map_zero])).imp fun _ e =>
      (s.el M V).injective (by simpa)) i, faint_mul_of_nilp (nilp_cokernel _ fun t => ((y.away_tensor M V).2.1 (s.el _ V t)).imp fun _ ⟨w, e⟩ =>
      ⟨(s.el M V).symm w, (s.el _ V).injective (by simpa)⟩) i⟩
  exact ObjectProperty.prop_X₂_of_exact _ (ShortComplex.exact_kernel _) (Serre.isoMod_of_terms (f := (s.timesComplex R V).map f) (fun _ => terms _) j).1
    (faint_of_negligible (b j) y.cen i)

theorem isIso_tensor (h : IsIso ((𝔸.toTwist R y.cen y.g).app E)) : IsIso ((𝔸.toTwist R y.cen y.g).app (s.tensor V E)) := by
  have p := s.presents E
  obtain ⟨i, e⟩ := s.exists_twist_times R V y.g
  have := v.isIso p.acyclic (p.twist y.g).acyclic _ ((Form.isIso_toTwist_Q p.iso.some).1 h)
  have := IsIso.comp_isIso' this ((𝔸.Q R).mapIso ((NatIso.mapHomologicalComplex i _).app (s.res E))).isIso_hom
  refine (Form.isIso_toTwist_Q (.refl _)).2 (cast (congrArg IsIso (((𝔸.Q R).map_comp ..).symm.trans (congrArg _ ?_))) this)
  exact HomologicalComplex.hom_ext _ _ fun _ => e y.cen y.mem _

end Setting.Admits

variable [X.Projective] {Γ Ω : Type} [Group Γ] {C : X.Covering Γ} [C.Smooth] [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ]

theorem ColouredBase₂.cls_of_off (t : 𝔸.ColouredBase₂ C 𝒞) [Algebra Y.A B] (β : 𝔸.Base Y) (f : Y.Map X) (tower : ∀ a, algebraMap Y.A B (f.ring a) = algebraMap X.A B a)
    (h : ∀ w : Y.Point, f.pt w ∈ C.Z → ∃ (s : Y.Form) (x : Subring.center B), algebraMap Y.A B s.val = x ∧
      (s.val ∉ w.ideal ∧ Off x E ∨ s.val ∈ w.ideal ∧ IsIso ((𝔸.toTwist R x (β.deg s.deg)).app E))) : t.Near E ∧ t.cls E = 0 := by
  let y (s : Y.Form) : Form 𝒜 := ⟨_, _, β.mem s.mem, Algebra.commute_algebraMap_left _⟩
  have zero {x} {V : X.Mod} (z : x ∈ C.Z) (o : V.Over x) : IsZero (t.setting.tensor V E) := β.isZero_of_off fun w => by
    by_cases m : f.pt w ∈ C.Z
    · obtain ⟨s, c, e, h⟩ := h w m
      obtain rfl : (y s).cen = c := Subtype.ext e
      exact ⟨s, _, e, h.imp (.imp_right ((t.admits z o).off_tensor _)) (.imp_right ((t.admits z o).isIso_tensor (y s)))⟩
    · obtain ⟨s, a, n⟩ := Variety.exists_form m
      exact ⟨f.form s, (y (f.form s)).cen, rfl, .inl ⟨mt (f.mem_pt s.mem).2 n, off_Q fun i => Serre.within_of_terms fun _ =>
        faint_mul_of_nilp (nilp_iff.2 fun m => ⟨1, (congrArg (· • m) ((pow_one _).trans (tower s.val))).trans (t.kills_times o.kills _ _ (z a) m)⟩) i⟩⟩
  refine ⟨fun x z V o => .of_isZero (zero z o), funext₂ fun x V => ?_⟩
  by_cases m : x ∈ C.Z ∧ V.Over x
  · obtain ⟨z, o⟩ := m
    refine (t.cls_eq E z o).trans (funext fun c => abs_nonpos_iff.1 ?_)
    exact ((t.colourSectionsAt z).abs_chi_le ((t.admits z o).finOn (t.colourSectionsAt z) (t.setting.presents E) (.of_isZero (zero z o))) c).trans_eq
      (congrArg _ (esize_eq_zero.2 (zero z o)))
  · exact t.cls_eq_zero_of_not_over E m

end RamanujanBound.Axes
