import Gln.GaussianModel.Varieties.CycleClasses.ModulesWithClass
import Gln.GaussianModel.Varieties.CycleClasses.IteratedKernels
import Gln.GaussianModel.Varieties.CycleClasses.ProblemProducts

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory Family TensorProduct
open Omega (rows)

variable {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X Y : Variety Qbar} {γ : Germs F R} [Fintype α] {f : Map X Y} [f.Linear]

theorem defect_push {τ : Type} [Fintype τ] [LinearOrder τ] (M : X.Rep R) [Spaced M] (y : Y.System τ) (g) : defect (M.push f) y.form g = defect M (y.along f).form (f.deg g) := by
  obtain ⟨D, a, e⟩ := exists_diffPart (M.push f) y.form g _ fun _ => rfl
  obtain ⟨D', a', e'⟩ := exists_diffPart M (y.along f).form (f.deg g) (fun T => f.deg (g + ∑ j ∈ T, (y.form j).deg)) fun _ => by rw [map_add, map_sum]; rfl
  let i := LinearEquiv.piCongrRight fun T : Finset τ => M.pushPart f (g + ∑ j ∈ T, (y.form j).deg)
  have : D' ∘ₗ i.1 = i.1 ∘ₗ D := LinearMap.ext fun c => funext fun T => Rep.Part.ext <| (a' ..).trans <| Eq.trans (by
    simp only [Jets.kos_apply]
    exact ((map_sum ..).trans (Finset.sum_congr rfl fun _ _ => (map_zsmul ..).trans (congrArg _ (LinearMap.map_smulₛₗ ..)))).symm) (congrArg (f.fromPush M.toMod) (a c T)).symm
  rw [e, e', realModuleDim_congr i, ← realModuleDim_congr (i.ofSubmodule' D'.ker), ← LinearMap.ker_comp, this, i.ker_comp]

theorem exists_pushTwist (M : X.Rep R) (d) (i : Injective f.deg) : ∃ u : (M.push f).twist d ⟶ (M.twist (f.deg d)).push f, Bijective u.hom :=
  ⟨⟨(f.pushTwist M.toMod d).hom, fun r z => f.fromPush_injective (M.toMod.twist (f.deg d)) i (((f.fromPush_pushTwist ..).trans (f.fromPush_pushMap (M.op r) z)).trans
    ((f.fromPush_pushMap ((M.twist (f.deg d)).op r) _).trans (congrArg (M.act r) (f.fromPush_pushTwist ..))).symm)⟩,
    (Mod.mono_iff (f.pushTwist M.toMod d).hom).1 inferInstance, (Mod.epi_iff (f.pushTwist M.toMod d).hom).1 inferInstance⟩

variable {S T : Blocks} [e : Embedded X S] [e' : Embedded Y T] {σ : S.Iso T}

theorem units_equiv (σ : S.Iso T) {N : Type} [One N] (n : N) (i) : T.units n (σ.equiv i) = S.units n i := by simp [Blocks.units, σ.moving]

theorem volAt_eq (σ : S.Iso T) (n) : T.volAt n = S.volAt n := (σ.equiv.prod_comp _).symm.trans (by simp only [units_equiv, σ.factor]; rfl)

variable (m : σ.IsMap f)
include m

theorem exists_inverse_map : ∃ (g : Map Y X) (_ : g.Linear), f.comp g = .id Y ∧ g.comp f = .id X := by
  obtain @⟨ι, _, _, factor, moving⟩ := S
  obtain ⟨i : ι ≃ T.ι, h, _⟩ := σ
  obtain rfl : (T.factor <| i ·) = factor := funext h
  let g := e.lift (fun j => e'.system (i j)) fun j => e'.aeval_system (i j)
  have a (j v) : g.ring (e.reduce (.X ⟨j, v⟩)) = e'.reduce (.X ⟨i j, v⟩) := (e.lift_reduce ..).trans (MvPolynomial.aeval_X ..)
  have b (j) : g.deg (e.degree (Pi.single j 1)) = e'.degree (Pi.single (i j) 1) := (e.lift_degree ..).trans (by simp [Pi.single_apply]; rfl)
  have c (j) : f.deg (e'.degree (Pi.single (i j) 1)) = e.degree (Pi.single j 1) := (m.deg _).trans (congrArg _ (funext <| by simp [Pi.single_apply]))
  exact ⟨g, inferInstance, e'.hom_ext (Sigma.forall.2 (i.surjective.forall.2 fun j v => (congrArg g.ring (m.ring ⟨j, v⟩)).trans (a j v)))
    (i.surjective.forall.2 fun j => (congrArg g.deg (c j)).trans (b j)), e.hom_ext (fun v => (congrArg f.ring (a v.1 v.2)).trans (m.ring v)) fun j => (congrArg f.deg (b j)).trans (c j)⟩

theorem Realises.push {M : X.Rep R} {n} {W : Problem T R α} {ι} (r : Realises M (sols (S.units n) (W.reindex σ)) ι) : ∃ ι, Realises (M.push f) (sols (T.units n) W) ι := by
  obtain ⟨g, _, fg, gf⟩ := exists_inverse_map m
  obtain ⟨i, hi⟩ := exists_ringEquiv X
  obtain ⟨j, hj⟩ := exists_ringEquiv Y
  obtain ⟨φ, hφ⟩ : ∃ φ : S.Ring ≃ₐ[Qbar] T.Ring, ∀ a, φ (i (f.ring a)) = j a :=
    ⟨(i.symm.trans (.ofAlgHom g.alg f.alg (AlgHom.ext fun a => congr(($fg).ring a)) (AlgHom.ext fun a => congr(($gf).ring a)))).trans j,
      fun a => by simpa using congr(($fg).ring a)⟩
  have ren : (φ : S.Ring →ₐ[Qbar] _).comp S.reduce = T.reduce.comp (MvPolynomial.rename σ.var) := MvPolynomial.algHom_ext fun v => by simp [← hi, ← hj, ← m.ring, hφ]
  have sec (d s) : φ s ∈ T.sections d ↔ s ∈ S.sections (d ∘ σ.equiv) := by
    have k {X : Variety Qbar} {S} [e : Embedded X S] {i : X.A ≃ₐ[Qbar] S.Ring} (h : ∀ p, i (e.reduce p) = S.reduce p) (d a) : i a ∈ S.sections d ↔ a ∈ X.deg (e.degree d) := by
      simp [e.deg_eq, ← h]
    obtain ⟨a, rfl⟩ := i.surjective s
    obtain ⟨a, rfl⟩ : ∃ b, f.ring b = a := ⟨_, congr(($gf).ring a)⟩
    rw [hφ, k hi, k hj, ← m.deg]
    exact ⟨f.map_mem, fun h => (congrArg (fun f : Map Y Y => f.ring a ∈ Y.deg (f.deg (e'.degree d))) fg).mp (g.map_mem h)⟩
  have mark (c : T.Mark) (s) : φ s ∈ (c.ideal (T.units n)).map T.reduce ↔ s ∈ ((σ.mark c).ideal (S.units n)).map S.reduce := by
    have : c.ideal (T.units n) = ((σ.mark c).ideal (S.units n)).map (MvPolynomial.rename σ.var) := by
      rw [Blocks.Mark.ideal, Blocks.Mark.ideal, Ideal.map_iSup, ← σ.equiv.iSup_comp]
      refine iSup_congr fun k => ?_
      rw [units_equiv, Ideal.map_mapₐ, MvPolynomial.rename_comp_rename]
      have (A B : Factor) (h : A = B) (c : A.Mark) (v : A.Var → T.Var) (u) :
          (c.ideal u).map (MvPolynomial.rename (R := Qbar) v) = ((h ▸ c).ideal u).map (MvPolynomial.rename (R := Qbar) fun x : B.Var => v (x.cast (by rw [h]))) := by subst h; rfl
      exact this _ _ (σ.factor k) ..
    rw [this, Ideal.map_mapₐ, ← ren, ← Ideal.map_mapₐ]
    exact Ideal.apply_mem_of_equiv_iff (f := φ.toRingEquiv)
  let Φ := Algebra.TensorProduct.congr (.refl (R := Qbar) (A₁ := R)) φ
  have mem {U : Submodule Qbar _} {V : Submodule Qbar _} (h : ∀ s, φ s ∈ V ↔ s ∈ U) (z) : Φ z ∈ V.baseChange R ↔ z ∈ U.baseChange R := by
    have k (l) : ev l (Φ z) = φ (ev l z) := z.inductionOn (by simp [Φ]) fun _ _ a b => by simp only [map_add, a, b]
    simp only [mem_baseChange, k, h]
  have key (d) (v : α → _) : Φ ∘ v ∈ W.sol (T.units n) d ↔ v ∈ (W.reindex σ).sol (S.units n) (d ∘ σ.equiv) := by
    rw [Problem.mem_sol, Problem.mem_sol, Problem.reindex, Set.forall_mem_image]
    exact and_congr (forall_congr' fun _ => mem (sec d) _) (forall₂_congr fun c _ => Iff.trans (by simp [Φ]) (mem (U := .restrictScalars Qbar (Ideal.map _ _))
      (V := .restrictScalars Qbar (Ideal.map _ _)) (mark c.1) _))
  let _ := Variety.Rep.instModuleCarrier (M.push f)
  refine ⟨⟨⟨fun z => Φ ∘ ι (f.fromPush _ z), fun _ _ => funext <| by simp⟩, fun c z => funext fun k => ?_⟩,
    Φ.injective.comp_left.comp (r.inj.comp (f.fromPush_injective _ (LeftInverse.injective (g := g.deg) fun a => congr(($fg).deg a)))), fun q z k => ?_,
    fun d => le_antisymm ?_ (Φ.surjective.comp_left.forall.2 fun v h => ?_)⟩
  · refine (congrArg (fun v => Φ (v k)) ((congrArg ι (f.fromPush_pushMap (M.op c) z)).trans (ι.map_smul c _))).trans ?_
    exact TensorProduct.inductionOn (motive := fun z => Φ (c • z) = c • Φ z) _ (fun _ _ => rfl) fun _ _ a b => by simp only [smul_add, map_add, a, b]
  · obtain ⟨p, h⟩ := e.surjective (f.ring (e'.reduce q))
    change Φ (ι (f.fromPush _ (e'.reduce q • z)) k) = _
    rw [LinearMap.map_smulₛₗ, ← h, r.smul, map_mul, ← hj, ← hφ, ← h, hi]; rfl
  · rintro _ ⟨z, h, rfl⟩; exact (key ..).2 ((r.level _).le ⟨_, m.deg d ▸ f.fromPush_mem h, rfl⟩)
  · obtain ⟨z, h, rfl⟩ := (r.level _).ge ((key ..).1 h)
    obtain ⟨z, h, rfl⟩ := (f.bijOn_fromPush M.toMod (e'.degree d)).surjOn (a := z) (by rwa [m.deg])
    exact ⟨z, ‹_›, rfl⟩

variable [IsHard (lin R)] [AlgClosed R] {A B : Family X R ℕ} {w : ℕ → ℝ} {x : Λ X γ}

omit m in
theorem Has.congr (h : Has A w x) (u : ∀ i, ∃ u : B i ⟶ A i, Bijective u.hom) : Has B w x := by
  choose u b using u
  have d (i) := dim_congr (Rep.isoOfBijective _ (b i))
  have f : Fills ((nullVolumeOrder S γ).times w) 0 (axesAt X γ id) B A := fills_of (fun i => ⟨_, (b i).1⟩) fun _ _ => Order.le _ (Order.zero _) (by simp [d])
  exact ⟨h.pos, f.regular.2 h.regular, by simpa only [SmallFrom, d] using h.small, fun m =>
    (sub_zero (G := ℝ) _ ▸ (h.tendsto m).sub ((nul_times_abs_iff_tendsto h.pos).1 (m.gauge.sub absorbs.times f h.regular h.small))).congr fun i => by simp only [twist_nil, id]; ring⟩

omit [f.Linear] in
theorem deg_unit (n) : f.deg (e'.unit (T.units n)) = e.unit (S.units n) := (m.deg _).trans (congrArg _ (funext fun _ => congrArg _ (units_equiv ..)))

theorem Has.rename [f.Moderate] {P : ℕ → Problem T R α} (fin : ∀ i, (P i).Finite) {g} (h : Has ((reps X γ fun i => (P i).reindex σ).twist (axesAt X γ id) g) w (ray X γ g * x)) :
    Has ((reps Y γ P).twist (axesAt Y γ id) (S.width + 1 + g)) w (ray Y γ (S.width + 1 + g) * Λ.push f x) := by
  have deg (j : ℤ) (i) : f.deg (j • (axesAt Y γ id i).deg) = j • (axesAt X γ id i).deg := (map_zsmul ..).trans (congrArg _ (deg_unit m _))
  have t : Mild γ (fun i => Cut.twistF R ((S.width + 1 : ℤ) • (axesAt X γ id i).deg) ⋙ Cut.repPushforwardFunctor R f) 1 := by
    refine ⟨fun _ => one_pos, fun _ => inferInstance, fun _ M _ => inferInstanceAs (Spaced ((M.twist _).push f)), fun _ _ _ _ ⟨u, v, a, b, c⟩ =>
      ⟨Rep.pushMap (Rep.twistMap u _) f, Rep.pushMap (Rep.twistMap v _) f, f.pushMap_injective a, f.pushMap_exact b, f.pushMap_surjective c⟩,
      fun o s j l => o.le (s (j + (S.width + 1)) (by omega)) fun c => (div_one _).trans_le ((dim_push ..).trans_le ((dim_twist ..).trans_le (by erw [deg, ← add_smul]; rfl))),
      fun o _ _ r _ j l => ?_⟩
    obtain ⟨ε, small, le⟩ := o.window (.Icc 0 (j + 2 * (S.width + 1) + (T.width + 1))) (fun _ _ => defect_nonneg ..) fun j l => r j (Finset.mem_Icc.1 l).1
    refine o.le (o.mul (Jets.loss_pos 1).le (o.mul zero_le_two (o.mul (by positivity) small))) fun c => (div_one _).trans_le <|
      (defect_push (c.B.twist _) ..).trans_le (defect_le_of_subset _ _ (axesAt X γ id c.stage) (fun k => ?_) fun q b U => ?_)
    · obtain ⟨t, h⟩ := T.axis_surjective (σ.equiv.piCongrLeft _ fun i => (σ.var ⟨i, S.axis k i⟩).2)
      refine ⟨t, show f.ring (e'.reduce _) = e.reduce _ from ?_⟩
      simp only [Blocks.axes, map_prod, map_pow, ← m.ring, ← σ.equiv.prod_comp, h, Equiv.piCongrLeft_apply_apply, units_equiv]; rfl
    · have := U.card_le_univ
      refine le_of_eq_of_le ((defect_twist ..).trans (congrArg _ ?_)) (le c (j + q + U.card + (S.width + 1)) (by simp at b this ⊢; grind))
      erw [deg, Finset.sum_const (b := f.deg _), deg_unit m]
      exact show _ + U.card • (axesAt X γ id c.stage).deg + _ = _ • (axesAt X γ id c.stage).deg by module
  have push {c : ℕ → ClassSpace X R} {x} (l : γ.LimCl c x) : γ.LimCl (fun i => ClassSpace.push f (c i)) (Λ.push f x) := (l.push f).congr (by simp [volAt_eq σ])
  have := h.map t (c := 1) (by simp [volAt_eq σ]) ((Λ.push f).1 ∘ₗ .mulLeft ℝ (ray X γ (S.width + 1))) fun E w x good h l s => by
    have key (i) (j : ℤ) (l : 0 ≤ j) : (t.obj id E i).Good (j • (axesAt Y γ id i).deg) ∧ (t.obj id E i).cl = ClassSpace.push f (E.twist (axesAt X γ id) (S.width + 1) i).cl := by
      have G (n : ℕ) : (E.twist (axesAt X γ id) (S.width + 1) i).Good (f.deg (j • (axesAt Y γ id i).deg + n • (axesAt Y γ id i).deg)) := by
        rw [← natCast_zsmul, ← add_smul, deg]; exact Mod.good_twist.2 (by rw [← add_smul]; exact good i _ (by omega))
      have r : (E.twist (axesAt X γ id) (S.width + 1) i).RegularFrom (f.deg (axesAt Y γ id i).deg) (f.deg (j • (axesAt Y γ id i).deg)) := fun n =>
        (Rep.Fine.of_good (G n) inferInstance inferInstance).cast (by rw [map_add, map_nsmul])
      have pol := e'.polarises (T.units_pos (γ.pos i))
      have b (n) := bijective_pushMap _ f (Rep.bijective_toCohomology_part (G n))
      exact ⟨(good_of_ray _ pol.ample b).2 (r.push _ pol (generated_unit Y _)).1.good, (Rep.like_of_ray _ pol.ample b).cl.trans
        (ClassSpace.push_cl _ ((EventuallyRegularSections.isSheaf (γ.stages S).ample (M := E) (eventually_atTop.2 ⟨0, fun j l i => good i j l⟩) i).twist _) pol r).symm⟩
    exact has_of_good (by simpa using h.pos) (fun i j l => (key i j l).1) s ((push (limCl_ray l _)).congr fun i => by rw [(key i 0 le_rfl).2]; simp)
  rw [one_mul, LinearMap.comp_apply, LinearMap.mulLeft_apply, ray_ray] at this
  rw [(limCl_ray (push x.lim) _).unique (push (limCl_ray x.lim (S.width + 1 + g))) fun i => by rw [← deg, ClassSpace.push_twist]]
  refine this.congr fun i => ?_
  obtain ⟨u, b⟩ := (realises_rep Y _ (fin i)).choose_spec.exists_bijective ((realises_rep X (S.units (γ.n i)) ((fin i).image _)).choose_spec.push m).choose_spec fun _ => rfl
  rw [show t.obj id ((reps X γ fun i => (P i).reindex σ).twist (axesAt X γ id) g) i = ((rep X (S.units (γ.n i)) ((P i).reindex σ)).twist
    (f.deg ((S.width + 1 + g) • (axesAt Y γ id i).deg))).push f from by rw [deg, add_smul _ g, ← twist_eq]; rfl]
  obtain ⟨v, c⟩ := exists_pushTwist (f := f) (rep X (S.units (γ.n i)) ((P i).reindex σ)) ((S.width + 1 + g) • (axesAt Y γ id i).deg)
    (have ⟨g, _, h, _⟩ := exists_inverse_map m; LeftInverse.injective (g := g.deg) fun a => congr(($h).deg a))
  exact ⟨Rep.twistMap u _ ≫ v, c.comp b⟩

end GaussianVarieties.Class
