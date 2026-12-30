import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GeometricLemma

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Polynomial
open scoped TensorProduct

noncomputable section
namespace SectionsAndComplements.Close.RationalityOfParameters.GhSocleA
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.GeometricLemma
open LocalHarmonicAnalysis.Jac hiding act AA
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp key
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu

theorem range_le {G W Z : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] {X : Representation ℂ G W} (hs : Smooth X) {U : Subgroup G} (hU : Jac.IsExhaustedByCompactSubgroups U) {a b : Rp G}
    (ga : a.Good) {T T'} (e : EqOn a.π X ⊤ T) (e' : EqOn b.π X ⊤ T') {q : a.Y →ₗ[ℂ] Z} {q' : b.Y →ₗ[ℂ] Z} (q0 : q ≠ 0)
    (sj : Function.Surjective q') (qU : ∀ u ∈ U, ∀ y, q (a.π u y) = q y) {t l} (qt : ∀ y, q (a.π t y) = l • q y) {p : ℂ[X]}
    (p1 : p.eval l ≠ 0) (p2 : ∀ y y', q y + q' y' = 0 → aeval (X t) p (T y + T' y') ∈ cv X U) (y) : ∃ y', T' y' = T y := by
  refine ((ga.2.2 _ (e.comap (e'.map inv_top le_rfl))).resolve_left fun h => q0 (LinearMap.ext fun y => ?_)).ge
    (Submodule.mem_top (x := y)) |>.imp fun _ => And.right
  obtain ⟨r, hr⟩ := exists_fac (T.coprod T') (LinearMap.fst ℂ _ _) fun z hz =>
    h.le ⟨-z.2, trivial, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hz).symm⟩
  have hr : ∀ y y', r (T y + T' y') = y := fun y y' => hr (y, y')
  obtain ⟨y', hy'⟩ := sj (-q y)
  have pw : ∀ (k : ℕ), (X t ^ k) (T y + T' y') = T ((a.π t ^ k) y) + T' ((b.π t ^ k) y') ∧ q ((a.π t ^ k) y) = l ^ k • q y := fun k => by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', e _ _ trivial, e' _ _ trivial, qt, ih.2, ← map_add, ← ih.1, smul_smul]
  have k := hU.kill hs (A := LinearMap.range T ⊔ LinearMap.range T')
    (fun u _ z hz => by
      obtain ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
      exact Submodule.mem_sup.2 ⟨_, ⟨a.π u y, rfl⟩, _, ⟨b.π u y', rfl⟩, by simp [e _ _ trivial, e' _ _ trivial]⟩) (q ∘ₗ r)
    (fun u hu z hz => by
      obtain ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
      simp only [LinearMap.comp_apply, map_add (X u), ← e _ _ trivial, ← e' _ _ trivial, hr, qU u hu]) (by
      rw [aeval_eq_sum_range, LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun k _ => by
        rw [LinearMap.smul_apply, (pw k).1]
        exact Submodule.smul_mem _ _ (Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩)) (p2 y y' (by simp [hy']))
  simp only [aeval_eq_sum_range, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, (pw _).1, LinearMap.comp_apply, hr,
    (pw _).2, smul_smul, ← Finset.sum_smul, ← eval_eq_sum_range] at k
  exact (smul_eq_zero.1 k).resolve_left p1

open LocalHarmonicAnalysis.SquareIntegrableExponents in
theorem socle_le {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)} {e : Fin β.r → ℝ}
    {ρ ρ' : Rp (GLv (Fin n) v)} (t : ∀ i, IsTwistedTempered (σ i) (e i)) (mo : StrictMono e) (ga : ρ.Good) (gb : ρ'.Good) {S : ρ.Y →ₗ[ℂ] _} {S' : ρ'.Y →ₗ[ℂ] _}
    (ea : Function.Injective S ∧ (∀ y, S y ∈ ParabolicInducedSpace β σ 0) ∧ ∀ g y, S (ρ.π g y) = rt g (S y))
    (eb : Function.Injective S' ∧ (∀ y, S' y ∈ ParabolicInducedSpace β σ 0) ∧ ∀ g y, S' (ρ'.π g y) = rt g (S' y)) : S.range ≤ S'.range := by
  have g := fun i => (t i).1
  have em : ∀ {a : Rp (GLv (Fin n) v)} {S : a.Y →ₗ[ℂ] _},
      (Function.Injective S ∧ (∀ y, S y ∈ ParabolicInducedSpace β σ 0) ∧ ∀ g y, S (a.π g y) = rt g (S y)) →
      ∃ T : a.Y →ₗ[ℂ] _, Function.Injective T ∧ EqOn a.π (BlockInduction₂ σ) ⊤ T ∧ ∀ y, (T y).1 = S y := fun {_ S} ⟨a, b, c⟩ =>
    ⟨S.codRestrict _ fun y => (ind_eq σ).ge (b y), fun _ _ e => a (congrArg Subtype.val e), fun g y _ => Subtype.ext (c g y), fun _ => rfl⟩
  obtain ⟨T, t2, t1, t3⟩ := em ea
  obtain ⟨T', t2', t1', t3'⟩ := em eb
  let ev : leviInductionSpace β.levi ((glD v _).U (mu β)) (nT σ) →ₗ[ℂ] _ := LinearMap.proj (1 : GLv (Fin n) v) ∘ₗ Submodule.subtype _
  have e1 : ∀ l p φ, β.HasLeviComponent l p → ev (BlockInduction₂ σ p φ) = act β σ 0 l (ev φ) := fun l p φ h =>
    (congrArg φ.1 ((one_mul p).trans (mul_one p).symm)).trans ((mem_I.1 ((ind_eq σ).le φ.2)).2 l p 1 h)
  have nz : ∀ {a : Rp (GLv (Fin n) v)} {T}, a.Good → EqOn a.π (BlockInduction₂ σ) ⊤ T → Function.Injective T → ev ∘ₗ T ≠ 0 := fun {a T} g t i z => by
    obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
    refine hy (i ((Subtype.ext (funext fun g => ?_)).trans (map_zero T).symm))
    have := LinearMap.congr_fun z (a.π g y)
    rw [LinearMap.comp_apply, t g y trivial] at this
    exact (congrArg (T y).1 (one_mul g).symm).trans this
  have sj := EqOn.surj (π := ρ'.π.comp β.levi) (τ := nT σ) (T := ev ∘ₗ T') (fun l y _ =>
    (congrArg ev (t1' _ y trivial)).trans ((e1 l _ _ (β.hasLeviComponent_levi l)).trans (nT_eq_act_zero _ _ _).symm)) (irr_tw (irred_ten g)) (nz gb t1' t2')
  obtain ⟨z, z1, z2⟩ := eig e1 fun i => (t i).2.2
  obtain ⟨-, p, p1, p2⟩ := GeometricLemma.key g (fun i => (t i).2.1) mo.injective 1 (fun a b => mo.lt_iff_lt.symm) (smooth_leviInducedRepresentation _)
    (T := LinearMap.id) (fun _ _ _ => rfl) Function.injective_id g (q := ev) (fun c => nz ga t1 t2 (by simp [c])) e1 z1 z2
  rintro _ ⟨y, rfl⟩
  refine (range_le (X := BlockInduction₂ σ) (smooth_leviInducedRepresentation _) ((glD v _).exh (μ := mu β) trivial) ga t1 t1' (nz ga t1 t2)
    (fun y => let ⟨z, _, h⟩ := sj.ge (Submodule.mem_top (x := y)); ⟨z, h⟩)
    (fun u hu y => (congrArg ev (t1 u y trivial)).trans ((e1 _ _ _ (Blocks.hasLeviComponent_one_iff.2 hu)).trans (act_one _ _ _ _)))
    (fun y => (congrArg ev (t1 _ y trivial)).trans (z1 _)) p1 (fun y y' h => p2 _ ((map_add ev _ _).trans h)) y).imp fun y' h => ?_
  rw [← t3, ← t3', h]

end SectionsAndComplements.Close.RationalityOfParameters.GhSocleA
