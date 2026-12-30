import Gln.GaussianModel.Foundations.CompactLieGroups.RankOne.Rotation

namespace GaussianFoundations.Lie
open Topology Function Subgroup Module
open Set hiding center
variable {G : Type} [Group G]

theorem isIntegral_eigenvalue {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (σ : Representation ℂ G V) {z : G}
    (h : z ∈ center G ⊓ commutator G) {μ} (e : End.HasEigenvalue (σ z) μ) : IsIntegral ℤ μ := by
  let τ := σ.subrepresentation (End.eigenspace (σ z) μ) fun g => End.mapsTo_genEigenspace_of_comm ((h.1.comm g).map σ) μ 1
  have s : τ z = μ • 1 := LinearMap.ext fun v => Subtype.ext (End.mem_eigenspace_iff.1 v.2)
  have d : μ ^ finrank ℂ (End.eigenspace (σ z) μ) = 1 := by
    simpa [s, Units.ext_iff] using Abelianization.commutator_subset_ker (LinearMap.det.comp τ).toHomUnits h.2
  exact .of_pow (Submodule.one_le_finrank_iff.2 e) (d ▸ isIntegral_one)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

open scoped ComplexOrder in
theorem central_eq_one {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (f : X → G) (c : Continuous f)
    (h : ∀ x, f x ∈ center G ⊓ commutator G) (o) (e : f o = 1) (x) : f x = 1 := by_contra fun n => by
  obtain ⟨d, ρ, k, u, ker⟩ := Galois.exists_rep (compl_singleton_mem_nhds (Ne.symm n))
  have i (x) : IsIntegral ℤ (ρ (f x)).trace := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    exact .multiset_sum fun μ m => isIntegral_eigenvalue (Matrix.toLinAlgEquiv'.toMonoidHom.comp ρ) (h x)
      ((End.hasEigenvalue_iff_isRoot_charpoly (ρ (f x)).toLin' μ).2 (by simpa using Polynomial.isRoot_of_mem_roots m))
  have t : (ρ (f x)).trace = d := (Algebraic.countable ℤ ℂ).isTotallyDisconnected _ (range_subset_iff.2 fun x => (i x).isAlgebraic)
    (isPreconnected_range (by fun_prop)) ⟨x, rfl⟩ ⟨o, by simp [e]⟩
  have u : ρ (f x) * (ρ (f x)).conjTranspose = 1 := by simp [← Matrix.star_eq_conjTranspose, u, ← map_mul]
  exact ker _ (sub_eq_zero.1 (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 (by simp [mul_sub, sub_mul, u, t]))) (rfl : f x = f x)

section
variable (p : G →* S3) (c : Continuous p) (s : Surjective p) (z : p.ker ≤ center G)
include c s z

theorem S3.lift_conj {x y : G} (h : IsConj x y) (e : p x = p y) : x = y := by
  obtain ⟨a, rfl⟩ := isConj_iff.1 h
  obtain ⟨u, hu, hx, ha⟩ := exists_axis (a := p x) (b := p a) (eq_mul_inv_iff_mul_eq.1 (by simpa using e))
  obtain ⟨f, cf, -, all⟩ := exists_circle hu
  obtain ⟨⟨v, hv⟩, w, hw⟩ := And.intro (all _ hx) (all _ ha)
  obtain ⟨F, k, d⟩ := descend c s (f := fun g => g * x * g⁻¹ * x⁻¹) (by fun_prop) fun a b e => by
    simpa [mul_assoc] using congr(b * $((z (p.eq_iff.1 e)).comm x) * a⁻¹ * x⁻¹)
  have := central_eq_one (F ∘ f) (k.comp cf) (fun t => ?_) 1 (by simpa using d 1) w
  · rwa [comp, hw, d, mul_inv_eq_one, eq_comm] at this
  obtain ⟨g, e⟩ := s (f t)
  rw [comp, ← e, d]
  exact ⟨z (by simp [e, ← hv, ((Commute.all t v).map f).eq]), commutator_mem_commutator trivial trivial⟩

theorem S3.exists_section : ∃ σ : S3 →* G, Continuous σ ∧ ∀ q, p (σ q) = q := by
  obtain ⟨i, hi⟩ := s I
  let u (a : G) := a * i * a⁻¹
  let k (x : G × G) := u x.1 * (u x.2)⁻¹
  have ck : Continuous k := by fun_prop
  have pure (a) : (p (u a)).1.re = 0 := by simp only [u, map_mul, map_inv, re_conj, hi]; rfl
  have move (g a b) : k (g * a, g * b) = g * k (a, b) * g⁻¹ := by simp [k, u, mul_assoc]
  have onto : Surjective fun x => p (k x) := fun q => by
    obtain ⟨x, e⟩ := s.exists.1 <| intermediate_value_univ J 1 (re_cont (comm_cont I)) <| show q.1.re ∈ _ from
      ⟨by simpa [inv_pure, neg_le] using re_le (-q), (re_le q).trans (re_eq_one.2 (by simp)).ge⟩
    obtain ⟨g, rfl⟩ := s.exists.1 (conj_of_re e)
    exact ⟨(g * x, g), by simp [k, u, hi, mul_assoc]⟩
  obtain ⟨σ, cσ, d⟩ := descend (c.comp ck) onto ck fun (a, b) (a', b') e => by
    obtain ⟨g, ha, hb⟩ := s.exists.1 <| conj_pair (pure a) (pure b) (pure a') (pure b') <|
      congrArg (fun q : S3 => q.1.re) (by simpa [k, inv_pure, pure] using e)
    have up {a a'} (h : p g * p (u a) * (p g)⁻¹ = p (u a')) : u (g * a) = u a' :=
      lift_conj p c s z ((isConj_iff.2 ⟨_, rfl⟩).symm.trans (isConj_iff.2 ⟨_, rfl⟩)) (by simpa [u, mul_assoc] using h)
    exact lift_conj p c s z (isConj_iff.2 ⟨g, by rw [← move]; simp only [k, up ha, up hb]⟩) e
  simp only [comp] at d
  have sec : ∀ q, p (σ q) = q ∧ Abelianization.of (σ q) = 1 := onto.forall.2 fun x => by rw [d]; simp [k, u]
  have one : σ 1 = 1 := by simpa [k] using d 1
  exact ⟨.mk' σ fun a b => div_eq_one.1 <| central_eq_one (fun x : S3 × S3 => σ (x.1 * x.2) / (σ x.1 * σ x.2))
    ((cσ.comp continuous_mul).div' (cσ.fst'.mul cσ.snd'))
    (fun x => ⟨z (by simp [sec]), (Abelianization.ker_of G).le (MonoidHom.mem_ker.2 (by simp [sec]))⟩) 1 (by simp [one]) (a, b), cσ, fun q => (sec q).1⟩

end

theorem SpecialOrthogonalThree.exists_lift (p : G →* SpecialOrthogonalThree) (c : Continuous p) (s : Surjective p) (z : p.ker ≤ center G) :
    ∃ f : S3 →* G, Continuous f ∧ (∀ q, p (f q) = rot q) ∧ f.range = commutator G := by
  let H := (p.comp (.fst G S3)).eqLocus (rot.comp (.snd G S3))
  have : CompactSpace H := isCompact_iff_compactSpace.1 (isClosed_eq c.fst' continuous_rot.snd').isCompact
  obtain ⟨σ, k, e⟩ := S3.exists_section (.comp (.snd G S3) H.subtype) continuous_subtype_val.snd
    (fun q => have ⟨g, e⟩ := s (rot q); ⟨⟨(g, q), e⟩, rfl⟩) fun x (h : x.1.2 = 1) => mem_center_iff.2 fun y =>
      Subtype.ext (Prod.ext (mem_center_iff.1 (z (x.2.trans (by simp [h]))) _) (by simp [h]))
  let f := (MonoidHom.fst G S3).comp (H.subtype.comp σ)
  have e (q) : p (f q) = rot q := (σ q).2.trans (congrArg rot (e q))
  refine ⟨f, k.subtype_val.fst, e, le_antisymm ?_ (commutator_le.2 fun a _ b _ => ?_)⟩
  · rw [f.range_eq_map, ← S3.perfect, _root_.commutator_def, map_commutator]
    exact commutator_mono le_top le_top
  have dec (a) : ∃ q, ∀ x, a * x * a⁻¹ = f q * x * (f q)⁻¹ := (rot_surjective (p a)).imp fun q h x => by
    simpa [mul_assoc] using congr(f q * $((z (p.eq_iff.1 ((e q).trans h).symm)).comm x) * a⁻¹)
  obtain ⟨⟨q, hq⟩, r, hr⟩ := And.intro (dec a) (dec b)
  exact ⟨q * (r * q⁻¹ * r⁻¹), by simp only [commutatorElement_def, hq, map_mul, map_inv, ← hr]; group⟩

end GaussianFoundations.Lie
