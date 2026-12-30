import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Sections
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.RankComparison

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label
variable {R : Type} [OpField R]

namespace Label
variable {T : Type} [Fintype T] [MeasurableSpace T] [DiscreteMeasurableSpace T]

theorem eq_of_atoms (u : Label R T) {x y : R} (h : ∀ t, x * u {t} = y * u {t}) : x = y := by
  rw [← mul_one x, ← mul_one y, ← u.sum_fibres (f := id) fun _ => .of_discrete]; simp [Finset.mul_sum, h]

theorem eq_sum_atoms (u : Label R T) (A : Set T) [Fintype A] : u A = ∑ t ∈ A.toFinset, u {t} := by
  rw [u.sum (fun _ _ => .of_discrete) fun _ _ _ _ => disjoint_singleton.2]; simp

theorem commute_of_atoms (u : Label R T) {x : R} (h : ∀ t, Commute x (u {t})) (A) : Commute x (u A) := by
  classical exact u.eq_sum_atoms A ▸ .sum_right _ _ _ fun t _ => h t

theorem exists_of_atoms {e : T → R} (h : CompleteOrthogonalIdempotents e) : ∃ u : Label R T, ∀ t, u {t} = e t := by
  classical
  let _ : TopologicalSpace T := ⊥
  have := discreteTopology_bot T
  have k : IsAdditive univ fun A => ∑ t with t ∈ A, e t := ⟨⟨trivial, by simp, by simp⟩,
    fun _ _ => by simp [Finset.sum_mul_sum, h.mul_eq, ← Finset.sum_filter, Finset.filter_filter],
    fun _ => by simp [eq_sub_iff_add_eq', Finset.sum_filter_add_sum_filter_not, h.complete]⟩
  refine (k.exists_of_compact (le_antisymm (fun _ _ => .basic _ trivial) fun _ _ => .of_discrete)
    fun V _ ε p => ⟨V, trivial, V.toFinite.isCompact, .rfl, by simp [p.le]⟩).imp fun u q t => by simp [q, Finset.sum_filter]

end Label

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K] [Algebra k R] [MeasurableSpace Gal(K/k)]
  [DiscreteMeasurableSpace Gal(K/k)]

theorem exists_comparison (α β : K →ₐ[k] R) (c : ∀ x y, Commute (α x) (β y)) : ∃ u : Label R Gal(K/k),
    (∀ g x, u {g} * x = x ↔ ∀ y, α (g y) * x = β y * x) ∧ ∀ x, (∀ y, Commute x (α y)) → (∀ y, Commute x (β y)) → ∀ A, Commute x (u A) := by
  let b := Module.finBasis k K
  let e (g : Gal(K/k)) := ∑ i, α (g (b i)) * β (b.traceDual i)
  have cm {x} (p : ∀ y, Commute x (α y)) (q : ∀ y, Commute x (β y)) g : Commute x (e g) := .sum_right _ _ _ fun _ _ => (p _).mul_right (q _)
  have ex (b : Module.Basis (Fin (Module.finrank k K)) k K) y : ∑ i, Algebra.trace k K (y * b i) • b.traceDual i = y := by
    simpa [Module.Basis.traceDual_repr_apply] using b.traceDual.sum_repr y
  have sum : ∑ g, e g = 1 := by
    rw [← map_one β, ← ex b 1, Finset.sum_comm, map_sum]
    simp [-map_sum, ← Finset.sum_mul, ← map_sum α, ← trace_eq_sum_automorphisms, Algebra.smul_def]
  have eig (g : Gal(K/k)) y : α (g y) * e g = β y * e g := by
    simp only [e, Finset.mul_sum, (c _ y).symm.left_comm, ← map_mul β]; simp only [← mul_assoc, ← map_mul]
    conv_lhs => enter [2, i]; rw [← ex b.traceDual (y * _)]
    conv_rhs => enter [2, i]; rw [← ex b (y * _)]
    simp [Finset.sum_mul, Finset.mul_sum, mul_right_comm y (b _)]; exact Finset.sum_comm
  have zero {g h : Gal(K/k)} {x} (p : ∀ y, α (g y) * x = β y * x) (n : h ≠ g) : e h * x = 0 := by
    obtain ⟨y, n⟩ := DFunLike.ne_iff.1 n
    refine ((sub_ne_zero.2 n).isUnit.map α).mul_right_eq_zero.1 ?_
    rw [map_sub, sub_mul, ← mul_assoc, eig, (cm (fun _ => (Commute.all ..).map α) (c _) h).left_comm, p,
      (cm (c · y |>.symm) (fun _ => (Commute.all ..).map β) h).eq, mul_assoc, sub_self]
  obtain ⟨u, q⟩ := exists_of_atoms (CompleteOrthogonalIdempotents.iff_ortho_complete.2 ⟨fun _ g => zero (eig g), sum⟩)
  refine ⟨u, fun g x => q g ▸ ⟨fun p y => by rw [← p, ← mul_assoc, eig, mul_assoc], fun p => ?_⟩, fun x a b => u.commute_of_atoms fun g => q g ▸ cm a b g⟩
  rw [← Fintype.sum_eq_single g fun _ => zero p, ← Finset.sum_mul, sum, one_mul]

end

variable (R) in
theorem exists_frame_algHom (K : Type) [Field K] [Algebra (Scalar R) K] [FiniteDimensional (Scalar R) K] :
    ∃ ι : Frame → K →ₐ[Scalar R] R, ∀ (g : Sym) a y, g • ι a y = ι (g • a) y := by
  let b := Module.finBasis (Scalar R) K
  have := b.index_nonempty
  obtain ⟨E, m, s, -⟩ := exists_matrix_units R (Fin (Module.finrank (Scalar R) K))
  have α : K →ₐ[Scalar R] R := .comp (.ofLinearMap (∑ i, ∑ j, (Matrix.entryLinearMap (Scalar R) (Scalar R) i j).smulRight (E i j))
    (by simpa [Matrix.one_apply] using s) fun A B => by
      simp [Finset.sum_mul]; simp [Finset.mul_sum, m, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm) (Algebra.leftMulMatrix b)
  obtain ⟨a, -, l⟩ := (Apart.one (R := R) (z := α ∘ b)).symm.exists_frame
  obtain ⟨f, e⟩ := a.exists_hom (x := ⇑α) fun (g : Sym) e => congrArg (⇑) <| b.ext (f₁ := ((MulSemiringAction.toAlgHom _ R g).comp α).toLinearMap) (f₂ := α.toLinearMap)
    (congrFun (l.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 e))))
  have (c : Frame) : ∃ β : K →ₐ[Scalar R] R, ⇑β = f c := by
    obtain ⟨g, rfl⟩ := a.exists_smul_eq c; exact ⟨(MulSemiringAction.toAlgHom _ R g).comp α, by rw [map_smul, e]; rfl⟩
  choose ι q using this
  exact ⟨ι, by simp [q]⟩

theorem AlgClosed.scalar_surjective [AlgClosed R] (K : Type) [Field K] [Algebra (Scalar R) K] [FiniteDimensional (Scalar R) K] [IsGalois (Scalar R) K] :
    Surjective (algebraMap (Scalar R) K) := fun y => by
  classical
  borelize Gal(K/Scalar R)
  have : CGroup Gal(K/Scalar R) := {}
  obtain ⟨ι, cp⟩ := exists_frame_algHom R K
  have ap {γ : Type} [MulAction Sym γ] {a} {z : γ} (h : a ⫫ z) y : ι a y ⫫ z := h.of fun g e => by rw [cp, e]
  have cm {a b} (h : a ⫫ b) x y := (ap (ap h.symm y).symm x).commute
  have self a x y := (Commute.all x y).map (ι a)
  choose! c p q using fun a b (h : a ⫫ b) => exists_comparison (ι a) (ι b) (cm h)
  have eig {a b} (h : a ⫫ b) g := (p a b h g _).1 (idem ..)
  have left {a b} (h : a ⫫ b) y := q a b h _ (self a y) (cm h y)
  have right {a b} (h : a ⫫ b) y := q a b h _ (cm h.symm y) (self b y)
  let m : Link R Gal(K/Scalar R) := .of c fun g a b h => eq_of_open fun A _ => (g • c a b).eq_of_atoms fun t => by
    have k := h.smul g
    have i := (p _ _ k t ((g • c a b) {t})).2 fun y => by simp only [Label.smul_apply, ← cp, ← smul_mul', eig h]
    have e : c (g • a) (g • b) A * (g • c a b) {t} = c (g • a) (g • b) (A ∩ {t}) * (g • c a b) {t} := by
      rw [← Label.mul _ .of_discrete .of_discrete, mul_assoc, i]
    rw [mul_assoc, e]; by_cases n : t ∈ A <;> simp [-Label.smul_apply, n, i, Label.mul _ .of_discrete .of_discrete]
  have : Link.Comp m m m := fun a b d ab ad bd => by
    have k A y := (ap (by apart : a ⫫ m b d A) y).commute
    have l A y := (ap (by apart : d ⫫ m a b A) y).commute
    simp only [m, Link.of_apply, ab, ad, bd] at k l ⊢
    have cc A := q b d bd _ (right ab · A |>.symm) (l A · |>.symm)
    refine isMul_iff_apply.2 ⟨cc, fun A B C _ _ _ s => ?_⟩
    rw [eq_sum_atoms _ A, eq_sum_atoms _ B, Finset.sum_mul_sum]; simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g i => Finset.sum_congr rfl fun h j => ?_
    have e := (p a d ad (g * h) (c a b {g} * c b d {h})).2 fun y => by
      rw [AlgEquiv.mul_apply, ← mul_assoc, eig ab, (right ab _ _).eq, mul_assoc, eig bd, (l _ y).left_comm]
    rw [(q a d ad _ (fun y => ((left ab y _).mul_right (k _ y)).symm) (fun y => ((l _ y).mul_right (right bd y _)).symm) C).eq, ← e, ← mul_assoc,
      Label.mul _ .of_discrete .of_discrete, inter_singleton_of_mem (s (mul_mem_mul (mem_toFinset.1 i) (mem_toFinset.1 j)))]
  obtain ⟨u, s⟩ := Cover.iso_one_iff.1 (AlgClosed.iso_one ⟨m, this⟩)
  have cu a y A : Commute (ι a y) (u a A) := by
    obtain ⟨b, h⟩ := Frame.exists_fresh a
    rw [← (s.isMul h.symm).eq]
    refine In.mul (S := .centralizer {ι a y}) (fun B => ?_) (fun B => ?_) (Set.isClosed_centralizer _) A _ rfl <;> rintro _ rfl
    exacts [by simpa [m, h.symm] using! left h.symm y B, (ap (by apart) y).commute]
  let x a := ∑ g : Gal(K/Scalar R), ι a (g y) * u a {g}
  have val a g : x a * u a {g} = ι a (g y) * u a {g} := by
    rw [Finset.sum_mul, Fintype.sum_eq_single g] <;> simp +contextual [mul_assoc, Label.mul _ .of_discrete .of_discrete]
  have e {a b} (ab : a ⫫ b) : x a = x b := (u b).eq_of_atoms fun h => (u a).eq_of_atoms fun g => by
    obtain ⟨P, i, j, k⟩ := s.exists_joint ab
    have := (p a b ab (g * h⁻¹) (u a {g} * u b {h})).1 (by
      rw [← show m a b = c a b from Link.of_apply ab, k, i, j]; simp [Label.mul _ .of_discrete .of_discrete]; congr 1; grind) (h y)
    have w := Apart.commute (by apart : u a {g} ⫫ u b {h})
    rw [val, mul_assoc, mul_assoc, ← w.eq, ← mul_assoc, val, ← this]; simp [mul_assoc]
  obtain ⟨t, k⟩ := exists_scalar (x := x default) fun g => by
    obtain ⟨b, f⟩ := Frame.exists_fresh ((default, g • default) : Frame × Frame); rw [apart_prod] at f
    refine .trans ?_ ((e f.2).symm.trans (e f.1)); simp [x, Finset.smul_sum, cp]
  refine ⟨t, by_contra fun n => one_ne_zero ((u default).eq_of_atoms fun g => ?_)⟩
  refine (((sub_ne_zero.2 n).isUnit.map g).map (ι default)).mul_left_cancel ?_
  simp [k, sub_mul, val]

instance [AlgClosed R] : IsSepClosed (Scalar R) := ⟨fun p s =>
  have := IsGalois.of_separable_splitting_field (E := p.SplittingField) s
  (Polynomial.SplittingField.splits p).of_splits_map _ fun a _ => AlgClosed.scalar_surjective _ a⟩

end GaussianFoundations.Laurent
