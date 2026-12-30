import Gln.Results.Clauses.LFunctions.LanglandsLifts.Steps
import Gln.Reciprocity.LocalLanglands.Consequences.ShapiroCocycle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Lift
open LocalLanglandsTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)

theorem cocycle {G Γ X A : Type} [Group G] [Group Γ] [Group A] [MulAction Γ X] (π : G →* Γ) (c c' : G → X → A)
    (m : ∀ g h x, c (g * h) x = c g x * c h ((π g)⁻¹ • x)) (m' : ∀ g h x, c' (g * h) x = c' g x * c' h ((π g)⁻¹ • x))
    (H : ∀ x, ∃ a, ∀ g, π g • x = x → c' g x = a * c g x * a⁻¹) : ∃ a : X → A, ∀ g x, c' g x * a ((π g)⁻¹ • x) = a x * c g x := by
  choose α hα using H
  let R := MulAction.orbitRel π.range X
  let b : X → X := fun x => (Quotient.mk R x).out
  have hb : ∀ x, ∃ y : G, π y • b x = x := fun x => by
    obtain ⟨⟨_, y, rfl⟩, e⟩ := MulAction.orbitRel_apply.1 (R.symm (Quotient.mk_out (s := R) x))
    exact ⟨y, e⟩
  have eb : ∀ (g : G) x, b ((π g)⁻¹ • x) = b x := fun g x =>
    congrArg Quotient.out (Quotient.sound (s := R) (MulAction.orbitRel_apply.2 ⟨⟨(π g)⁻¹, g⁻¹, map_inv π g⟩, rfl⟩))
  choose y hy using hb
  refine ⟨fun x => c' (y x) x * α (b x) * (c (y x) x)⁻¹, fun g x => ?_⟩
  have e0 : (π (y x))⁻¹ • x = b x := inv_smul_eq_iff.2 (hy x).symm
  have e1 : g * y ((π g)⁻¹ • x) = y x * ((y x)⁻¹ * (g * y ((π g)⁻¹ • x))) := (mul_inv_cancel_left _ _).symm
  have e2 := (m g _ x).symm.trans ((congrArg (c · x) e1).trans (m _ _ x))
  have e3 := (m' g _ x).symm.trans ((congrArg (c' · x) e1).trans (m' _ _ x))
  have e4 := hα (b x) ((y x)⁻¹ * (g * y ((π g)⁻¹ • x))) (by
    have := hy ((π g)⁻¹ • x)
    rw [eb] at this
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, this, smul_inv_smul, e0])
  rw [e0] at e2 e3
  rw [e4] at e3
  show _ * (_ * α (b _) * _) = _
  rw [eb, eq_mul_inv_of_mul_eq e2, eq_mul_inv_of_mul_eq e3]
  group

theorem s_shapiro : St_shapiro := by
  intro un G _ k s E n l l' hr ht
  let π : G →* Gal k := SemidirectProduct.rightHom.comp l
  have m : ∀ i g h x, (l (g * h)).left i x = (l g).left i x * (l h).left i ((π g)⁻¹ • x) := fun i g h x => by rw [map_mul]; rfl
  have m' : ∀ i g h x, (l' (g * h)).left i x = (l' g).left i x * (l' h).left i ((π g)⁻¹ • x) := fun i g h x => by
    rw [map_mul, show π g = (l' g).right from hr g]; rfl
  have key := fun i => cocycle π (fun g x => (l g).left i x) (fun g x => (l' g).left i x) (m i) (m' i) fun x => by
    let S := (MulAction.stabilizer (Gal k) x).comap π
    have fx : ∀ g : S, (π g)⁻¹ • x = x := fun g => inv_smul_eq_iff.2 (Eq.symm g.2)
    obtain ⟨a, ha⟩ := un S (n i) (MonoidHom.mk' (fun g => (l g).left i x) fun g h => (m i g h x).trans (by rw [fx]))
      (MonoidHom.mk' (fun g => (l' g).left i x) fun g h => (m' i g h x).trans (by rw [fx])) fun g => by
        have := ht g i x.out ((FunctorialityConsequences.fix_iff (π g) x.out x.out).1 (by rw [QuotientGroup.out_eq']; exact fx g))
        rw [QuotientGroup.out_eq'] at this
        exact this
    exact ⟨a, fun g hg => ha ⟨g, hg⟩⟩
  choose a ha using key
  refine ⟨⟨a, 1⟩, rfl, fun g => eq_mul_inv_of_mul_eq (SemidirectProduct.ext (funext fun i => funext fun x => ?_) ?_)⟩
  · have := ha i g x
    rw [show π g = (l' g).right from hr g] at this
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, map_one]
    exact this
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, mul_one, one_mul, hr]

theorem weilImage {M : Type} [Group M] (l : ℂˣ →* M) (j : M) (h1 : j * j = l (-1)) (h2 : ∀ u u' : ℂˣ, (u' : ℂ) = conj (u : ℂ) → j * l u = l u' * j) :
    ∃ S : Subgroup M, ∀ p, p ∈ S ↔ ∃ u, p = l u ∨ p = j * l u := by
  have h3 : ∀ u v, l u * (j * l v) = j * l (star u * v) := fun u v => by
    rw [← mul_assoc, ← h2 (star u) u (by simp), map_mul, mul_assoc]
  have h4 : ∀ u v, j * l u * (j * l v) = l (-1 * (star u * v)) := fun u v => by rw [mul_assoc, h3, ← mul_assoc, h1, ← map_mul]
  refine ⟨⟨⟨⟨{p | ∃ u, p = l u ∨ p = j * l u}, ?_⟩, 1, .inl (map_one l).symm⟩, ?_⟩, fun p => Iff.rfl⟩
  · rintro _ _ ⟨u, rfl | rfl⟩ ⟨v, rfl | rfl⟩
    · exact ⟨_, .inl (map_mul l u v).symm⟩
    · exact ⟨_, .inr (h3 u v)⟩
    · exact ⟨u * v, .inr (by rw [map_mul, mul_assoc])⟩
    · exact ⟨_, .inl (h4 u v)⟩
  · rintro _ ⟨u, rfl | rfl⟩
    · exact ⟨_, .inl (map_inv l u).symm⟩
    · exact ⟨(-1 * star u)⁻¹, .inr (inv_eq_of_mul_eq_one_right (by rw [h4, ← mul_assoc, mul_inv_cancel, map_one]))⟩

theorem trace_conj {n : ℕ} (a b : U n) : (a * b * a⁻¹).val.trace = b.val.trace := by
  rw [Submonoid.coe_mul, Matrix.trace_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]

section
variable {k : Fld} {s : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ} {a : LGroup k E n} (ha : a.right = 1) (g : LGroup k E n)
include ha
theorem conj_right : (a * g * a⁻¹).right = g.right := by simp [ha]
theorem conj_left (i x) : (a * g * a⁻¹).left i x = a.left i x * g.left i x * (a.left i (g.right⁻¹ • x))⁻¹ := by
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.inv_left, ha, inv_one, map_one, one_mul]
  rfl
theorem conj_trace (i) (t : Gal k) (h : (t : GQ)⁻¹ * g.right * t ∈ Gal (E i)) : ((a * g * a⁻¹).left i t).val.trace = (g.left i t).val.trace := by
  rw [conj_left ha, (FunctorialityConsequences.fix_iff g.right t t).2 h, trace_conj]
end

variable {k : Fld} [NumberField k] {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {f : ∀ i, Isob (E i)}

theorem fin_conj (un : St_unitary) {P l l'} (h : IsFin k f P l) (h' : IsFin k f P l') : ∃ a : L k f, a.right = 1 ∧ ∀ g, l' g = a * l g * a⁻¹ :=
  s_shapiro un _ k s E _ l l' (fun g => Subtype.ext ((h g).1.trans (h' g).1.symm)) fun g i t ht => by
    rw [(h g).1] at ht
    exact ((h g).2 i t ht).trans ((h' g).2 i t ht).symm

theorem inf_conj (un : St_unitary) {e l l'} (h : IsInf k f e l) (h' : IsInf k f e l') : ∃ a : L k f, a.right = 1 ∧ ∀ g, l' g = a * l g * a⁻¹ :=
  s_shapiro un _ k s E _ l l' (fun g => (h g).1.trans (h' g).1.symm) fun g i t _ => ((h g).2 i t).trans ((h' g).2 i t).symm

theorem real_conj (un : St_unitary) {e l J l' J'} (h : IsReal k f e l J) (h' : IsReal k f e l' J') :
    ∃ a : L k f, a.right = 1 ∧ J' = a * J * a⁻¹ ∧ ∀ u, l' u = a * l u * a⁻¹ := by
  obtain ⟨S, hS⟩ := weilImage (l.prod l') (J, J') (Prod.ext h.2.2.1 h'.2.2.1) fun u u' hu => Prod.ext (h.2.2.2.1 u u' hu) (h'.2.2.2.1 u u' hu)
  have eJ : J.right = J'.right := Subtype.ext (AlgEquiv.ext fun a => e.injective ((h.2.1 a).trans (h'.2.1 a).symm))
  have r1 : ∀ u, (J * l u).right = J.right := fun u => by rw [SemidirectProduct.mul_right, (h.1 u).1, mul_one]
  have r2 : ∀ u, (J' * l' u).right = J.right := fun u => by rw [SemidirectProduct.mul_right, (h'.1 u).1, mul_one, eJ]
  obtain ⟨a, ha, H⟩ := s_shapiro un S k s E _ ((MonoidHom.fst _ _).comp S.subtype) ((MonoidHom.snd _ _).comp S.subtype) (by
    rintro ⟨p, hp⟩
    obtain ⟨u, rfl | rfl⟩ := (hS p).1 hp
    · exact (h.1 u).1.trans (h'.1 u).1.symm
    · exact (r1 u).trans (r2 u).symm) (by
    rintro ⟨p, hp⟩ i t ht
    obtain ⟨u, rfl | rfl⟩ := (hS p).1 hp
    · exact ((h.1 u).2 i t).trans ((h'.1 u).2 i t).symm
    · have ht' : (t : GQ)⁻¹ * J.right * t ∈ Gal (E i) := by rw [← r1 u]; exact ht
      exact (h.2.2.2.2 u i t ht').trans (h'.2.2.2.2 u i t (by rw [← eJ]; exact ht')).symm)
  exact ⟨a, ha, H ⟨(J, J'), (hS _).2 ⟨1, .inr (by rw [map_one, mul_one])⟩⟩, fun u => H ⟨_, (hS _).2 ⟨u, .inl rfl⟩⟩⟩

theorem real_move {e l J l'} (h : IsReal k f e l J) (h' : IsInf k f e l') {a : L k f} (ha : a.right = 1) (H : ∀ u, l' u = a * l u * a⁻¹) :
    IsReal k f e l' (a * J * a⁻¹) := by
  have e1 : ∀ u, a * J * a⁻¹ * l' u = a * (J * l u) * a⁻¹ := fun u => by rw [H]; group
  refine ⟨h', by rw [conj_right ha]; exact h.2.1, by rw [H, ← h.2.2.1]; group, fun u u' hu => by rw [e1, h.2.2.2.1 u u' hu, H]; group, fun u i t ht => ?_⟩
  rw [conj_right ha] at ht
  rw [e1, conj_trace ha _ i t (by rw [SemidirectProduct.mul_right, (h.1 u).1, mul_one]; exact ht)]
  exact h.2.2.2.2 u i t ht

theorem cont_move {X : Type} [TopologicalSpace X] {S : Set X} {l : X → L k f} {a : L k f} (ha : a.right = 1) (h : ContinuousOn (fun g => (l g).left) S)
    (hr : Continuous fun g => (l g).right) : ContinuousOn (fun g => (a * l g * a⁻¹).left) S := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun x => ?_
  simp only [conj_left ha]
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
  have : DiscreteTopology (Emb k (E i)) := QuotientGroup.discreteTopology ((IntermediateField.fixingSubgroup_isOpen (E i)).preimage continuous_subtype_val)
  have c : Continuous fun g => a.left i (((l g).right⁻¹ * t : Gal k) : Emb k (E i)) :=
    continuous_of_discreteTopology.comp (QuotientGroup.continuous_mk.comp (hr.inv.mul continuous_const))
  exact (continuousOn_const.mul (continuousOn_pi.1 (continuousOn_pi.1 h i) _)).mul c.inv.continuousOn

end MainClauses.ArithmeticGeometry.Lift
