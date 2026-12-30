import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.ActingRings
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations Maass RankTwoForms Half Lam Bundles MeasureTheory Equiv

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tate] {B J I : Type}

omit [AdicField σ K] [Tate] in
theorem IsDiffuse.perm {t : Bop K} {S} (h : IsDiffuse t S) (g : Perm Site) : IsDiffuse (g • t) (g '' S) :=
  let ⟨u, o, l, e⟩ := h.shift
  ⟨h.on_sites.perm g, by simpa using h.norm_le, ⟨g • u.1, g • u.inv, by simp [← smul_mul'], by simp [← smul_mul']⟩, o.perm g,
    by simpa using l, by simpa using congrArg (g • ·) e⟩

def toSymbol {S} (p : MonoidAlgebra (integralOperatorsOn K S) (gaussians (Fin 2 → Clˣ))) : Symbol K S :=
  let e := p.coeff.support.equivFin.symm
  ⟨_, fun k => (p.coeff (e k)).1, fun k => (e k).1.1, fun _ => (p.coeff _).2.1, fun k => (e k).1.2⟩

omit [Tate] in
theorem exists_act {P : Type} [Leaf P] (L : Jets K P) (g : Perm Site) {S} (o : Disjoint (g '' S) L.chart.sites) {y} (k : IsFn ⊥ y) :
    ∃ φ : MonoidAlgebra (integralOperatorsOn K S) (gaussians (Fin 2 → Clˣ)) →+* L.End, (∀ p, (toSymbol p).act L g y = φ p) ∧
      ∀ f a, φ (.single f a) = L.left (g • a.1) * L.fineMul y f.1 := by
  let μ := (MulSemiringAction.toRingHom _ (Bop K) g).restrict (integralOperatorsOn K S) (integralOperatorsOn K (g '' S)) fun a m => ⟨m.1.perm g, by simpa using m.2⟩
  refine ⟨MonoidAlgebra.liftNCRingHom ((leftOn L o).comp μ) (L.fineHom k).toMonoidHom fun a _ => (Jets.Off.of_on (μ a).2.1 o).commute_fine ..,
    fun p => ?_, fun _ _ => MonoidAlgebra.liftNC_single ..⟩
  exact (p.coeff.support.equivFin.symm.sum_comp fun f => L.left (g • (p.coeff f).1) * L.fineMul y f.1.1).trans
    (Finset.sum_coe_sort _ fun f => L.left (g • (p.coeff f).1) * L.fineMul y f.1)

namespace TwistData₂

@[simps] def copies (D : TwistData₂ K B J) (g : I → Perm Site) (h : Pairwise fun a b => Disjoint (g a '' ⋃ k, D.sites k) (g b '' ⋃ k, D.sites k)) (j : J) :
    TwistData₂ K (I × B) I where
  i := D.i
  u b := (D.u b.2).map (g b.1 • ·)
  t a := g a • D.t j
  pencil a := ⟨(D.pencil j).flavour, (a, (D.pencil j).a), (a, (D.pencil j).b), (D.pencil j).n, by simpa using (D.pencil j).ne, (D.pencil j).even⟩
  sites := Sum.elim (fun b => g b.1 '' D.sites (.inl b.2)) fun a => g a '' D.sites (.inr j)
  countable := Sum.forall.2 ⟨fun _ => (D.countable _).image _, fun _ => (D.countable _).image _⟩
  apart := by
    have (a b k l) (n : a = b → k ≠ l) : Disjoint (g a '' D.sites k) (g b '' D.sites l) := by
      obtain rfl | e := eq_or_ne a b
      exacts [Set.disjoint_image_of_injective (g a).injective (D.apart (n rfl)),
        (h e).mono (Set.image_mono (Set.subset_iUnion ..)) (Set.image_mono (Set.subset_iUnion ..))]
    rintro (a | a) (b | b) n <;> exact this _ _ _ _ (by grind)
  sq := D.sq
  on_i := D.on_i
  norm_i := D.norm_i
  isIsogeny b := by
    have := (D.isIsogeny b.2).map (MulSemiringAction.toRingHom _ _ (g b.1))
    rwa [MulSemiringAction.toRingHom_apply, ← scalarOp_const, perm_scalarOp] at this
  on_u b := by simpa using fun a m => (D.on_u b.2 a m).perm (g b.1)
  norm_u b := by simpa using D.norm_u b.2
  diffuse _ := (D.diffuse j).perm _

variable (D : TwistData₂ K (Fin 2) Unit)

omit [Datum] [Tate] in
theorem exists_formulas {E : Type} [Ring E] (Q : B → Pt E) (u : B → Coeffs E) (i t : E) (p : Pencil B) : ∃ (e : B → E) (z : Fin 2 → E),
    ∀ {F : Type} [Ring F] (φ : E →+* F), letI R (b) := ((u b).map φ).point ((Q b).map φ)
    letI m := (R p.a p.flavour).segre ((R p.b p.flavour).turn (φ i ^ p.n))
    (∀ b, φ (e b) = ((Q b).map φ).η - (R b false).η) ∧ ∀ k, φ (z k) = m 0 k + φ t * m 1 k :=
  let R (b) := (u b).point (Q b)
  let m := (R p.a p.flavour).segre ((R p.b p.flavour).turn (i ^ p.n))
  ⟨fun b => (Q b).η - (R b false).η, fun k => m 0 k + t * m 1 k, fun φ => by simp [m, R, Pt.segre_map, Pt.turn_map, ← Coeffs.point_map]⟩

def gaussAt (b : Fin 2) (f : gaussians Clˣ) : gaussians (Fin 2 → Clˣ) := ⟨fun w => f.1 (w b), IsGaussian.comp f.2 (𝕜 := ⊥) (isFn_apply b)⟩

omit [Tate] in
theorem fine_gaussAt {P : Type} [Leaf P] (L : Jets K P) (y b f) : L.fineMul y (gaussAt b f).1 = L.fineMul (y · b) f.1 :=
  Jets.fine_comp (Pi.evalMonoidHom (fun _ => Clˣ) b) _

theorem exists_symbols : ∃ e z : Fin 2 → Symbol K (⋃ k, D.sites k), ∀ {P I : Type} [Leaf P] (L : Jets K P) (g : I → Perm Site) (h)
    (y : I × Fin 2 → P → Clˣ) (a), (∀ b, IsFn ⊥ (y b)) → Disjoint (g a '' ⋃ k, D.sites k) L.chart.sites → ∀ b,
    (e b).act L (g a) (fun z k => y (a, k) z) = (D.copies g h ()).eqn L y (a, b) ∧
    (z b).act L (g a) (fun z k => y (a, k) z) = (D.copies g h ()).z L y a b := by
  obtain ⟨e, z, p⟩ := exists_formulas (E := MonoidAlgebra (integralOperatorsOn K (⋃ k, D.sites k)) (gaussians (Fin 2 → Clˣ)))
    (fun b => gaussPoint.map fun f => .single (gaussAt b f) 1) (fun b => (D.lift b (Set.subset_iUnion ..)).map (MonoidAlgebra.single 1))
    (.single 1 ⟨D.i, D.on_i.mono (Set.empty_subset _), D.norm_i⟩)
    (.single 1 ⟨D.t (), (D.diffuse _).on_sites.mono (Set.subset_iUnion ..), (D.diffuse _).norm_le⟩) (D.pencil ())
  refine ⟨fun b => toSymbol (e b), fun k => toSymbol (z k), fun L g h y a k o b => ?_⟩
  obtain ⟨φ, q, f⟩ := exists_act L (g a) o (y := fun z k => y (a, k) z) (isFn_pi fun _ => k _)
  simp only [q, (p φ).1, (p φ).2, World.coeffs_map_map, Pt.map, f, fine_gaussAt, OneMemClass.coe_one, smul_one, Jets.left_one, one_mul, Jets.fine_one,
    mul_one, D.on_i.fixed (g := g a) nofun]
  exact ⟨rfl, rfl⟩

@[simps sites margin] def toTwist : Twist K :=
  ⟨⋃ k, D.sites k, Set.countable_iUnion D.countable, D.exists_symbols.choose, D.exists_symbols.choose_spec.choose, 6⟩

end TwistData₂
end SteinbergRankThree.Isogeny
