import Gln.GaussianModel.SteinbergRankThree.Shimura.ReciprocityLaw
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Main
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Twist
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.Main
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Statement
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Existence
import Gln.GaussianModel.SteinbergRankThree.Line.Diagonals.Main

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Maass.Adic Half Filter Module

theorem exists_algEquiv_of_normal {F C : Type} [Field F] [Algebra ℚ F] [Normal ℚ F] [Field C] [CharZero C] (f g : F →+* C) :
    ∃ γ : F ≃ₐ[ℚ] F, ∀ a, f (γ a) = g a := by
  let _ := f.toAlgebra
  have : IsScalarTower ℚ F C := .of_algebraMap_eq' (Subsingleton.elim ..)
  exact ⟨g.toRatAlgHom.restrictNormal' F, g.toRatAlgHom.restrictNormal_commutes F⟩

variable [Datum] {Z : Flow} {W : Weil Z} {H : Subgroup Z} {p : ℕ} [Fact p.Prime]

theorem Weil.Local.le_group (𝒟 : W.Local p H) (j : E →+* ℚ_[p]) : H ≤ (W.artin embE).group := fun z m =>
  let ⟨γ, e⟩ := exists_algEquiv_of_normal ((algebraMap ℚ_[p] (PadicAlgCl p)).comp j) (𝒟.emb.comp embE)
  (Artin.mem_group _).2 ⟨_, 𝒟.artin (j := j.comp (γ : E →+* E)) (fun a => (e a).symm) ⟨z, m⟩⟩

namespace Special
variable (x : Special) {𝕜 : Coef} (h : ∀ i, x.pt.vec i ∈ 𝕜)

include h in
theorem eig_mem (a) : x.eig a ∈ 𝕜.field := by
  have := x.form_incl a 2
  rw [x.pt.vec_two, mul_one, Hs.form_apply] at this
  exact this ▸ sum_mem fun i _ => 𝕜.field.smul_mem (h i)

@[simps base] def embedding : Line.Embedding x.prime 𝕜.field :=
  ⟨x.eig.codRestrict 𝕜.field (x.eig_mem h), ℓ, Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt, x.norm_eig⟩

@[simp] theorem coe_embedding_pos (a) : ((x.embedding h).pos a : Cl) = x.eig a := rfl

end Special

variable {L K : Lin} [World L] [Tensor K]

theorem Weil.isInert [Sheaves L] [Places L] {Θ : Integers.Theta L} {N : Cover Θ Z} (l : W.IsLocal N) (x : Special) {d d'} (t : (W.artin embE).IsTrue N d)
    (t' : (W.artin x.emb).IsTrue N d') : Line.IsInert N (W.artin x.emb) x.prime := by
  have le : (W.artin x.emb).group ≤ (W.artin embE).group := iSup_group (W := W) ▸ le_iSup (fun x : Special => (W.artin x.emb).group) x
  refine ⟨ℓ, _, Fact.out, normal_group, le, ?_, fun _ _ y h => (l y ℓ h).elim (·.le_group embL)⟩
  have : IsScalarTower ℚ E x.F := .of_algebraMap_eq' (Subsingleton.elim ..)
  have := Subgroup.relIndex_mul_index le
  rw [t.index, t'.index, ← finrank_mul_finrank ℚ E x.F, x.finrank, mul_comm, mul_right_inj' finrank_pos.ne'] at this
  rw [this, x.pnorm_prime]

omit [Datum] in
theorem Line.LawOver.exists_ample {F : Type} [Field F] [NumberField F] {v : Ideles.Place F} {Θ : Integers.Theta L} {N : Cover Θ Z} {𝔽 : SmallField N}
    {emb : PartialFieldEmb 𝔽.field K} {C} {A : Artin Z F} (h : LawOver (v := v) C 𝔽 emb A) :
    ∃ 𝒰, Line.Ample 𝒰 ∧ ∀ z t, A.ActsAs z t → Carries C 𝒰 (emb.toSitedFieldEmbedding.comp (𝔽.action z)) (Real.exp (Z.pos z)) t := by
  refine ⟨{U | ∀ z t, A.ActsAs z t → Carries C {U} (emb.toSitedFieldEmbedding.comp (𝔽.action z)) (Z.exp z) t}, fun w pos R r => ?_, fun z t a U k => k z t a U rfl⟩
  obtain ⟨U, rfl, d, mem, e⟩ := h w pos R r
  refine ⟨⟨fun B => 𝔽.field.toLin (U.K B), U.width, U.unit, U.sites, U.unit_pos, U.countable, fun B => 𝔽.field.toLin.on (mem B) (U.on_K B),
    fun B => (𝔽.field.toLin.rk_eq (mem B)).trans (U.rk_K B), fun A B => by rw [U.K_sup, 𝔽.field.toLin.map_inf (mem A) (mem B)]⟩, ?_, rfl, d⟩
  rintro z t a _ rfl
  simpa [mem] using e z t a

omit [Datum] in
theorem Line.isLevel_outer {F : Type} [Field F] [NumberField F] (v : Ideles.Place F) (τ : Scale) {𝒱 : Ultrafilter ℕ} (h : (𝒱 : Filter ℕ) ≤ atTop) :
    IsLevel v (τ.outer 𝒱) (·.1) :=
  ⟨tendsto_natCast_atTop_atTop.comp fun _ m => Scale.eventually_outer.2 (Eventually.mono (h m) fun _ k => .of_forall fun _ => k),
    Scale.poly_outer τ 𝒱 (Ideles.pnorm v ^ ·)⟩

variable [Sheaves L] [Places L] {τ : Scale} {𝓦 : AllFields τ L} {L' : Lin} [World L'] {𝒯 𝒱 : Ultrafilter ℕ} {e : ℕ → ℕ+}
  {Λ : ModelUltralimit 𝒯 (fun _ => L) (fun t => e t) L'}

structure Deep.Rational [Complete K] [AdicAction ((τ.stretch 𝒯 e).outer 𝒱) K] (𝔇 : Deep (.stretch Λ fun _ => 𝓦) 𝒱 K) {Θ : Integers.Theta L}
    {N : Cover Θ Z} (𝔽 : SmallField N) where
  ψ : PartialFieldEmb N.field L'
  stretches : Stretches N Λ ψ
  emb : SitedFieldEmbedding 𝔽.field.lin K
  emb_eq {ι : Type} [Finite ι] (X : 𝔽.field.lin.Sub ι) : emb X = 𝔇.hat (udiag 𝒱 L' (ψ (𝔽.field.incl X)))
  W : Weil Z
  isLocal : W.IsLocal N
  isEuler : W.IsEuler N
  γ : GalQ
  isTrue {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) : (W.artin i).IsTrue N (RayClassTheory.primeDiv 𝓦 ((γ : Qbar →+* Qbar).comp i))
  lines : W.HasLines 𝔽.action emb

variable (Λ 𝒱) in
theorem Deep.eventually_rational [Line.SmallLaws] [Integers.Large L] [HasReadings L] (𝒢 : RayClassTheory.Ground 𝓦) :
    ∀ᶠ N in Legs.covers 𝒢.Θ, ∀ ψ, Stretches N.2 Λ ψ → ∀ᶠ 𝔽 : SmallField N.2 in atTop, ∃ s : Set (RankTest L'), s.Countable ∧
      ∀ ⦃K : Lin⦄ [Tensor K] [Complete K] [IsRich K] [AdicAction ((τ.stretch 𝒯 e).outer 𝒱) K] (𝔇 : Deep (.stretch Λ fun _ => 𝓦) 𝒱 K),
        KeepsRanks (fun X => 𝔇.hat (udiag 𝒱 L' X)) s → Nonempty (𝔇.Rational 𝔽) := by
  filter_upwards [Weil.eventually_isTrue 𝒢, Weil.eventually_isEuler 𝒢.hasNumberFields,
    eventually_countable_forall.2 fun a : Σ x : Special, x.F →+* Qbar => Line.SmallLaws.out a.1.prime a.2 𝒢.Θ 𝓦 Λ 𝒱] with N ⟨W, t⟩ loc law ψ st
  have l γ := loc (W.twist γ) fun F _ _ _ => ⟨_, t F _⟩
  choose s count law using fun a : {a : Σ x : Special, x.F →+* Qbar // Line.IsInert N.2 (W.artin a.2) a.1.prime} => law a _ ψ (t _ _) a.2 st
  filter_upwards [eventually_countable_forall.2 law] with 𝔽 law
  obtain ⟨r, c, mem, general⟩ := 𝔽.exists_partialFieldEmb_of_keepsRanks
  refine ⟨(⋃ a, s a) ∪ (fun t => ⟨_, _, t.2.2.1, ψ t.2.2.2⟩) '' r, (Set.countable_iUnion count).union (c.image _), fun K _ _ _ _ 𝔇 keeps => ?_⟩
  obtain ⟨γ, num⟩ := exists_algEquiv_of_normal 𝔇.num qbar
  obtain ⟨emb, eq⟩ := general ((𝔇.hat.toPPoint ⊤).comp ((udiag 𝒱 L').compPartialFieldEmb (ψ.restrict 𝔽.le)).toPPoint fun _ _ _ _ => trivial) fun t m =>
    le_trans (by rw [← ψ.map_map _ (𝔽.le (mem t m)), ψ.rk_eq (N.2.field.map (𝔽.le (mem t m)))]) (keeps _ (.inr ⟨t, m, rfl⟩))
  refine ⟨⟨ψ, st, emb.toSitedFieldEmbedding, fun X => by rw [PartialFieldEmb.toFEmb_apply, eq]; rfl, W.twist γ, (l γ).isLocal, l γ, γ, fun _ => t _ _, fun x => ?_⟩⟩
  obtain ⟨𝕜, h⟩ := Coef.exists_subset (Set.finite_range x.pt.vec)
  let Q := x.embedding (Set.range_subset_iff.1 h)
  obtain ⟨C, line, full⟩ := Line.Lines.exists_line Q (adic K 𝕜) (Line.isLevel_outer _ _ 𝔇.free)
  obtain ⟨𝒰, u⟩ := (law ⟨⟨x, (γ : Qbar →+* Qbar).comp x.emb⟩, Weil.isInert (l γ).isLocal x (t _ _) (t _ _)⟩ 𝔇 emb
    (fun t m => keeps t (.inl (Set.mem_iUnion_of_mem _ m))) (fun _ _ X _ => eq X) (by simp [num, Special.emb, Q]) line full).exists_ample
  exact ⟨𝕜, Q, _, C, 𝒰, fun _ => rfl, line, full, u⟩

end SteinbergRankThree
