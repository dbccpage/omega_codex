import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.GroundFields
import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.ExtensionToCovers

noncomputable section

namespace SteinbergForms.GroundField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField SteinbergRankThree Filter Topology Sheets
open SteinbergRankThree.Constants (Enlargement)
variable [SteinbergRankThree.Datum] {O : Origin} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝔊 𝔊' : GroundField S 𝒱} {Z Z' : GaussianFoundations.Flow} {Θ : GaussianFoundations.Integers.Theta O.L}
  {N : GaussianFoundations.Integers.Cover Θ Z} {M : GaussianFoundations.Integers.Cover Θ Z'} {φ : Z} {ι : Type} [Finite ι] {X : O.L.Sub ι}
  {k K : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K]

variable (𝔊 N M) in
theorem leg_theta (h : Θ.field X) : 𝔊.leg M X = 𝔊.leg N X :=
  congrArg (𝔊.point ·) (((S.stretches M (M.le h)).congr (.of_forall fun _ => M.apply_eq N.toAbove (by simp) h)).unique (S.stretches N (N.le h)))

variable (𝔊) in
theorem exists_leg_eq {f} (r : Maass.Legs.Restricts M N f) :
    ∃ g, Z'.pos g = 0 ∧ ∀ {ι : Type} [Finite ι] {X : O.L.Sub ι}, N.field X → 𝔊.leg M (M.act g X) = 𝔊.leg N X := by
  obtain ⟨g, e⟩ := N.galExt.conjugate_point ((S.leg M).restrict r.le) (S.leg N) 𝔊.point 𝔊.point fun _ _ _ => 𝔊.leg_theta M N
  obtain ⟨z, h⟩ := r.surjective g
  exact ⟨z, (r.pos_eq z).symm.trans (h ▸ g.2), fun a => by rw [← r.act_eq z a, h]; exact (e a).symm⟩

namespace Typical
variable (h : 𝔊.Typical N φ)
include h

variable (M) in
def leg : PartialFieldEmb M.field 𝔊.K := (𝔊.leg M).toPartialFieldEmb fun _ _ X Y a b => by
  have e {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) {X} (m : Θ.field X) :=
    (𝔊.leg M).map_map_of_rk f (M.le m) (by rw [𝔊.leg_theta N M m, h.rk_map f (N.le m)])
  have := Reduction.Primes.Fills.exc_value_eq (N := M)
    (x := ⟨fun X => 𝔊.leg M X, M.act.constants_le, (𝔊.leg M).rk_eq, (𝔊.leg M).le_comap, (𝔊.leg M).map_perm, fun f _ n => e f (Θ.constants_le n)⟩)
    (fun _ _ X Y x y top => by
      have x := Reduction.Primes.expr_le x; have y := Θ.constants_le y
      simpa [(𝔊.leg M).map_prod (M.le x) (M.le y), ← Lin.Sub.sup_eq_map, top] using (e (.fst + .snd) (Θ.field.prod x y)).symm) a b
  simpa [exc, (𝔊.leg M).rk_eq b] using this.ge

@[simp] theorem leg_apply : h.leg M X = 𝔊.leg M X := rfl
@[simp] theorem toPPoint_leg : (h.leg M).toPPoint = 𝔊.leg M := rfl

theorem dilates : ScalesOrdersByNorm N (h.leg N) φ := h.contracts h.frobenius h.pos

theorem exists_emb (𝓔 : Enlargement M k K) (𝓒 : 𝔊.Contains 𝓔.base) :
    ∃ i : SitedFieldEmbedding K 𝔊.K, i.comp 𝓔.const = 𝓒.emb ∧ ∀ (ι : Type) [Finite ι] (A : O.L.Sub ι), M.field A → i (𝓔.old A) = 𝔊.leg M A := by
  refine exists_emb_of_theta 𝓔 (h.leg M).toPPoint 𝓒.emb (fun _ _ X Y a b =>
    (((h.leg M).rk_eq (M.le (Θ.field.sup a b))).symm.trans (congrArg rk ((h.leg M).map_sup (M.le a) (M.le b)))).le) fun ι _ A a Y => ?_
  obtain ⟨_, _, _, 𝓕, base⟩ := Constants.exists_enlargement N 𝓔.base
  obtain ⟨j, r⟩ := Valuations.exists_residue 𝓒.trivialValuation
  rw [toPPoint_leg, 𝔊.leg_theta N M a]
  refine (Valuations.rk_inf_eq 𝓕 (e := h.leg N) (ρ := red) (fun _ _ _ n => by rw [base, 𝓒.emb_base n]; exact 𝔊.leg_neutral N n) (by simp [r])
    (fun _ => Maass.Legs.ConstantOrbits.const _ h.frobenius.length h.frobenius.unramified) (N.le a) Y).trans ?_
  obtain ⟨_, _, _, 𝓖, e⟩ := Constants.exists_enlargement Θ.cover 𝓔.base
  have {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {K : Lin} [Tensor K] [Complete K] (𝓕 : Enlargement N k K) (b : 𝓕.base = 𝓔.base) :
      rk (𝓕.old A ⊓ 𝓕.const Y) = rk (𝓖.old A ⊓ 𝓖.const Y) := by
    obtain ⟨i, c, -, o⟩ := 𝓖.exists_hom 𝓕 (f := Z.toLine.1) ⟨N.le, Z.toLine.surjective, fun _ => rfl, fun _ _ => Θ.cover.apply_eq N.toAbove rfl⟩ (.id k)
      (by simp [e, b])
    rw [← i.rk_eq, Hom.map_inf, o _ _ a, ← SitedFieldEmbedding.comp_apply, c]; rfl
  exact (this 𝓕 base).trans (this 𝓔 rfl).symm

theorem map (f : 𝔊.Hom 𝔊') : 𝔊'.Typical N φ :=
  have t : Translates (h.leg N) (𝔊'.leg N) 1 1 := ⟨one_pos, fun g X a p => by
    rw [N.act.one_apply a, ← f.isScalingEmbedding₂.test_eq _ _ p]; exact congrArg _ (f.map_hat _).symm⟩
  ⟨h.pos, by simpa using t.hasFrobenius h.frobenius, h.contracts, fun f _ => t.rk_map f⟩
end Typical

theorem Typical.isFrob [Sheaves O.L] [Places O.L] {N : GaussianFoundations.Integers.Cover O.codes.Θ Z} (h : 𝔊.Typical N φ) {F : Type} [Field F] [NumberField F] {i}
    {𝔭 : Ideles.Place F} {Λ : LanglandsGroupTheory.Labels N F} {p : Nat.Primes} {Q} (e : ℓ = p.1) (one : (Ideles.pnorm 𝔭).Prime) (m : φ ∈ frobeniusAt N i Q p 𝔭)
    (q : ∀ x, Q x → ∀ 𝔭, Maass.Legs.Selects O.codes.Θ.primes (RayClassTheory.primeDiv O.W i) x.1 x.2 𝔭 →
      ∀ θ ∈ N.act.periods x.2, Z.pos θ = Real.log x.1 → ∃ u : Λ.group, u = θ ^ LanglandsGroupTheory.primeDegree 𝔭 ∧ Λ.IsFrob 𝔭 u) : ∃ m, Λ.IsFrob 𝔭 ⟨φ, m⟩ := by
  have d : LanglandsGroupTheory.primeDegree 𝔭 = 1 := ArithmeticFunction.cardFactors_apply_prime one
  obtain ⟨_, _, -, s, -⟩ := closure_nonempty_iff.1 ⟨_, m⟩
  obtain ⟨u, c, rfl⟩ := closure_minimal (t := Subtype.val '' {u : Λ.group | LanglandsGroupTheory.toClassFlow (Λ.cls u) = LanglandsGroupTheory.toClassFlow ↑(Ideles.primeClass 𝔭)})
    (by rintro z ⟨v, a, s, per, pos⟩; exact (q _ a 𝔭 s z per pos).imp fun u k => ⟨congrArg _ k.2.cls, by simpa [d] using k.1⟩)
    ((Λ.group.isClosed_of_isOpen Λ.isOpen).isClosedMap_subtype_val _ (isClosed_eq (LanglandsGroupTheory.toClassFlow.comp Λ.cls).continuous continuous_const)) m
  exact ⟨u.2, LanglandsGroupTheory.injective_toClassFlow c, p, u, s.mem, ⟨e ▸ h.pos, _, _, _, h.frobenius.period, e ▸ h.pos ▸ h.frobenius.length⟩, by simp [d]⟩

end SteinbergForms.GroundField
