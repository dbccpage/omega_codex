import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.ImageField
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Rescale

noncomputable section
namespace RankTwoForms.Arithmetic.ArithmeticSynthesis
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K K' Ω Ω' : Lin} [Tensor K] [Tensor K'] [Tensor Ω] [Tensor Ω']

theorem exists_of_rel (r : ∀ {ι : Type} [Finite ι], K.Sub ι → Ω.Sub ι → Prop) (total : ∀ (ι : Type) [Finite ι] (X : K.Sub ι), ∃ Y, r X Y)
    (inf : ∀ {ι : Type} [Finite ι] {X X' : K.Sub ι} {Y Y'}, r X Y → r X' Y' → r (X ⊓ X') (Y ⊓ Y'))
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y}, r X Y → r (X.map f) (Y.map f))
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y}, r X Y → r (X.comap f) (Y.comap f))
    (copy : ∀ {ι : Type} [Finite ι] g {X : K.Sub ι} {Y}, r X Y → r (perm g X) (perm g Y))
    (rank : ∀ {ι : Type} [Finite ι] {X : K.Sub ι} {Y}, r X Y → rk Y = rk X) :
    ∃ σ : SitedFieldEmbedding K Ω, ∀ {ι : Type} [Finite ι] {X : K.Sub ι} {Y}, r X Y → σ X = Y := by
  choose φ h using total
  have le {ι : Type} [Finite ι] {X : K.Sub ι} {Y Y'} (a : r X Y) (b : r X Y') : Y ≤ Y' := by
    rw [← excess_eq_zero₂, excess_eq_rank_sub_rank_inf₂, rank a, rank (inf a b)]; simp
  have eq {ι : Type} [Finite ι] {X : K.Sub ι} {Y} (a : r X Y) : φ ι X = Y := (le (h ι X) a).antisymm (le a (h ι X))
  exact ⟨⟨⟨.mk' (φ _) (fun _ _ => eq (inf (h ..) (h ..))) (fun f _ => eq (map f (h ..))) fun f _ => eq (comap f (h ..)), fun _ => rank (h ..)⟩,
    fun g _ => eq (copy g (h ..))⟩, eq⟩

def Onto (x : Point K Ω) : Prop := ∀ (ι : Type) [Finite ι], DenseRange fun X : K.Sub ι => x X

def HaveEqualRanks (x : Point K Ω) (y : Point K Ω') : Prop :=
  ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X : K.Sub ι), rk ((y X).map f) = rk ((x X).map f)

theorem exists_partialFieldEmb (x : Point K Ω) {F : SubField K}
    (h : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) {X}, F X → rk (X.map f) ≤ rk ((x X).map f)) :
    ∃ σ : PartialFieldEmb F Ω, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), σ X = x X :=
  ⟨(x.toPPoint F).toPartialFieldEmb fun _ _ _ _ a b => by simpa [← Lin.Sub.sup_eq_map] using h (.fst + .snd) (F.toClass.prod a b), fun _ => rfl⟩

namespace Onto
variable {x : Point K Ω} (d : Onto x)
include d

theorem ext {y z : Point Ω Ω'} (h : ∀ (ι : Type) [Finite ι] (X : K.Sub ι), y (x X) = z (x X)) : y = z :=
  Point.ext fun ι _ Y => (d ι).induction_on Y (isClosed_eq y.continuous z.continuous) (h ι)

theorem exists_point [Complete Ω'] (y : Point K Ω')
    (h : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X : K.Sub ι), rk ((y X).map f) ≤ rk ((x X).map f)) :
    ∃ z : Point Ω Ω', ∀ {ι : Type} [Finite ι] (X : K.Sub ι), z (x X) = y X := by
  have le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X Y) : exc ((y X).map f) (y Y) ≤ exc ((x X).map f) (x Y) := by
    have := h (f.comp .fst + .snd) (X.prod Y)
    rw [Lax.map_prod, Lax.map_prod, map_prod_comp_add, map_prod_comp_add] at this
    simpa [exc] using this
  have ex (ι : Type) [Finite ι] : ∃ z : Ω.Sub ι → Ω'.Sub ι, Continuous z ∧ ∀ X, z (x X) = y X := by
    have lip (X Y : K.Sub ι) : dist (y X) (y Y) ≤ dist (x X) (x Y) := by simpa [dist_eq_excess_add_excess] using add_le_add (le 1 X Y) (le 1 Y X)
    choose r e using fun Y : Set.range fun X : K.Sub ι => x X => Y.2
    beta_reduce at e
    have c : UniformContinuous fun Y => y (r Y) := (LipschitzWith.mk_one fun _ _ => by grw [lip, e, e]; rfl).uniformContinuous
    refine ⟨_, (Dense.uniformContinuous_extend (d ι) c).continuous, fun X => (Dense.extend_of_ind (d ι) c ⟨_, X, rfl⟩).trans ?_⟩
    exact dist_le_zero.1 (by grw [lip, e, dist_self])
  choose z c e using ex
  have le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (p : Ω.Sub ι × Ω.Sub κ) : exc ((z ι p.1).map f) (z κ p.2) ≤ exc (p.1.map f) p.2 :=
    have := c ι; have := c κ
    ((d ι).prodMap (d κ)).induction_on p (isClosed_le (by fun_prop) (by fun_prop)) fun p => by simpa [e] using le f p.1 p.2
  refine ⟨⟨⟨⟨z _, @fun ι _ => by simpa using e ι ⊤, @fun ι _ => by simpa using e ι ⊥, fun {_ _ _ _ f X Y} l => ?_⟩, fun {ι} _ Y => ?_⟩, fun {ι} _ g Y => ?_⟩, e _⟩
  · rw [← map_le_iff, ← excess_eq_zero₂] at l ⊢
    exact ((le f (X, Y)).trans l.le).antisymm (by simp)
  all_goals have := c ι; exact (d ι).induction_on Y (isClosed_eq (by dsimp only; fun_prop) (by (try dsimp only); fun_prop)) (by simp [e, ← Point.map_perm])

theorem exists_emb [Complete Ω'] {y : Point K Ω'} (h : HaveEqualRanks x y) : ∃ σ : SitedFieldEmbedding Ω Ω', ∀ {ι : Type} [Finite ι] (X : K.Sub ι), σ (x X) = y X := by
  obtain ⟨z, e⟩ := d.exists_point y fun _ _ _ _ f X => (h f X).le
  obtain ⟨σ, s⟩ := exists_partialFieldEmb z (F := ⊤) fun ι _ _ _ f Y _ => (d ι).induction_on Y (isClosed_le (by fun_prop) (by fun_prop)) fun X => by rw [e, h]
  exact ⟨σ.total, fun X => (s _).trans (e X)⟩

end Onto

theorem exists_image [Complete K] [Complete K'] [Complete Ω] (x : Point K Ω) (u : SitedFieldEmbedding K' K) {k : SubField K} (r : k.Rich) (l : k ≤ u.range)
    (o : u.range ≤ old k) (σ : PartialFieldEmb k Ω) (h : ∀ {ι : Type} [Finite ι] (X : K.Sub ι), k X → σ X = x X) :
    ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (y : Point K' N) (e : SitedFieldEmbedding N Ω), Onto y ∧
      ∀ {ι : Type} [Finite ι] (X : K'.Sub ι), e (y X) = x (u X) := by
  have e : (x.toPPoint u.range).Extends σ := ⟨l, fun m => (h _ m).symm⟩
  let V := e.values r o
  let y := (V.toLin.toPPoint.comp (x.toPPoint u.range) fun _ _ _ => e.values_self r o).after u fun _ _ => u.range_self
  have eq {ι : Type} [Finite ι] (X : K'.Sub ι) : V.incl (y X) = x (u X) := V.incl_toLin (e.values_self r o (u.range_self X))
  refine ⟨V.lin, inferInstance, inferInstance, (e.rich_valueField r o).isRich_lin, y, V.incl, fun ι _ Y => ?_, eq⟩
  rw [V.incl.isometry.isEmbedding.closure_eq_preimage_closure_image]
  refine closure_mono ?_ ((e.values_iff r o).1 (V.incl_mem Y))
  rintro _ ⟨_, ⟨X, -, rfl⟩, rfl⟩
  exact ⟨_, ⟨X, rfl⟩, eq X⟩

end RankTwoForms.Arithmetic.ArithmeticSynthesis
