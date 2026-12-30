import Gln.Results.Clauses.AbelianVarieties.Modularity.Steps
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.AdicRepresentations
import Gln.Results.Clauses.EtaleCohomology.Automorphy.CommonIsobaricSum
import Gln.Results.Clauses.AbelianVarieties.Representations.DirectSums
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.BrauerNesbitt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField IsDedekindDomain Filter Polynomial Matrix

namespace MainClauses.ArithmeticGeometry.AbelianModularity

open MainClauses.AbelianCuspForms (Pair Rep Constituent GaloisGroup IsBlockSum IsSum WeilOfWeightOne)
open CharactersWithLocalConditions (Fld Qb)
open IsobaricReciprocityDirectSums (fam)

namespace Galois

theorem compositum {L : Type} [Field L] [CharZero L] {r : ℕ} (E : Fin r → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] (j : ∀ i, E i →+* L) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (ψ : M →+* L) (ι : ∀ i, E i →+* M), ∀ i, ψ.comp (ι i) = j i := by
  let F : Fin r → IntermediateField ℚ L := fun i => (j i).toRatAlgHom.fieldRange
  have fin (i : Fin r) : FiniteDimensional ℚ (F i) := (AlgEquiv.ofInjectiveField (j i).toRatAlgHom).toLinearEquiv.finiteDimensional
  have : NumberField (⨆ i, F i : IntermediateField ℚ L) := { to_finiteDimensional := inferInstance }
  exact ⟨(⨆ i, F i : IntermediateField ℚ L), inferInstance, this, (⨆ i, F i).val.toRingHom,
    fun i => (j i).codRestrict (⨆ i, F i : IntermediateField ℚ L) fun a => le_iSup F i ⟨a, rfl⟩, fun i => rfl⟩

theorem exists_lift {E M : Type} [Field E] [Field M] (ι : E →+* M) (P : E[X]) :
    ∃ Q : (𝓞 M)[X], (∀ i, IsIntegral ℤ (P.coeff i)) → Q.map (algebraMap _ M) = P.map ι := by
  by_cases h : ∀ i, IsIntegral ℤ (P.coeff i)
  · obtain ⟨Q, e⟩ := (mem_lifts (f := algebraMap (𝓞 M) M) (P.map ι)).1 ((lifts_iff_coeff_lifts _).2 fun i =>
      ⟨⟨ι (P.coeff i), (h i).map ι.toIntAlgHom⟩, (coeff_map ι i).symm⟩)
    exact ⟨Q, fun _ => e⟩
  · exact ⟨0, fun a => (h a).elim⟩

theorem exists_equiv {α : Type*} {r r' : ℕ} (a : Fin r → α) (b : Fin r' → α) (h : Finset.univ.val.map a = Finset.univ.val.map b) :
    ∃ e : Fin r ≃ Fin r', ∀ i, b (e i) = a i := by
  classical
  have card (x : α) : Fintype.card {i // a i = x} = Fintype.card {i // b i = x} := by
    have := congrArg (Multiset.count x) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [@eq_comm _ x] at this
    exact this
  exact ⟨_, Equiv.ofFiberEquiv_map fun x => Fintype.equivOfCardEq (card x)⟩

theorem isBlockSum_conj {G F I : Type} [Field F] {n : ℕ} {d : I → ℕ} {t b : G → GL (Fin n) F} {s : ∀ i, G → GL (Fin (d i)) F} (S : GL (Fin n) F)
    (h : ∀ g, b g = S * t g * S⁻¹) (sum : IsBlockSum b s) : IsBlockSum t s := by
  obtain ⟨j, e⟩ := sum
  refine ⟨(Matrix.GeneralLinearGroup.toLin S).toLinearEquiv.trans j, fun g x i => ?_⟩
  show j (S.val *ᵥ (t g).val *ᵥ x) i = _ *ᵥ j (S.val *ᵥ x) i
  rw [← e, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, h, inv_mul_cancel_right]

theorem semisimple_of_irreducible {G F : Type} [Field F] {n : ℕ} {t : G → GL (Fin n) F} (h : MainClauses.AbelianCuspForms.Irreducible t) : MainClauses.AbelianCuspForms.Semisimple t := fun V st => by
  rcases h.2 V st with rfl | rfl
  · exact ⟨⊤, fun _ _ _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, fun g x hx => by rw [(Submodule.mem_bot _).1 hx, mulVec_zero]; exact zero_mem _, isCompl_top_bot⟩

variable {k : Fld} [NumberField k] {ℓ m r : ℕ} [Fact ℓ.Prime] (c : Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) {t : Rep k ℓ m}

theorem charpoly_dual (t : Rep k ℓ m) (g) : (dual t.toMonoidHom g⁻¹).val.charpoly = (t g).val.charpoly := by
  rw [DualFunctionalEquation.dual_val_eq, inv_inv, charpoly_transpose]
  rfl

theorem continuous_dual (t : Rep k ℓ m) : Continuous (dual t.toMonoidHom) := by
  have val : Continuous fun x => (dual t.toMonoidHom x).val := by
    rw [funext (DualFunctionalEquation.dual_val_eq t.toMonoidHom)]
    exact (Units.continuous_val.comp (t.continuous.comp continuous_inv)).matrix_transpose
  refine Units.continuous_iff.2 ⟨val, ?_⟩
  simp only [← map_inv]
  exact val.comp continuous_inv

theorem cohomology_comp (t : Rep k ℓ m) : (cohomology c t.toMonoidHom).comp c.autCongr.symm.toMonoidHom = dual t.toMonoidHom :=
  MonoidHom.ext fun g => congrArg (dual t.toMonoidHom) (c.autCongr.apply_symm_apply g)

theorem hasPolynomial_autCongr {v Q} (h : MainClauses.AbelianCuspForms.HasPolynomial t v Q) : Projector.HasPolynomial (cohomology c t.toMonoidHom) v Q := by
  intro 𝔓 max lies
  let f : 𝓞 (AlgebraicClosure k) ≃ₐ[𝓞 k] 𝓞 Qb := RingOfIntegers.mapAlgEquiv c.symm
  have smul (g : Gal(Qb/k)) (x) : f (c.autCongr g • x) = g • f x := RingOfIntegers.ext (c.symm_apply_apply (g (c.symm x)))
  have H := h (𝔓.comap f) inferInstance inferInstance
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · have := (H (c.autCongr g)).1 fun x => Ideal.mem_comap.2 (by rw [map_sub, smul]; exact hg (f x))
    exact (congrArg (inverseTranspose _ _) this).trans (map_one _)
  · have := (H (c.autCongr g)).2 fun x => Ideal.mem_comap.2 (by rw [map_sub, map_pow, smul]; exact hg (f x))
    rw [← charpoly_dual, ← map_inv c.autCongr] at this
    exact this

theorem semisimple_cohomology (h : MainClauses.AbelianCuspForms.Semisimple t) : IsSemisimple (cohomology c t.toMonoidHom) := fun W st => by
  obtain ⟨W', a, b⟩ := Dict.isSemisimple_dual (τ := t.toMonoidHom) h W fun g => by
    obtain ⟨g, rfl⟩ := c.autCongr.surjective g
    exact st g
  exact ⟨W', fun g => a _, b⟩

variable {σ} in
theorem matches_sum {n : Fin r → ℕ} {s : ∀ i, Rep k ℓ (n i)} {ρ : Fin r → AutomorphicTensorProduct.CF k} (sum : IsBlockSum t fun i => s i)
    (h : ∀ i, Matches σ (dual (s i).toMonoidHom) {ρ i}) : Matches σ (dual t.toMonoidHom) (fam ρ) := by
  have S := ((MainClauses.AbelianCuspForms.block_sum _ _ _ n).2 _ _ _ sum).2.2.2
  filter_upwards [eventually_all.2 h] with v h
  refine ⟨IsobaricReciprocityDirectSums.forall_fam.2 fun i => (h i).1 _ (Multiset.mem_singleton_self _), fun 𝔓 max lies g acts => ?_⟩
  rw [charpoly_dual, (S g).1, Polynomial.map_prod, roots_prod _ _
    (Finset.prod_ne_zero_iff.2 fun i _ => ((charpoly_monic _).map _).ne_zero), AutomorphicTensorProduct.satI, IsobaricReciprocityDirectSums.bind_fam]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (h i).2 𝔓 max lies g acts
  rw [charpoly_dual, AutomorphicTensorProduct.satI, Multiset.singleton_bind] at this
  exact this

include c in
theorem matches_of {P : Pair k ℂ} {π : AutomorphicTensorProduct.CF k} (h : AtEveryPlace P π) : (∃ (n d : ℕ) (t : Rep k ℓ n), Constituent P.A (fun e => σ.symm (P.φ e)) d t) ∧
    ∀ n d (t : Rep k ℓ n), Constituent P.A (fun e => σ.symm (P.φ e)) d t → Matches σ (dual t.toMonoidHom) {motivic π} := by
  obtain ⟨U, D, -, -, H⟩ := h
  obtain ⟨d, ⟨t₀, a₀⟩, u, g⟩ := H ℓ σ
  refine ⟨⟨_, d, t₀, a₀⟩, fun n d' t a => ?_⟩
  obtain ⟨rfl, rfl⟩ := u n d' t a
  rw [← cohomology_comp c]
  exact (g c t a).1.main.satake

def up (P : Pair k (PadicAlgCl ℓ)) : Pair k ℂ := conjugate P (σ.toRingHom.comp P.E.subtype)

include c in
theorem form (C : Correspondence k) (P : Pair k (PadicAlgCl ℓ)) : ∃ π, Belongs (up σ P) π ∧ (∃ (n d : ℕ) (t : Rep k ℓ n), Constituent P.A P.φ d t) ∧
    ∀ n d (t : Rep k ℓ n), Constituent P.A P.φ d t → Matches σ (dual t.toMonoidHom) {motivic π} := by
  obtain ⟨π, b, -⟩ := C.automorphic (up σ P)
  have := matches_of c σ (C.everyPlace _ _ b)
  rw [show (fun e => σ.symm ((up σ P).φ e)) = P.φ from funext fun e => σ.symm_apply_apply _] at this
  exact ⟨π, b, this⟩

include c in
theorem exists_sum (S : St_system) (M : St_members) (C : Correspondence k) (ss : MainClauses.AbelianCuspForms.Semisimple t) (w : WeilOfWeightOne t) :
    ∃ (r : ℕ) (P : Fin r → Pair k (PadicAlgCl ℓ)), IsSum t P := by
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
  obtain ⟨E, _, _, j, Q, h⟩ := w
  have weil : IsWeil fun v => (Q v).map (algebraMap _ E) := h.mono fun v a =>
    ⟨fun i => by rw [coeff_map]; exact RingOfIntegers.isIntegral_coe _, fun e => by rw [Polynomial.map_map]; exact a.2 e⟩
  have mem : IsMember (fun v => (Q v).map (algebraMap _ E)) j (cohomology c t.toMonoidHom) :=
    ⟨(continuous_dual t).comp (ReciprocityAllWeights.EtaleCohomologyOfVarieties.continuous_autCongr_symm c.symm), semisimple_cohomology c ss, h.mono fun v a => by
      rw [Polynomial.map_map]; exact hasPolynomial_autCongr c a.1⟩
  obtain ⟨B, U, D, L, G⟩ := S k E (σ.toRingHom.comp j) m _ weil ℓ j _ mem
  have G := (G ℓ c σ j _ (fun _ => rfl) mem).main
  have mt := G.satake
  rw [cohomology_comp] at mt
  have members := (M k).2 ℓ σ m _ B G.compatible fun e h a => by
    rw [(G.compatible.weights e).1.unique a (G.factors.weights e)]
    exact L.hodge _
  obtain ⟨r, ρ, rfl⟩ := IsobaricReciprocityDirectSums.exists_fam B
  choose π one e using IsobaricReciprocityDirectSums.forall_fam.1 members
  choose P b using fun i => C.motivic _ (one i)
  have H (i) := matches_of c σ (C.everyPlace _ _ (b i))
  choose n d s con using fun i => (H i).1
  obtain ⟨u, sum⟩ := (MainClauses.AbelianCuspForms.block_sum _ _ _ n).1 s
  have mu : Matches σ (dual u.toMonoidHom) (fam ρ) := matches_sum sum fun i => e i ▸ (H i).2 _ _ _ (con i)
  obtain rfl : m = ∑ i, n i := (IsobaricReciprocityDirectSums.rank_eq mt).symm.trans (IsobaricReciprocityDirectSums.rank_eq mu)
  have su := ((MainClauses.AbelianCuspForms.block_sum _ _ _ n).2 _ _ _ sum).2.1 fun i => semisimple_of_irreducible (con i).2.1
  obtain ⟨T, hT⟩ := ((isobaricReciprocity.2 k c ℓ σ).representation_unique _ _ _ _ (continuous_dual t) (Dict.isSemisimple_dual (τ := t.toMonoidHom) ss)
    (continuous_dual u) (Dict.isSemisimple_dual (τ := u.toMonoidHom) su) mt).1 mu
  obtain ⟨J, hJ⟩ := isBlockSum_conj (t := t) (inverseTranspose _ _ T) (fun g => by
    have := congrArg (inverseTranspose _ _) (hT g)
    rw [map_mul, map_mul, map_inv] at this
    have a := DFunLike.congr_fun (Dict.dual_dual u.toMonoidHom) g
    have a' := DFunLike.congr_fun (Dict.dual_dual t.toMonoidHom) g
    exact a.symm.trans (this.trans (congrArg (_ * · * _) a'))) sum
  exact ⟨r, fun i => conjugate (P i) (σ.symm.toRingHom.comp (P i).E.subtype), n, d, s, J, con, hJ⟩

include c in
theorem of_sum (W : St_weil) (C : Correspondence k) {P : Fin r → Pair k (PadicAlgCl ℓ)} (h : IsSum t P) : MainClauses.AbelianCuspForms.Semisimple t ∧ WeilOfWeightOne t := by
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
  obtain ⟨n, d, s, J, con, hJ⟩ := h
  obtain ⟨-, ss, -, S⟩ := (MainClauses.AbelianCuspForms.block_sum _ _ _ n).2 _ t (fun i => s i) ⟨J, hJ⟩
  refine ⟨ss fun i => semisimple_of_irreducible (con i).2.1, ?_⟩
  choose π b _ mt using fun i => form c σ C (P i)
  choose E _ _ j Q weil has using fun i => W k ℓ σ _ (s i) (π i) (con i).2.1 (b i).1 (mt i _ _ _ (con i))
  obtain ⟨M, _, _, ψ, ι, e⟩ := compositum E j
  choose R lift using fun v i => exists_lift (ι i) (Q i v)
  refine ⟨M, _, inferInstance, ψ, fun v => ∏ i, R v i, ?_⟩
  filter_upwards [eventually_all.2 weil, eventually_all.2 has] with v weil has
  have map {L : Type} [Field L] (f : M →+* L) : (∏ i, R v i).map (f.comp (algebraMap _ M)) = ∏ i, (Q i v).map (f.comp (ι i)) := by
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [← Polynomial.map_map, lift v i (weil i).1, Polynomial.map_map]
  refine ⟨fun 𝔓 prime lies g => ⟨fun a => (S g).2.2.2 fun i => (has i 𝔓 prime lies g).1 a, fun a => ?_⟩, fun f z hz => ?_⟩
  · rw [map, (S g).1]
    exact Finset.prod_congr rfl fun i _ => by rw [e]; exact (has i 𝔓 prime lies g).2 a
  · rw [map] at hz
    rw [roots_prod _ _ (ne_zero_of_mem_roots hz)] at hz
    obtain ⟨i, -, a⟩ := Multiset.mem_bind.1 hz
    exact (weil i).2 _ z a

include c in
theorem sum_unique (M : St_members) (C : Correspondence k) {r' : ℕ} {P : Fin r → Pair k (PadicAlgCl ℓ)} {P' : Fin r' → Pair k (PadicAlgCl ℓ)}
    (h : IsSum t P) (h' : IsSum t P') : ∃ e : Fin r ≃ Fin r', ∀ i, (P i).Isogenous (P' (e i)) := by
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
  choose π b _ mt using form c σ C
  obtain ⟨n, d, s, J, con, hJ⟩ := h
  obtain ⟨n', d', s', J', con', hJ'⟩ := h'
  obtain ⟨e, he⟩ := exists_equiv _ _ (IsobaricReciprocityDirectSums.form_unique (matches_sum (t := t) ⟨J, hJ⟩ fun i => mt _ _ _ _ (con i)) (matches_sum ⟨J', hJ'⟩ fun i => mt _ _ _ _ (con' i)))
  refine ⟨e, fun i => ?_⟩
  obtain ⟨f, a₁, a₂, a₃, a⟩ := (C.isogenous _ (up σ (P' (e i))) _ (b (P i))).1 ((M k).1 (he i) ▸ b _)
  exact ⟨f, a₁, a₂, a₃, fun x y z => σ.injective (a x y z)⟩

end Galois

theorem st_galoisForm : St_galoisForm := fun S W M k _ C ℓ _ => by
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
  obtain ⟨c, -⟩ := Dict.reciprocityFor (k := k) σ
  exact ⟨fun m t => ⟨fun h => Galois.exists_sum c S M C h.1 h.2, fun ⟨_, _, h⟩ => Galois.of_sum c W C h⟩,
    fun m r r' t P P' => Galois.sum_unique c M C, fun P => (Galois.form c σ C P).elim fun _ h => h.2.1⟩

end MainClauses.ArithmeticGeometry.AbelianModularity
