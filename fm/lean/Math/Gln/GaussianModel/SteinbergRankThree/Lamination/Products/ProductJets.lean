import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Mixtures
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Factors
import Gln.GaussianModel.SteinbergRankThree.Labels.Jets.CauchyBounds

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Function Matrix MvPowerSeries
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝕜 : Coef}

section

variable {P : Type} [Leaf P] {f g : P → Cl} {c : Cl}

theorem taylor_const_smul (m : c ∈ 𝕜) (h : IsFn 𝕜 f) (z) : taylor z (c • f) = c • taylor z f := by
  rw [smul_eq_C_mul, ← taylor_const z, ← (isFn_const m).taylor_mul h]; rfl

theorem Jets.jet_const_smul (J : Jets K P) (m : c ∈ 𝕜) (h : IsFn 𝕜 f) (i z) : J.jet i z (c • f) = c • J.jet i z f := by
  ext; simp [jet, taylor_const_smul m h]

theorem Jets.jet_fn_add (J : Jets K P) (h : IsFn 𝕜 f) (k : IsFn 𝕜 g) (i z) : J.jet i z (f + g) = J.jet i z f + J.jet i z g := by
  ext; simp [jet, h.taylor_add k]

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Type} [∀ a, Leaf (P a)]

theorem coeff_taylor_outer {f : ∀ a, P a → Cl} (h : ∀ a, IsFn 𝕜 (f a)) (z) {d : Var (∀ a, P a) →₀ ℕ} {d' : ∀ a, Var (P a) →₀ ℕ} (e : ∀ a v, d ⟨a, v⟩ = d' a v) :
    (taylor z (outer f)).coeff d = ∏ a, (taylor (z a) (f a)).coeff (d' a) := by
  let E (a) := Embedding.sigmaMk (β := fun a => Var (P a)) a
  have t : taylor z (outer f) = ∏ a, rename (E a) (taylor (z a) (f a)) := by
    convert map_prod (taylorHom 𝕜 z) (fun a => ⟨_, mem_Fn.2 ((h a).comp (isFn_apply a))⟩) .univ with a
    · exact congrArg _ (by ext; simp [outer])
    · exact (Jet.taylor_comp (isFn_apply a) (h a) _ fun v => by
        rw [rename_X, eq_sub_iff_add_eq']; exact (taylor_coord (P := ∀ a, P a) z (Sigma.mk a v)).symm).symm
  have s (p : ∀ a, Var (P a) →₀ ℕ) : ∑ a, (p a).embDomain (E a) = d ↔ p = d' := by
    simp only [Finsupp.ext_iff, funext_iff, Sigma.forall, e]
    refine forall₂_congr fun a v => ?_
    rw [Finsupp.finsetSum_apply, Fintype.sum_eq_single a fun b n => Finsupp.embDomain_of_notMem_range _ _ _ (by simp [E, n])]
    exact (Finsupp.embDomain_apply_self (E a) ..).congr_left
  classical
  rw [t, coeff_prod, Finset.sum_eq_single_of_mem (Finsupp.equivFunOnFinite.symm fun a => (d' a).embDomain (E a)) (by simp [s])]
  · simp
  · intro l m n
    contrapose! n
    choose p k using fun a => not_imp_comm.1 (coeff_rename_eq_zero _ _) (Finset.prod_ne_zero_iff.1 n a (by simp))
    simp only [← Finsupp.embDomain_eq_mapDomain] at k
    obtain rfl := (s p).1 (by simpa [k] using m)
    exact Finsupp.ext fun a => (k a).symm

namespace Jets

variable (J : ∀ a, Jets K (P a)) (d : Pairwise fun a b => Disjoint (J a).chart.sites (J b).chart.sites)

@[reducible] def pi : Jets K (∀ a, P a) where
  Idx i := ∀ a, (J a).Idx i
  deg i := ⟨fun u => Finsupp.equivFunOnFinite.symm fun v => (J v.1).deg i (u v.1) v.2,
    fun _ _ e => funext fun a => ((J a).deg i).injective (Finsupp.ext fun v => DFunLike.congr_fun e ⟨a, v⟩)⟩
  deg_lt _ _ _ := (J _).deg_lt ..
  exists_deg i d l := by
    choose u e using fun a => (J a).exists_deg i (d := d.split a) (lt_of_le_of_lt (by
      simp only [Finsupp.degree_eq_sum, Fintype.sum_sigma, Finsupp.split_apply]
      exact Finset.single_le_sum (f := fun a => ∑ v, d ⟨a, v⟩) (by simp) (by simp)) l)
    exact ⟨u, Finsupp.ext fun v => (DFunLike.congr_fun (e v.1) v.2).trans (d.split_apply ..)⟩
  chart := .pi (fun a => (J a).chart) d
  chart_one := chart_one_pi d fun a => (J a).chart_one

theorem jet_outer {f : ∀ a, P a → Cl} (h : ∀ a, IsFn 𝕜 (f a)) (i z) : (pi J d).jet i z (outer f) = fun u => ∏ a, (J a).jet i (z a) (f a) (u a) :=
  funext fun _ => coeff_taylor_outer h z fun _ _ => rfl

theorem piMat_mulVec_jet {i} {m : ∀ a, Matrix ((J a).Idx i) ((J a).Idx i) Cl} {y z : ∀ a, P a} {f : ∀ a, P a → Cl} {φ : ∀ a, P a → P a}
    (h : ∀ a, IsFn ⊥ (f a)) (k : ∀ a, IsFn ⊥ (φ a))
    (e : ∀ a g, IsFn ⊥ g → m a *ᵥ (J a).jet i (z a) g = (J a).jet i (y a) fun x => (f a * g) (φ a x)) {g} (o : IsFn 𝕜 g) :
    piMat m *ᵥ (pi J d).jet i z g = (pi J d).jet i y fun x => (outer f * g) fun a => φ a (x a) := by
  have t {g : (∀ a, P a) → Cl} (o : IsFn 𝕜 g) : IsFn 𝕜 fun x : ∀ a, P a => (outer f * g) fun a => φ a (x a) :=
    (((isFn_outer h).mono bot_le).mul o).comp (isFn_pi fun a => ((k a).mono bot_le).comp (isFn_apply a))
  refine outer_induction (f := g) o (fun c n g o => ?_) fun g g' a b p q => ?_
  · have t (a) : IsFn ⊥ fun x => (f a * g a) (φ a x) := ((h a).mul (o a)).comp (k a)
    rw [jet_const_smul _ n ((isFn_outer o).mono bot_le), mulVec_smul, jet_outer J d o, piMat_mulVec]
    simp only [e _ _ (o _)]
    rw [← jet_outer J d t, ← jet_const_smul _ n ((isFn_outer t).mono bot_le)]
    congr 1; ext; simp [outer, Finset.prod_mul_distrib, mul_left_comm]
  · rw [jet_fn_add _ a b, mulVec_add, p, q, ← jet_fn_add _ (t a) (t b), mul_add]; rfl

variable (a : ι) (z : ∀ a, P a) {i : σ} (u : ∀ a, (J a).Idx i) {f g : (∀ a, P a) → Cl}

def across (f : (∀ a, P a) → Cl) (y : P a) : Cl :=
  (taylor (update z a y) f).coeff (Finsupp.equivFunOnFinite.symm fun v => if v.1 = a then 0 else (J v.1).deg i (u v.1) v.2)

theorem across_add (h : IsFn 𝕜 f) (k : IsFn 𝕜 g) : across J a z u (f + g) = across J a z u f + across J a z u g := by
  ext; simp [across, h.taylor_add k]

theorem across_outer {f : ∀ a, P a → Cl} {c} (m : c ∈ 𝕜) (h : ∀ a, IsFn 𝕜 (f a)) :
    across J a z u (c • outer f) = (c * ∏ b : {b // b ≠ a}, (J b).jet i (z b) (f b) (u b)) • f a := by
  ext y
  rw [across, taylor_const_smul m (isFn_outer h), coeff_smul, coeff_taylor_outer h (d' := fun b => if b = a then 0 else (J b).deg i (u b)),
    Fintype.prod_eq_mul_prod_subtype_ne _ a, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm _ (f a y)]
  · exact congrArg _ (congrArg₂ _ (by simp [(h a).constantCoeff_taylor]) (Finset.prod_congr rfl fun b _ => by simp [b.2, jet]))
  · intro b v; by_cases e : b = a <;> simp [e]

variable {z}

theorem prod_jet_mem (m : 𝕜.Has z) {f : ∀ a, P a → Cl} (h : ∀ a, IsFn 𝕜 (f a)) : ∏ b : {b // b ≠ a}, (J b).jet i (z b) (f b) (u b) ∈ 𝕜 :=
  prod_mem fun b _ => (h b).coeff_mem ((isFn_apply b.1).has m) _

theorem isFn_update_point (m : 𝕜.Has z) : IsFn 𝕜 (update z a) := isFn_pi fun b => by
  obtain rfl | e := eq_or_ne b a
  · simpa using isFn_id
  · simpa [e] using isFn_point ((isFn_apply b).has m)

theorem isFn_across (m : 𝕜.Has z) (h : IsFn 𝕜 f) : IsFn 𝕜 (across J a z u f) := (h.coeff_taylor _).comp (isFn_update_point a m)

theorem jet_across (m : 𝕜.Has z) (h : IsFn 𝕜 f) (y w) : (J a).jet i y (across J a z u f) w = (pi J d).jet i (update z a y) f (update u a w) := by
  refine outer_induction (f := f) h (fun c n g o => ?_) fun g g' h k p q => ?_
  · replace o (a) := (o a).mono (𝕜' := 𝕜) bot_le
    rw [across_outer J a z u n o, jet_const_smul _ (mul_mem n (prod_jet_mem J a u m o)) (o a),
      jet_const_smul _ n (isFn_outer o), jet_outer J d o]
    simp only [Pi.smul_apply, smul_eq_mul, Fintype.prod_eq_mul_prod_subtype_ne _ a, update_self, update_of_ne (Subtype.prop (p := (· ≠ a)) _)]
    ring
  · rw [across_add J a z u h k, jet_fn_add _ h k, jet_fn_add _ (isFn_across J a u m h) (isFn_across J a u m k)]; exact congrArg₂ (· + ·) p q

theorem across_mem_sec (m : 𝕜.Has z) {R t} (n : z ∈ region _ R) (h : f ∈ Sec 𝕜 (region _ R) fun _ => size t i) :
    across J a z u f ∈ Sec 𝕜 (region _ R) fun _ => size (t + ((R + 1) * Fintype.card (Var (∀ a, P a)) : ℕ)) i := by
  refine ⟨isFn_across J a u m h.1, fun y k => ?_⟩
  refine (Jet.norm_coeff_le h.1 (B := size t i) h.2 (mem_region_pi.2 ((forall_update_iff _ fun b y => y ∈ region (P b) R).2
    ⟨k, fun b _ => mem_region_pi.1 n b⟩)) _).trans ?_
  rw [size_add, size_natCast, mul_assoc]
  change _ ≤ (size t i : ℝ) * (ℓ : ℝ) ^ (_ : ℕ)
  gcongr
  · exact Jet.one_le_ell
  · rw [Finsupp.degree_eq_sum]
    exact Finset.sum_le_card_nsmul _ _ _ fun v _ => by by_cases e : v.1 = a <;> simp [e, ((J _).deg_lt ..).le]

theorem across_onFactor (m : 𝕜.Has z) {A : (P a → Cl) → P a → Cl} (l : IsLinear 𝕜 A) (l' : IsLinear 𝕜 (onFactor a A))
    (e : ∀ f : ∀ a, P a → Cl, IsFn 𝕜 (f a) → onFactor a A (outer f) = outer (update f a (A (f a)))) (h : IsFn 𝕜 f) :
    across J a z u (onFactor a A f) = A (across J a z u f) := by
  refine outer_induction (f := f) h (fun c n g o => ?_) fun g g' h k p q => ?_
  · replace o (a) := (o a).mono (𝕜' := 𝕜) bot_le
    rw [across_outer J a z u n o, l.smul (mul_mem n (prod_jet_mem J a u m o)) (o a), l'.smul n (isFn_outer o),
      e _ (o a), across_outer J a z u n ((forall_update_iff _ fun b (f : P b → Cl) => IsFn 𝕜 f).2 ⟨l.isFn (o a), fun b _ => o b⟩)]
    simp only [update_self, update_of_ne (Subtype.prop (p := (· ≠ a)) _)]
  · rw [l'.add h k, across_add J a z u h k, across_add J a z u (l'.isFn h) (l'.isFn k), p, q, l.add (isFn_across J a u m h) (isFn_across J a u m k)]

end Jets

end SteinbergRankThree.Lam
