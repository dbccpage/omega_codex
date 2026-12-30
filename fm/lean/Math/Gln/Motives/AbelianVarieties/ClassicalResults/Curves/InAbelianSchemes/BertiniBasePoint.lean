import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian MvPolynomial Pre Module

namespace BertiniAux
variable {R S K : Type} [CommRing R] [CommRing S] [Field K] {g n : ℕ} {κ κ' L ι : Type}

def Generically (P : (κ → K) → Prop) : Prop := ∃ h : MvPolynomial κ K, h ≠ 0 ∧ ∀ c, eval c h ≠ 0 → P c

namespace Generically
variable {P Q : (κ → K) → Prop}

theorem mono (h : Generically P) (H : ∀ c, P c → Q c) : Generically Q :=
  let ⟨f, h0, h1⟩ := h; ⟨f, h0, fun c hc => H c (h1 c hc)⟩

theorem and (h : Generically P) (h' : Generically Q) : Generically fun c => P c ∧ Q c := by
  obtain ⟨f, h0, h1⟩ := h
  obtain ⟨f', h0', h1'⟩ := h'
  refine ⟨f * f', mul_ne_zero h0 h0', fun c hc => ?_⟩
  rw [map_mul] at hc
  exact ⟨h1 c (left_ne_zero_of_mul hc), h1' c (right_ne_zero_of_mul hc)⟩

theorem all [Finite ι] {P : ι → (κ → K) → Prop} (h : ∀ i, Generically (P i)) : Generically fun c => ∀ i, P i c := by
  have := Fintype.ofFinite ι
  choose f h0 h1 using h
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.2 fun i _ => h0 i, fun c hc i => h1 i c ?_⟩
  rw [map_prod] at hc
  exact Finset.prod_ne_zero_iff.1 hc i (Finset.mem_univ i)

theorem comap (h : Generically P) (j : κ → κ') (hj : Function.Injective j) : Generically fun c : κ' → K => P (c ∘ j) := by
  obtain ⟨f, h0, h1⟩ := h
  refine ⟨rename j f, fun e => h0 (rename_injective j hj (by rw [e, map_zero])), fun c hc => h1 _ ?_⟩
  rwa [eval_rename] at hc

theorem exists_int [CharZero K] (h : Generically P) : ∃ c : κ → ℤ, P fun k => c k := by
  obtain ⟨f, h0, h1⟩ := h
  by_contra H
  refine h0 (funext_set (fun _ => Set.range (Int.cast : ℤ → K))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun x hx => ?_)
  choose c hc using fun k => hx k (Set.mem_univ k)
  rw [map_zero]
  by_contra h2
  exact H ⟨c, by rw [show (fun k => (c k : K)) = x from funext hc]; exact h1 x h2⟩

end Generically

theorem generically_onto [Fintype L] [Fintype ι] (v : L → ι → K) (hv : LinearIndependent K v) :
    Generically fun c : L × ι → K => ∀ w : L → K, ∃ u : L → K, ∀ l, ∑ i, c (l, i) * (∑ m, u m • v m) i = w l := by
  classical
  let A : Matrix L L (MvPolynomial (L × ι) K) := Matrix.of fun l m => ∑ i, X (l, i) * C (v m i)
  have hA (c : L × ι → K) : eval c A.det = (Matrix.of fun l m => ∑ i, c (l, i) * v m i).det := by
    rw [RingHom.map_det]
    congr 1
    ext l m
    simp [A]
  refine ⟨A.det, fun e => ?_, fun c hc w => ?_⟩
  · obtain ⟨r, hr⟩ := (Fintype.linearCombination K v).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 hv.fintypeLinearCombination_injective)
    have h1 := hA fun x => r (Pi.single x.2 1) x.1
    have h2 : (Matrix.of fun l m => ∑ i, r (Pi.single i 1) l * v m i) = 1 := by
      ext l m
      have h3 := congrFun (LinearMap.congr_fun hr (Pi.single m 1)) l
      have h4 : v m = ∑ i, v m i • Pi.single i (1 : K) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, h4, map_sum] at h3
      simpa [Finset.sum_apply, Matrix.one_apply, Pi.single_apply, mul_comm] using h3
    rw [e, h2] at h1
    simp at h1
  · rw [hA] at hc
    obtain ⟨u, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hc.isUnit) w
    refine ⟨u, fun l => ?_⟩
    rw [← hu]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def linearFormLinearMap (φ : R →+* S) (l : V n R) : V n S →ₗ[S] S where
  toFun := lin φ l
  map_add' := lin_add φ l
  map_smul' := lin_smul φ l

theorem finrank_kernel [Fintype L] (φ : R →+* K) (T : Submodule K (V n K)) {p : V n K} (hp : p ∈ T) (a : V n R)
    (μ : L → V n R) (ha : lin φ a p ≠ 0) (hμ : ∀ l, lin φ (μ l) p = 0)
    (hs : ∀ w : L → K, ∃ v ∈ T, ∀ l, lin φ (μ l) v = w l) :
    ∃ W : Submodule K (V n K), (∀ v, v ∈ W ↔ v ∈ T ∧ lin φ a v = 0 ∧ ∀ l, lin φ (μ l) v = 0) ∧
      1 + Fintype.card L + finrank K W = finrank K T := by
  let f : T →ₗ[K] K × (L → K) := ((linearFormLinearMap φ a).prod (LinearMap.pi fun l => linearFormLinearMap φ (μ l))).domRestrict T
  have hf (v : T) : f v = (lin φ a v, fun l => lin φ (μ l) v) := rfl
  have hr : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨x, w⟩
    obtain ⟨v, hv, h⟩ := hs w
    refine ⟨⟨v + ((x - lin φ a v) / lin φ a p) • p, T.add_mem hv (T.smul_mem _ hp)⟩, ?_⟩
    rw [hf]
    simp [lin_add, lin_smul, hμ, h, ha]
  refine ⟨(LinearMap.ker f).map T.subtype, fun v => ?_, ?_⟩
  · constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.2, congrArg Prod.fst hu, congrFun (congrArg Prod.snd hu)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨v, h1⟩, Prod.ext h2 (funext h3), rfl⟩
  · rw [Submodule.finrank_map_subtype_eq, ← f.finrank_range_add_finrank_ker, hr]
    simp

theorem eval₂_smul (φ : R →+* S) {F : MvPolynomial (Fin (n + 1)) R} {e : ℕ} (he : F.IsHomogeneous e) (c : S) (p : V n S) :
    eval₂ φ (c • p) F = c ^ e * eval₂ φ p F := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    rw [← he (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

theorem lin_comb [Fintype ι] (φ : R →+* S) (c : ι → ℤ) (e : ι → V n R) (p : V n S) :
    lin φ (∑ i, c i • e i) p = ∑ i, (c i : S) * lin φ (e i) p := by
  simp only [lin, Finset.sum_apply, map_sum, Finset.sum_mul, Finset.mul_sum, zsmul_eq_mul]
  rw [Finset.sum_comm]
  simp [mul_assoc]

theorem der_eval₂ {B : Type} [CommRing B] [Algebra K B] {χ : B →ₐ[K] K} {D : B →ₗ[K] K} (hD : IsDer χ D) (φ : R →+* K)
    (p : V n B) (F : MvPolynomial (Fin (n + 1)) R) :
    D (eval₂ ((algebraMap K B).comp φ) p F) = ∑ i, eval₂ φ (χ ∘ p) (pderiv i F) * D (p i) := by
  have h1 : D 1 = 0 := by simpa using hD 1 1
  have hχ (F : MvPolynomial (Fin (n + 1)) R) : χ (eval₂ ((algebraMap K B).comp φ) p F) = eval₂ φ (χ ∘ p) F := by
    have := eval₂_comp_left χ.toRingHom ((algebraMap K B).comp φ) p F
    rwa [show χ.toRingHom.comp ((algebraMap K B).comp φ) = φ by ext; simp] at this
  induction F using MvPolynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one, h1]
  | add F G hF hG => simp [eval₂_add, hF, hG, add_mul, Finset.sum_add_distrib]
  | mul_X F k hF =>
    rw [eval₂_mul, eval₂_X, hD, hF, hχ]
    simp only [pderiv_mul, pderiv_X, eval₂_add, eval₂_mul, eval₂_X, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      Pi.single_apply, apply_ite (eval₂ φ (χ ∘ p)), eval₂_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Function.comp_apply]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem der_lin {B : Type} [CommRing B] [Algebra K B] (D : B →ₗ[K] K) (φ : R →+* K) (p : V n B) (l : V n R) :
    D (lin ((algebraMap K B).comp φ) l p) = lin φ l (D ∘ p) := by
  simp [lin, ← Algebra.smul_def]

variable {M : Pre R n} (hM : M.IsModel g)
include hM

theorem tangent_smul {φ : R →+* S} {p v : V n S} (c : S) (hv : v ∈ M.tangent φ p) : v ∈ M.tangent φ (c • p) := by
  rw [mem_tangent] at hv ⊢
  intro a
  obtain ⟨e, he⟩ := hM.homog a
  simp only [fun i => eval₂_smul φ (he.pderiv (i := i)) c p, mul_assoc, ← Finset.mul_sum, hv a, mul_zero]

theorem self_mem_tangent {φ : R →+* S} {p : V n S} (hp : M.IsOnCone φ p) : p ∈ M.tangent φ p := by
  rw [mem_tangent]
  intro a
  obtain ⟨e, he⟩ := hM.homog a
  have := congrArg (eval₂ φ p) he.sum_X_mul_pderiv
  rw [nsmul_eq_mul, eval₂_mul, hp a, mul_zero, eval₂_sum] at this
  simpa [eval₂_mul, mul_comm] using this

theorem chart [CharZero K] [Fintype L] [Fintype ι] (hA : LAffineBertini) (hB : RepBasic M) (hS : RepSmooth M) (φ : R →+* K)
    (y : V n R) (e : L → ι → V n R)
    (he : ∀ (S : Type) [CommRing S] (ψ : R →+* S) p l, lin ψ y p = 1 → Ideal.span (Set.range fun i => lin ψ (e l i) p) = ⊤) :
    Generically fun c : L × ι → K => ∀ p, M.IsOnCone φ p → lin φ y p ≠ 0 → (∀ l, ∑ i, c (l, i) * lin φ (e l i) p = 0) →
      ∀ w : L → K, ∃ v ∈ M.tangent φ p, ∀ l, ∑ i, c (l, i) * lin φ (e l i) v = w l := by
  obtain ⟨A⟩ := hB.nonempty φ y (Empty.elim : Empty → V n R) 1 (by simp)
  have := hS.smooth A (by simp)
  refine Generically.mono (hA K A.B L ι (fun l i => A.fn (e l i)) fun l => he _ _ _ l A.fits.2.1) fun c H p hp hy h0 w => ?_
  have h1 : lin φ y ((lin φ y p)⁻¹ • p) = 1 := by rw [lin_smul, inv_mul_cancel₀ hy]
  obtain ⟨P, hP⟩ := hM.exists_fits (μ := (Empty.elim : Empty → V n R)) (hM.on_smul _ hp) h1 fun k => k.elim
  rw [← one_nsmul P] at hP
  obtain ⟨α, ⟨hα, hm⟩, -⟩ := A.univ K (RingHom.id K) φ P _ rfl hP
  let χ : A.B →ₐ[K] K := { α with commutes' := fun r => RingHom.congr_fun hα r }
  have hχ : χ ∘ A.p = (lin φ y p)⁻¹ • p := hM.rep_p A hm hP.1 h1
  have hf (a) : χ (A.fn a) = (lin φ y p)⁻¹ * lin φ a p := (hM.rep_fn A hm hP.1 h1 a).trans (lin_smul ..)
  obtain ⟨D, hD, hw⟩ := H χ (fun l => by
    simp only [map_sum, map_smul, hf, smul_eq_mul, mul_left_comm _ (lin φ y p)⁻¹, ← Finset.mul_sum, h0, mul_zero]) w
  refine ⟨D ∘ A.p, ?_, fun l => ?_⟩
  · have : D ∘ A.p ∈ M.tangent φ (χ ∘ A.p) := mem_tangent.2 fun a =>
      (der_eval₂ hD φ A.p _).symm.trans (by rw [(hM.has_on A.fits.1).2 a, map_zero])
    have := tangent_smul hM (lin φ y p) this
    rwa [hχ, smul_inv_smul₀ hy] at this
  · rw [← hw l]
    simp only [map_sum, map_smul, smul_eq_mul, Rep.fn, der_lin]

theorem unram_of {φ : R →+* K} {a b : V n R} {υ : Fin (g - 1) → V n R} {p : V n K} (h0 : p ≠ 0) (hp : M.IsOnCone φ p)
    (ha : lin φ a p ≠ 0) (hb : lin φ b p = 0) (hυ : ∀ k, lin φ (υ k) p = 0)
    (H : ∀ (x : K) (w : Fin (g - 1) → K), ∃ v ∈ M.tangent φ p, lin φ b v = x ∧ ∀ k, lin φ (υ k) v = w k) :
    M.Unram φ a b υ p := by
  obtain ⟨W, hW, hd⟩ := finrank_kernel φ _ (self_mem_tangent hM hp) a (fun l : Option (Fin (g - 1)) => l.elim b υ) ha
    (Option.forall.2 ⟨hb, hυ⟩) fun w => let ⟨v, h1, h2⟩ := H (w none) (w ∘ some); ⟨v, h1, Option.forall.2 h2⟩
  have := hM.pos
  rw [hM.dim φ h0 hp, Fintype.card_option, Fintype.card_fin] at hd
  intro v h1 h2 h3 h4
  have hv := (hW v).2 ⟨h1, h2, Option.forall.2 ⟨h3, h4⟩⟩
  rwa [Submodule.finrank_eq_zero.1 (show finrank K W = 0 by omega)] at hv

theorem pencilAt_of {φ : R →+* K} (μ : Option (Option (Fin (g - 1))) → V n R)
    (H : ∀ p, p ≠ 0 → M.IsOnCone φ p → ∀ w : _ → K, ∃ v ∈ M.tangent φ p, ∀ l, lin φ (μ l) p = 0 → lin φ (μ l) v = w l) :
    M.PencilAt φ (μ none) (μ (some none)) fun k => μ (some (some k)) := by
  intro p h0 hp hυ
  replace H := H p h0 hp
  have := hM.pos
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  replace hi : lin φ (Pi.single i 1) p ≠ 0 := by rwa [lin_single]
  have h1 : lin φ (μ none) p ≠ 0 ∨ lin φ (μ (some none)) p ≠ 0 := by
    by_contra h
    push Not at h
    have hμ : ∀ l, lin φ (μ l) p = 0 := Option.forall.2 ⟨h.1, Option.forall.2 ⟨h.2, hυ⟩⟩
    obtain ⟨W, -, hd⟩ := finrank_kernel φ _ (self_mem_tangent hM hp) _ μ hi hμ
      fun w => let ⟨v, h1, h2⟩ := H w; ⟨v, h1, fun l => h2 l (hμ l)⟩
    rw [hM.dim φ h0 hp, Fintype.card_option, Fintype.card_option, Fintype.card_fin] at hd
    omega
  refine ⟨h1, ?_, fun h => ?_⟩
  · obtain ⟨W, hW, hd⟩ := finrank_kernel φ _ (self_mem_tangent hM hp) _ _ hi hυ
      fun w => let ⟨v, h1, h2⟩ := H fun l => l.elim 0 fun l => l.elim 0 w; ⟨v, h1, fun l => h2 _ (hυ l)⟩
    rw [hM.dim φ h0 hp, Fintype.card_fin] at hd
    obtain ⟨u, hu, hs⟩ := finrank_eq_one_iff'.1 (show finrank K W = 1 by omega)
    obtain ⟨k, hk⟩ := Function.ne_iff.1 fun e : (u : V n K) = 0 => hu (Subtype.ext e)
    refine ⟨i, k, fun v h1 h2 h3 h4 => ?_⟩
    obtain ⟨c, hc⟩ := hs ⟨v, (hW v).2 ⟨h1, h2, h4⟩⟩
    obtain rfl : c • (u : V n K) = v := congrArg Subtype.val hc
    rw [lin_single] at h3
    rw [(mul_eq_zero.1 h3).resolve_right hk, zero_smul]
  · rcases h1 with h1 | h1
    · have hb := (mul_eq_zero.1 h).resolve_left h1
      exact unram_of hM h0 hp h1 hb hυ fun x w =>
        let ⟨v, h1, h2⟩ := H fun l => l.elim 0 fun l => l.elim x w; ⟨v, h1, h2 _ hb, fun l => h2 _ (hυ l)⟩
    · have hb := (mul_eq_zero.1 h).resolve_right h1
      exact (unram_of hM h0 hp h1 hb hυ fun x w =>
        let ⟨v, h1, h2⟩ := H fun l => l.elim x fun l => l.elim 0 w; ⟨v, h1, h2 _ hb, fun l => h2 _ (hυ l)⟩).symm

theorem at_point [Fintype L] (hL : Fintype.card L = g) {φ : R →+* K} {p : V n K} (hp : M.IsOnCone φ p) {i₀} (hi : p i₀ ≠ 0) :
    Generically fun c : L × Fin (n + 1) → K => ∀ w : L → K, ∃ v ∈ M.tangent φ p, v i₀ = 0 ∧ ∀ l, ∑ i, c (l, i) * v i = w l := by
  obtain ⟨W, hW, hd⟩ := finrank_kernel φ _ (self_mem_tangent hM hp) (Pi.single i₀ 1) (Empty.elim : Empty → V n R)
    (by rwa [lin_single]) (fun k => k.elim) fun w => ⟨0, zero_mem _, fun k => k.elim⟩
  rw [hM.dim φ (fun e => hi (congrFun e i₀)) hp, Fintype.card_empty] at hd
  let b := (finBasisOfFinrankEq K W (show finrank K W = Fintype.card L by omega)).reindex (Fintype.equivFin L).symm
  refine (generically_onto (W.subtype ∘ b) (b.linearIndependent.map' _ W.ker_subtype)).mono fun c H w => ?_
  obtain ⟨u, hu⟩ := H w
  have := (hW _).1 (W.sum_mem (t := Finset.univ) (f := fun m => u m • (W.subtype ∘ b) m) fun m _ => W.smul_mem _ (b m).2)
  exact ⟨_, this.1, (lin_single φ _ _).symm.trans this.2.1, hu⟩

end BertiniAux
open BertiniAux

theorem bertini_of {R : Type} [CommRing R] {n g : ℕ} {M : Pre R n} (hM : M.IsModel g) (hA : LAffineBertini) (hB : RepBasic M)
    (hS : RepSmooth M) : Bertini M g := by
  classical
  intro o i₀ φ ho h1
  have := hM.pos
  have hon : M.IsOnCone φ (φ ∘ o) := (hM.has_on ho).2.map φ.comp_id
  have h1' : (φ ∘ o) i₀ = 1 := by simp [h1]
  obtain ⟨y, hy⟩ : ∃ y : Fin (n + 1) → V n R, ∀ (S : Type) [CommRing S] (ψ : R →+* S) i p,
      lin ψ (y i) p = p i - ψ (o i) * p i₀ :=
    ⟨fun i => Pi.single i 1 - Pi.single i₀ (o i), fun S _ ψ i p => by
      simp [lin, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, apply_ite ψ]⟩
  let e : Option (Option (Fin (g - 1))) → Fin (n + 1) → V n R := fun l => l.elim (Pi.single · 1) fun _ => y
  have G1 := Generically.all fun j => Generically.all fun s : Set (Option (Option (Fin (g - 1)))) =>
    (chart hM hA hB hS φ (y j) (fun l : s => e l) fun S _ ψ p l h => by
      obtain ⟨_ | l, -⟩ := l
      · simp only [e, Option.elim, lin_single]
        exact span_of_lin (h ▸ isUnit_one)
      · exact (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨j, h⟩)).comap (Prod.map Subtype.val id)
      (Subtype.val_injective.prodMap Function.injective_id)
  have G2 := (at_point hM (L := Option (Fin (g - 1))) (by rw [Fintype.card_option, Fintype.card_fin]; omega) hon
    (h1' ▸ one_ne_zero)).comap (Prod.map some id) ((Option.some_injective _).prodMap Function.injective_id)
  have G3 : Generically fun c : Option (Option (Fin (g - 1))) × Fin (n + 1) → Qbar => ∑ i, c (none, i) * φ (o i) ≠ 0 :=
    ⟨∑ i, X (none, i) * C (φ (o i)), fun h => by
      simpa [Pi.single_apply, h1] using congrArg (eval fun x => (Pi.single i₀ 1 : V n Qbar) x.2) h,
      fun c hc => by simpa using hc⟩
  obtain ⟨c, H1, H2, H3⟩ := (G1.and (G2.and G3)).exists_int
  let μ := fun l => ∑ i, c (l, i) • e l i
  have hσ : lin φ (μ none) (φ ∘ o) ≠ 0 := by simpa [μ, lin_comb, e, lin_single, -zsmul_eq_mul] using H3
  have hz (l) : lin (RingHom.id R) (μ (some l)) o = 0 := by simp [μ, lin_comb, e, hy, h1, -zsmul_eq_mul]
  refine ⟨μ none, μ (some none), fun k => μ (some (some k)), by rwa [map_lin φ.comp_id], hz _, fun k => hz _,
    pencilAt_of hM μ fun p h0 hp w => ?_⟩
  by_cases h : ∃ j, lin φ (y j) p ≠ 0
  · obtain ⟨j, hj⟩ := h
    obtain ⟨v, hv, H⟩ := H1 j {l | lin φ (μ l) p = 0} p hp hj (fun l => (lin_comb φ _ _ p).symm.trans l.2) fun l => w l
    exact ⟨v, hv, fun l hl => (lin_comb φ _ _ v).trans (H ⟨l, hl⟩)⟩
  · push Not at h
    have hp' : p = p i₀ • (φ ∘ o) := funext fun j => by
      have := h j
      rw [hy, sub_eq_zero] at this
      rw [this, mul_comm]; rfl
    obtain ⟨v, hv, hv0, H⟩ := H2 (w ∘ some)
    refine ⟨v, hp' ▸ tangent_smul hM _ hv, ?_⟩
    rintro (_ | l) hl
    · rw [hp', lin_smul] at hl
      exact absurd (by rw [hp', (mul_eq_zero.1 hl).resolve_right hσ, zero_smul]) h0
    · simpa [μ, lin_comb, e, hy, hv0, -zsmul_eq_mul] using H l

end AbelianMotives.ClassicalResults₂.Cv
