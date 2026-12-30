import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.RandomPoints
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import Gln.GaussianModel.MaassForms.RichFields.Hall

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Weight

variable {K K' : Lin} {P ι κ : Type} [Finite ι] [Fintype κ] {Λ ε : ℝ} {R : Set Site} {N : K.Sub ι}

def kernels (A : κ → K.Sub ι) : K.Sub (ι × κ) := (Lin.Sub.pi A).reindex (.prodComm ..)

@[simp] theorem map_kernels (φ : Lax K K') (A : κ → K.Sub ι) : φ (kernels A) = kernels fun k => φ (A k) := by simp [kernels]

section
variable [Ranked K] [Ranked K']

theorem excess_left_kernels (X : K.Sub ι) (A : κ → K.Sub ι) : exc (X.left κ) (kernels A) = ∑ k, exc X (A k) := by
  rw [excess_eq_rank_sub_rank_inf₂, show X.left κ ⊓ kernels A = kernels (X ⊓ A ·) by ext; simp [kernels, forall_and]]; simp [kernels, excess_eq_rank_sub_rank_inf₂]

def hullTest (G : K.Sub κ) (N : K.Sub ι) (A : κ → K.Sub ι) : ℝ := exc (N.tens G) (kernels A) / rk G

@[fun_prop] theorem Bdd.hullTest {T : Type*} (G : K.Sub κ) (N : T → K.Sub ι) (A : T → κ → K.Sub ι) : Bdd fun t => hullTest G (N t) (A t) := (Bdd.exc ..).div_const _

@[simp] theorem hullTest_emb (σ : Emb K K') (G : K.Sub κ) (N : K.Sub ι) (A : κ → K.Sub ι) : hullTest (σ G) (σ N) (fun k => σ (A k)) = hullTest G N A := by
  rw [hullTest, hullTest, ← σ.excess_hom_eq]; simp [tens]

end

variable [Tensor K] [Complete K] {k : SubField K}

theorem hullTest_le {G : K.Sub κ} {A : κ → K.Sub ι} (n : On R N) (a : ∀ k, On R (A k)) (g : On Rᶜ G) :
    hullTest G N A ≤ (uniform κ).hull (Fintype.card κ / rk G) N A := by
  obtain z | p := (rk_nonneg G).eq_or_lt
  · simp [hullTest, ← z]
  have c : 0 < (Fintype.card κ : ℝ) := p.trans_le (by simpa using rk_le_card G)
  have o := (uniform κ).on_minimiser (Fintype.card κ / rk G) n a
  rw [← (isMinimiser _ _ N A).eq]
  generalize (uniform κ).minimiser _ N A = J at o
  grw [hullTest, excess_triangle₄ _ (J.tens G), exc_tens_left_eq_mul_rk ⟨R, n, g⟩ ⟨R, o, g⟩, tens, inf_le_left, excess_left_kernels, share_uniform]
  apply le_of_eq; field_simp

variable (κ) in
theorem exists_hullTest [Nonempty κ] (h : k.Rich) (c : R.Countable) (o : 1 ≤ Λ) (e : 0 < ε) : ∃ G : K.Sub κ, k G ∧ On Rᶜ G ∧ Fintype.card κ / rk G = Λ ∧
    ∀ {ι : Type} [Finite ι] {N : K.Sub ι} {A : κ → K.Sub ι}, On R N → (∀ k, On R (A k)) → (uniform κ).hull Λ N A ≤ hullTest G N A + ε * rk N := by
  have p : 0 < Fintype.card κ / Λ := by positivity
  obtain ⟨G, m, g, r, hall⟩ := exists_hall_matrix κ h c p.le (by simpa using div_le_self (by positivity) o) (mul_pos e p)
  refine ⟨G, m, g, by rw [r]; field_simp, fun {ι _ N A} n a => ?_⟩
  obtain ⟨J, i, -, -, l⟩ := hall (J := kernels A) ⟨R, n, g⟩ ⟨R, Class.reindex _ (Class.pi _ a), g⟩
  grw [hull_le _ _ _ _ J, hullTest, r, ← sub_le_iff_le_add.2 l, excess_left_kernels, excess_of_ge₂ i, share_uniform]
  apply le_of_eq; field_simp; ring

theorem exists_mean_hullTest (h : k.Rich) (c : R.Countable) (o : 1 ≤ Λ) {n : ℕ} (pos : 0 < n) (e : 3 * √(Λ / n) < ε) : ∃ G : K.Sub (Fin n), k G ∧ On Rᶜ G ∧ n / rk G = Λ ∧
    ∀ {P ι : Type} [Finite ι] (w : Weight P) [w.IsMean] {N : K.Sub ι} {A : P → K.Sub ι}, On R N → (∀ z, On R (A z)) →
      w.hull Λ N A ≤ (w.pow n fun y => hullTest G N fun i => A (y i)) + ε * rk N := by
  have : NeZero n := ⟨pos.ne'⟩
  obtain ⟨G, m, g, r, l⟩ := exists_hullTest (Fin n) h c o (sub_pos.2 e)
  refine ⟨G, m, g, by simpa using r, fun w _ N A m a => ?_⟩
  have := (w.pow n).mono fun y => l m fun i => a (y i)
  rw [Weight.map_add, Weight.const, IsMean.mass_eq] at this
  linarith [w.hull_le_mean_sample N A pos (zero_le_one.trans o)]

theorem mean_hullTest_le (w : Weight P) [w.IsMean] {n : ℕ} (pos : 0 < n) {G : K.Sub (Fin n)} {A : P → K.Sub ι} (m : On R N) (a : ∀ z, On R (A z)) (g : On Rᶜ G) :
    (w.pow n fun y => hullTest G N fun i => A (y i)) ≤ w.hull (n / rk G) N A :=
  ((w.pow n).mono fun y => hullTest_le m (fun i => a (y i)) g).trans (by simpa using w.mean_hull_sample_le N A _ pos)

namespace Weight

theorem tendsto_hull_ultraproduct {I : Type} (𝒰 : Ultrafilter I) {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] {P : I → Type} (w : ∀ i, Weight (P i)) [∀ i, (w i).IsMean]
    {N : ∀ i, (K i).Sub ι} {A : ∀ i, P i → (K i).Sub ι} (c : R.Countable) (n : ∀ i, On R (N i)) (a : ∀ i z, On R (A i z)) (l : 0 ≤ Λ := by positivity) :
    Tendsto (fun i => (w i).hull Λ (N i) (A i)) 𝒰 (𝓝 ((Weight.ulim 𝒰 w).hull Λ (ulim 𝒰 N) fun z => ulim 𝒰 fun i => A i (z i))) := by
  have := HasLim.of_on c n
  have t (J : ∀ i, (K i).Sub ι) [HasLim J] := (tendsto_exc_ultralimit 𝒰 N J).add <| .const_mul Λ <| tendsto_ultralimit₃ w (f := fun i z => exc (J i) (A i z))
    (F := fun z => exc (ulim 𝒰 J) (ulim 𝒰 fun i => A i (z i))) fun z => have := HasLim.of_on c fun i => a i (z i); tendsto_exc_ultralimit 𝒰 J _
  refine tendsto_order.2 ⟨fun b h => ?_, fun b h => ?_⟩
  · have := HasLim.of_on c fun i => have := HasLim.of_on c (a i); (w i).on_minimiser Λ (n i) (a i)
    exact ((t fun i => (w i).minimiser Λ (N i) (A i)).eventually_const_lt (h.trans_le (hull_le ..))).mono fun i h => h.trans_eq ((w i).isMinimiser Λ _ _).eq
  · obtain ⟨J, -, h⟩ := exists_lt_of_hull_lt _ h
    obtain ⟨J, _, rfl⟩ := Maass.exists_ultralimit_eq J
    exact ((t J).eventually_lt_const h).mono fun i => (hull_le ..).trans_lt

variable [Tensor K'] (w : Weight P) {A : P → K.Sub ι} {B : K'.Sub ι}

theorem hull_eq_rawHull (σ : SitedFieldEmbedding K K') (h : ∀ J, w.share A J = exc (σ J) B) (Λ : ℝ) (N : K.Sub ι) : w.hull Λ N A = rawHull σ.range Λ (σ N) B :=
  Function.Surjective.iInf_congr (fun J => ⟨σ J, σ.range_self J⟩) (fun ⟨_, J, _, e⟩ => ⟨J, Subtype.ext e⟩) (by simp [h])

theorem hull_eq_rawHull_of_tendsto [w.IsMean] (σ : SitedFieldEmbedding K K') (h : ∀ J, Tendsto (fun z => exc J (A z)) w.ae (𝓝 (exc (σ J) B))) (Λ : ℝ) (N : K.Sub ι) :
    w.hull Λ N A = rawHull σ.range Λ (σ N) B := w.hull_eq_rawHull σ (fun J => (w.eq_of_tendsto (h J)).trans (by simp)) Λ N

omit [Complete K] in
theorem hull_values_le [w.IsMean] {k F : SubField K'} {σ : PartialFieldEmb k K} {x : P → Maass.PPoint F K} (ext : ∀ z, (x z).Extends σ) {N : K'.Sub ι} (n : k N) (b : F B)
    (l : 0 ≤ Λ := by positivity) : w.hull Λ (σ N) (fun z => x z B) ≤ rawHull k Λ N B := le_rawHull fun J j => by
  grw [w.hull_le _ _ _ (σ J), σ.exc_apply_apply n j]
  gcongr
  exact w.le_const fun z => (ext z).eq j ▸ (x z).exc_value_le₂ ((ext z).le j) b

end Weight
end RankTwoForms
