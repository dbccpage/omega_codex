import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice
import Gln.GaussianModel.Foundations.Sites.Independence
namespace SteinbergRankThree
open GaussianFoundations Lin.Sub Maass

variable {Ω : Lin} [Tensor Ω] {ι : Type} [Finite ι] {S : Set Site} {Z Y : Ω.Sub ι} {Q Q' : Ω.Sub Unit} {c d : ℝ}

structure ShareLe (S : Set Site) (Z : Ω.Sub ι) (K : Ω.Sub Unit) (c : ℝ) : Prop where
  on : On S K
  le {Q : Ω.Sub Unit} : On S Q → exc (Z ⊓ Q.pow ι) (K.pow ι) ≤ c * exc Q K

namespace ShareLe

omit [Tensor Ω] in
theorem pow_inf (Q Q' : Ω.Sub Unit) : (Q ⊓ Q').pow ι = Q.pow ι ⊓ Q'.pow ι := by ext; simp [forall_and]

theorem of_le_pow (o : On S Q) (l : Z ≤ Q.pow ι) (n : 0 ≤ c) : ShareLe S Z Q c :=
  ⟨o, fun _ => by rw [excess_eq_zero₂.2 (inf_le_left.trans l)]; exact mul_nonneg n (exc_nonneg ..)⟩

theorem top (n : 0 ≤ c) : ShareLe S Z ⊤ c := of_le_pow (On S).top (fun _ _ => by simp) n

theorem mono (h : ShareLe S Z Q c) (l : c ≤ d) : ShareLe S Z Q d :=
  ⟨h.on, fun o => (h.le o).trans (mul_le_mul_of_nonneg_right l (exc_nonneg ..))⟩

theorem anti (h : ShareLe S Z Q c) (l : Y ≤ Z) : ShareLe S Y Q c := ⟨h.on, fun o => le_trans (by gcongr) (h.le o)⟩

theorem of_le (o : On S Q') (y : On Sᶜ Y) (l : Z ≤ Y ⊔ Q'.pow ι) : ShareLe S Z Q' (rk Y) := by
  refine ⟨o, fun {Q} q => ?_⟩
  have e := rk_layer_pow (On.indep_compl ((On S).sup q o) y).symm (On.indep_compl o y).symm le_sup_right
  have m {A B : Ω.Sub Unit} (h : A ≤ B) : A.pow ι ≤ B.pow ι := fun x a => mem_pow.2 fun i => h (mem_pow.1 a i)
  have : Z ⊓ Q.pow ι ⊔ Q'.pow ι ≤ Q'.pow ι ⊔ Y ⊓ (Q ⊔ Q').pow ι := sup_le (by
    rw [← sup_inf_assoc_of_le _ (m le_sup_right), sup_comm]; exact inf_le_inf l (m le_sup_left)) le_sup_left
  simp only [exc, rk_pow]; linarith [rk_mono this]

theorem trans (h : ShareLe S Z Q c) (k : ShareLe S (Z ⊓ Q.pow ι) Q' c) : ShareLe S Z (Q ⊓ Q') c := by
  refine ⟨(On S).inf h.on k.on, fun {R} r => ?_⟩
  have a := h.le r
  have b := k.le ((On S).inf r h.on)
  rw [show Z ⊓ Q.pow ι ⊓ (R ⊓ Q).pow ι = Z ⊓ R.pow ι ⊓ Q.pow ι by rw [pow_inf]; ac_rfl] at b
  simp only [excess_eq_rank_sub_rank_inf₂, pow_inf, ← inf_assoc] at *; linarith

theorem inf (h : ShareLe S Z Q c) (k : ShareLe S Z Q' c) : ShareLe S Z (Q ⊓ Q') c := h.trans (k.anti inf_le_left)

theorem iInf [Complete Ω] {I : Sort*} {Q : I → Ω.Sub Unit} (n : 0 ≤ c) (h : ∀ i, ShareLe S Z (Q i) c) : ShareLe S Z (⨅ i, Q i) c := by
  refine iInf_of_closed (p := fun Q => ShareLe S Z Q c) ?_ (top n) (fun _ _ => inf) h
  have : {K | ShareLe S Z K c} = {K | On S K} ∩ ⋂ (Q : Ω.Sub Unit) (_ : On S Q), {K | exc (Z ⊓ Q.pow ι) (K.pow ι) ≤ c * exc Q K} := by
    ext K; simp only [Set.mem_inter_iff, Set.mem_iInter]; exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 _⟩⟩
  rw [this]
  exact (On.closed S _).inter (isClosed_biInter fun Q _ => isClosed_le (by fun_prop) (by fun_prop))

theorem of_forall_pos (h : ∀ ε > 0, ShareLe S Z Q (c + ε)) : ShareLe S Z Q c :=
  ⟨(h 1 one_pos).on, fun {R} r => ge_of_tendsto (x := nhdsWithin 0 (Set.Ioi 0)) (f := fun ε => (c + ε) * exc R Q)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun ε p => (h ε p).le r)⟩

theorem rk_le (h : ShareLe S Z ⊥ c) (o : On S Q) : rk (Z ⊓ Q.pow ι) ≤ c * rk Q := by
  have : (⊥ : Ω.Sub Unit).pow ι = ⊥ := by ext; simp [funext_iff]
  simpa [this] using h.le o

theorem rk_le_sub (h : ShareLe S Z ⊥ c) (k : ShareLe S Z Q' (c - d)) (o : On S Q) : rk (Z ⊓ Q.pow ι) ≤ c * rk Q - d * exc Q Q' := by
  have a := k.le o
  have b := h.rk_le ((On S).inf o k.on)
  simp only [excess_eq_rank_sub_rank_inf₂, pow_inf, ← inf_assoc] at *; linarith

end ShareLe
end SteinbergRankThree
