import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.FrameLimits
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Matrices

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)

section
variable {L : Lin} {α β : Type} [Fintype α] [Fintype β] {σ τ : α → Type} {ρ : β → Type} [∀ a, Finite (σ a)] [∀ a, Finite (τ a)] [∀ b, Finite (ρ b)]

theorem sum_extend {ι : Type} [Finite ι] (f : ∀ a, L.Map ι (τ a)) (x a u) : (∑ a, (Lin.Map.ofMat (.extend fun u => (⟨a, u⟩ : Sigma τ))).comp (f a)) x ⟨a, u⟩ = f a x u := by
  rw [Lin.Map.sum_apply, Finset.sum_apply, Fintype.sum_eq_single a]
  exacts [by simp [Mat.extend, sigma_mk_injective.extend_apply], fun b n => by simp [Mat.extend, Function.extend_apply', n]]

def along (f : ∀ a, L.Map (σ a) (τ a)) : L.Map (Sigma σ) (Sigma τ) := ∑ a, (Lin.Map.ofMat (.extend (⟨a, ·⟩))).comp ((f a).comp (.ofMat (.pull (⟨a, ·⟩))))

@[simp] theorem along_apply (f : ∀ a, L.Map (σ a) (τ a)) (x) : along f x = fun p => f p.1 (x ⟨p.1, ·⟩) p.2 := funext fun ⟨_, _⟩ => (sum_extend ..).trans (by simp [Function.comp_def])

theorem image_along (f : ∀ a, L.Map (σ a) (τ a)) (X) : (along f).image (.sigma X) = .sigma fun a => (f a).image (X a) := by
  ext y; simp only [Lin.Map.mem_image, Lin.Sub.mem_sigma, along_apply]
  refine ⟨fun ⟨x, m, e⟩ a => ⟨_, m a, by subst e; rfl⟩, fun h => ?_⟩
  choose x m e using h
  exact ⟨fun p => x p.1 p.2, m, funext fun p => congrFun (e p.1) p.2⟩

def turn : L.Map (Σ _ : α, β) (Σ _ : β, α) := .ofMat (.pull fun p => ⟨p.2, p.1⟩)

@[simp] theorem turn_apply (x) : (turn : L.Map (Σ _ : α, β) _) x = fun p => x ⟨p.2, p.1⟩ := by simp [turn, Function.comp_def]

variable [Tensor L] [ValuedField L]

theorem act_along (f : ∀ a, L.Map (σ a) (τ a)) : (along f).act (ball 0) = .sigma fun a => (f a).act (ball 0) := by
  rw [← sigma_ball]; exact .trans (by simp [Lin.Map.act, along]) (image_along (fun a => sub.onMap (f a)) _)

theorem along_le {f : ∀ a, L.Map (σ a) (τ a)} (h : ∀ a, (f a).act (ball 0) ≤ ball 0) : (along f).act (ball 0) ≤ ball 0 := by
  rw [act_along, ← sigma_ball]; exact fun _ m => Lin.Sub.mem_sigma.2 fun a => h a (Lin.Sub.mem_sigma.1 m a)

theorem turn_le : (turn : L.Map (Σ _ : α, β) _).act (ball 0) ≤ ball 0 := by
  simp only [turn, Lin.Map.act, Hom.onMap_ofMat]; rintro _ h; obtain ⟨x, m, rfl⟩ := Lin.Map.mem_image.1 h; rw [← ball_pow] at m ⊢; simp_all [-ball_pow]

end

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {I α β : Type} [Fintype α] [Fintype β] {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) [v : IsScaled V]

theorem Blow.tendsto_matrix {k S} {d : α → ℕ} {d' : β → ℕ} {e : α → I → Bop K} {e' : β → I → Bop K} (A : ∀ a, Blow 𝒰 k S (d a) (e a)) (B : ∀ b, Blow 𝒰 k S (d' b) (e' b))
    {x : α → β → I → Bop K} (h : ∀ a b, Limited 𝒰 (x a b)) (top : ∀ a b i, e a i * x a b i = x a b i ∧ x a b i * e' b i = x a b i) (t) :
    Tendsto (fun i => k i * len ((Bop.toMap (.of (x · · i))).act (ball 0)) (ball t)) 𝒰 (𝓝 (len ((∑ a, ∑ b, (Lin.Map.ofMat (.extend fun u => (⟨a, u⟩ : Σ a, Fin (d a)))).comp
      (((B b).magnusAuxiliaryRingMap V (A a) (x a b)).comp (.ofMat (.pull fun u => (⟨b, u⟩ : Σ b, Fin (d' b)))))).act (ball 0)) (ball t))) := by
  refine ((Tends.sum _ fun a _ => Tends.sum _ fun b _ => (Tends.ofMat _).comp (((B b).magnus_tends_limitOperator V (A a) (h a b)).comp (.ofMat _))).spans.tendsto_len t).congr' ?_
  filter_upwards [eventually_all.2 (A · |>.retract), eventually_all.2 (B · |>.retract)] with i r s
  let M := Bop.toMap (.of (x · · i)); let R := along fun _ : Fin (k i) => M
  have ap (c : Bop K) (y : Fin (k i) → K.M) : rep _ c y = fun j => Bop.val c (fun _ => y j) () := by
    ext; simp [Reduction.ValuationRanks.Valuations.diag]
  have mul (c c' : Bop K) (y) : Bop.val c (fun _ => Bop.val c' y ()) = Bop.val (c * c') y := by rw [_root_.map_mul]; rfl
  have sum (c : Bop K) (y : β → K.M) : Bop.val c (fun _ => ∑ b, y b) () = ∑ b, Bop.val c (fun _ => y b) () := by rw [← Finset.sum_fn, map_sum, Finset.sum_apply]
  have du (a y) : (A a).down i ((A a).up i y) = rep _ (e a i) y := congr($((r a).down_up) y)
  have du' (b y) : (B b).down i ((B b).up i y) = rep _ (e' b i) y := congr($((s b).down_up) y)
  have w : M.act (ball 0) ≲ ball 0 := Bop.act_toMap_within _
  have onto : (R.comp (turn.comp (along (B · |>.down i)))).act (ball 0) = R.act (ball 0) := le_antisymm (by grw [act_comp, act_comp, along_le (s · |>.down_le), turn_le]) <| by
    have : R = (R.comp (turn.comp (along (B · |>.down i)))).comp ((along (B · |>.up i)).comp turn) := by
      ext y p; simp only [R, M, Lin.Map.comp_apply, along_apply, turn_apply, du', ap, Bop.toMap_apply, Matrix.of_apply, mul, (top _ _ i).2]
    conv_lhs => rw [this]
    rw [act_comp]; exact act_mono _ (by grw [act_comp, turn_le, along_le (s · |>.up_le)])
  refine Eq.trans (b := len (((along (A · |>.up i)).comp turn).act (R.act (ball 0))) (ball t)) ?_ ?_
  · rw [← onto, ← act_comp]; congr 2; ext y ⟨a, u⟩
    simp only [← comp_sum, sum_extend, Lin.Map.comp_assoc]
    simp only [R, M, Lin.Map.comp_apply, along_apply, turn_apply, Lin.Map.sum_apply, ap, Bop.toMap_apply, Finset.sum_fn]; simp [Function.comp_def]
  rw [len_act_ball (g := turn.comp (along (A · |>.down i))) (by grw [act_comp, turn_le, along_le (r · |>.up_le)]) (by grw [act_comp, along_le (r · |>.down_le), turn_le])]
  · rw [act_along, ← sigma_ball (ι := fun _ : Fin (k i) => α) t, len_sigma _ _]; simp [M]
  · rw [← act_comp, ← act_comp]; congr 1; ext y p
    simp only [R, M, Lin.Map.comp_apply, along_apply, turn_apply, du, ap, Bop.toMap_apply, Matrix.of_apply, sum, mul, (top _ _ i).1]
  · rw [act_along, ← sigma_ball (ι := fun _ : Fin (k i) => α) 0]
    obtain ⟨s, l⟩ := w
    rw [twist_le_iff, twist_ball] at l
    exact LE.le.trans_within (Y := .sigma fun _ => ball _) (fun _ m => Lin.Sub.mem_sigma.2 fun a => l (Lin.Sub.mem_sigma.1 m a)) (by simp only [sigma_ball]; within)

end SteinbergForms.Filling.Limit
