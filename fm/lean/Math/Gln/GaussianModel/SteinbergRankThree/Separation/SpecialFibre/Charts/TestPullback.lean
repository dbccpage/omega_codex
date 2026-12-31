import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Norms
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.TensorToDirectSum
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Fibre

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms RankTwoForms.ValuedField Filter

variable {L : Lin} [Tensor L] [ValuedField L] {ι κ N : Type} [Finite ι] [Finite κ] [Finite N] {G : N → N → Prop} {a b δ δ' ε : ℝ} {X : N → L.Sub ι}

theorem eventually_bounded_inverse (f : L.Map ι κ) (X : L.Sub ι) (e : 0 < ε) :
    ∀ᶠ t in atTop, ∃ Z ≤ X, rk (f.image X) - ε ≤ rk Z ∧ sub Z ⊓ (sub.onMap f).preimage (ball t) ≤ ball 0 := by
  obtain ⟨C, -, l, z, -, r⟩ := (rich_top (Ω := L)).exists_compl_in (X := f.ker) (N := X) auxiliaryOperator_top trivial
  have r : rk (f.image C) = rk (f.image X) := by simpa [inf_comm C, z, rk_bot, r, f.rk_image X] using f.rk_exact C
  have s : span ((sub.onMap f).image (lat C)) = f.image C := by
    rw [Lin.Map.image, ← Hom.map_graph, Hom.map_relImage, span_sub, span_lat]; rfl
  filter_upwards [(tendsto_lead_atTop ((sub.onMap f).image (lat C))).eventually_const_le (sub_lt_self _ e)] with t h
  obtain ⟨A, k, q⟩ := exists_lat_le_lead t ((sub.onMap f).image (lat C))
  have m : A ≤ f.image C := by simpa only [s, span_twist, span_lat] using span.mono k
  refine ⟨C ⊓ f.preimage A, inf_le_left.trans l, le_trans ?_ (f.rk_image_le _), fun x ⟨c, b⟩ => ?_⟩
  · rwa [f.image_inf_preimage, inf_eq_right.2 m, ← r, ← s, ← red.rk_eq A, q]
  have c : x ∈ sub C ⊓ (sub.onMap f).preimage (sub A) := by rwa [← Hom.map_preimage, ← Hom.map_inf]
  obtain ⟨y, n, p⟩ := Lin.Map.mem_image.1 ((twist_lat t A ▸ k) ⟨Lin.Map.mem_preimage.1 c.2, Lin.Map.mem_preimage.1 b⟩)
  have : y - x ∈ sub (f.ker ⊓ C) := by simpa [p] using sub_mem (show y ∈ sub C from n.1) c.1
  rw [z, Lax.map_bot, Lin.Sub.mem_bot, sub_eq_zero] at this
  exact this ▸ n.2

theorem SeparatedByTest.pull {f : L.Map ι κ} (h : SeparatedByTest G a b δ fun i => f.image (X i)) (d : δ' < δ) : SeparatedByTest G a b δ' X := by
  obtain ⟨Λ, n, θ, lt, h⟩ := h
  choose! M le Z low up using h
  obtain ⟨s, bd⟩ := within_ball_iff.1 n.bounded
  obtain ⟨t, k⟩ := (eventually_all.2 fun i => eventually_bounded_inverse f (X i ⊓ f.preimage (Z i)) (sub_pos.2 d)).exists
  have tw t (Y : L.Mod κ) : twist t ((sub.onMap f).preimage Y) = (sub.onMap f).preimage (twist t Y) := by
    simp only [Lin.Map.preimage, ← Hom.map_graph, Hom.map_relPreimage, twist_sub]
  refine ⟨ball (s - t) ⊓ (sub.onMap f).preimage Λ, IsNorm.inf ⟨by simp, by simp⟩ ?_, θ, lt, fun i e => ?_⟩
  · rw [Lin.Map.preimage, ← Hom.map_graph, Hom.map_relPreimage, span_sub, n.spans]; exact f.preimage_top
  obtain ⟨Y, l, r, k⟩ := k i
  rw [le_inf_iff] at l
  have m : sub Y ⊓ twist a ((sub.onMap f).preimage (M i)) ≤ (sub.onMap f).preimage Λ := by
    grw [l.2, tw, Hom.map_preimage, ← Lin.Map.preimage_inf, low i e]
  refine ⟨(sub.onMap f).preimage (M i), inf_le_right.trans (by gcongr; exact le i e), Y, le_inf ((le_inf inf_le_left m).trans ?_) m, fun j g => ?_⟩
  · grw [bd]; simpa only [Hom.map_inf, tw, twist_sub, twist_ball, sub_add_cancel, add_zero] using (twist (s - t)).mono k
  obtain ⟨Z', u, x⟩ := up i e j g
  refine ⟨f.preimage Z', by grw [inf_le_right (a := ball _), tw, Hom.map_preimage, ← Lin.Map.preimage_inf, u], ?_⟩
  rw [f.image_inf_preimage] at r
  rw [Convert.excess_preimage₇, inf_eq_right.2 l.1]; linarith

theorem SeparatedByTest.eventually_inf_pow (h : SeparatedByTest G a b δ X) : ∀ᶠ S in Site.large, ∀ Q, On Sᶜ Q → SeparatedByTest G a b (δ * rk Q) fun i => X i ⊓ Lin.Sub.pow ι Q := by
  obtain ⟨Λ, n, θ, lt, h⟩ := h
  choose! M le Z low Z' up gap using h
  filter_upwards [eventually_all.2 fun i => eventually_on (X i), eventually_all.2 fun i => eventually_on (X i ⊓ Z i),
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_on (Z' i j)] with S x z z' Q q
  refine ⟨Λ, n, θ, lt, fun i e => ⟨_, le i e, _, low i e, fun j g => ⟨Z' i j ⊓ Q.pow ι, by grw [inf_le_left (a := Z' i j), up i e j g], ?_⟩⟩⟩
  rw [excess_inf_pow₃ (On.indep_compl (x j) q) (On.indep_compl (z' i j) q), inf_right_comm, rk_inf_pow (On.indep_compl (z i) q)]
  nlinarith [gap i e j g, rk_nonneg Q]

theorem SeparatedByTest.mix {J : Type} [Finite J] {n : ℕ} {S : Set Site} {Q : Partition L (Fin (n + 1))} {A : N → Fin (n + 1) → J → L.Sub Unit}
    (h : SeparatedByTest G a b ((n + 1) * δ) fun i => .pi fun p => .pi (A i p)) (d : δ' < δ) (c : S.Countable) (o : ∀ i p j, On S (A i p j)) (q : Q.In (On Sᶜ))
    (u : ∀ p, rk (Q p) = (n + 1 : ℝ)⁻¹) : SeparatedByTest G a b δ' fun i => .pi fun j => Q.mix (A i · j) := by
  obtain ⟨T, t, l, h⟩ := Site.exists_large ((Site.eventually_subset c).and h.eventually_inf_pow)
  obtain ⟨g, r⟩ := exists_on_compl t (Q 0)
  obtain ⟨f, -, e⟩ := exists_unmix c q (On.mono r (Set.compl_subset_compl.2 l)) (by simp [u])
  refine .pull (f := (Lin.Map.ofMat (.pull fun x : Fin (n + 1) × J × Unit => (x.2.1, x.1, x.2.2))).comp (.pi fun _ => f)) ?_ d
  convert h _ r using 2 with i
  · simp [u, field]
  simp only [Lin.Map.image_comp, Lin.Map.image_pi, fun j => e (A i · j) (o i · j), Lin.Map.image_ofMat, Convert.pi_inf_pow]
  ext x
  simp only [Lin.Sub.mem_map, Lin.Sub.mem_pi, Mat.pull_app]
  exact ⟨fun ⟨y, m, e⟩ p j => e ▸ m j p, fun m => ⟨fun z => x (z.2.1, z.1, z.2.2), fun j p => m p j, rfl⟩⟩

end SteinbergRankThree.Separation
