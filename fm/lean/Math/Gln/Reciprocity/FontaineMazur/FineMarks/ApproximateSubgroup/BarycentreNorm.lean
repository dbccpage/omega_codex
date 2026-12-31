import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.Extension
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.Barycentre
import Gln.Reciprocity.FontaineMazur.Boxes.Local.Barycentre

noncomputable section

open Function Set CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Fine.Scale.Marked

variable {I : Type*} {S : Scale I} {M : I → Model} {m : S.Marked M} {A' A A'' : I → Type} [∀ i, AddCommGroup (A' i)]
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (A'' i)] [∀ i, Finite (A' i)] [∀ i, Finite (A i)] [∀ i, Finite (A'' i)]
  [BoundedPrimes A] [S.Moderate A'] [S.Moderate A''] {Z' : ∀ i, (M i).Point (A' i)} {Z : ∀ i, (M i).Point (A i)}
  {Z'' : ∀ i, (M i).Point (A'' i)} {K' : ∀ i p, (M i).Place p → Set (A' i)} {K : ∀ i p, (M i).Place p → Set (A i)}
  {K'' : ∀ i p, (M i).Place p → Set (A'' i)}

theorem IsLower.norm_sq_le_add (h : m.IsLower Z K) (h' : m.IsLower Z' K') (h'' : m.IsLower Z'' K'')
    {ι : ∀ i, A' i →+ A i} {q : ∀ i, A i →+ A'' i} (split : ∀ i, ∃ e, IsSplitting (ι i) (q i) e)
    (ext : ∀ c : m.Choice, S.IsExtension ι q (fun i => K' i _ (c.v i)) (fun i => K i _ (c.v i)) fun i => K'' i _ (c.v i)) :
    S.Small fun i => ‖Z i‖ ^ 2 - (‖Z' i‖ ^ 2 + ‖Z'' i‖ ^ 2) := by
  choose e split using split
  suffices ∃ d, S.Short d ∧ ∀ i, ‖Z i‖ ≤ ‖(M i).sum (Z'' i) (Z' i)‖ + d i by
    obtain ⟨d, s, le⟩ := this
    refine (s.small.add ((s.mul (h''.sum h').bounded).const_mul 2)).mono fun i => ?_
    linarith [pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (le i) 2, (M i).norm_sum_sq (Z'' i) (Z' i)]
  obtain ⟨x', s', h'⟩ := h'
  obtain ⟨x'', s'', h''⟩ := h''
  let x i p v := (M i).ofSet (K i p v)
  let u i := (M i).sum ((M i).whole (A'' i)) (0 : (M i).Point (A' i))
  let d i p v := dist ((M i).relabel (e i).symm (x i p v) ∔ u i) ((M i).sum (x'' i p v) (x' i p v) ∔ u i)
  have s := m.short_integral (f := d) (fun _ _ _ => dist_nonneg) fun c =>
    (ext c).short split (h' c) (h.approx c).represents (h'' c)
  refine ⟨_, ((h.short (m.isLower_ofSet h.approx)).add s).add (s''.add s'), fun i => ?_⟩
  have := ((m.isBarycentre x i).relabel (e i).symm).norm_le_degenerate (m := u i) (m' := (M i).sum ((M i).neg _) 0)
    (a := m.weight i) (ε := m.integral i (d i)) ((m.isBarycentre x'' i).sum (m.isBarycentre x' i))
    (by simpa only [u, ← Points.info_fst] using (M i).height_info _)
    (by simpa only [← Points.noise_infoSubWhole_snd] using (M i).noise_heightLE_infoSubWhole _)
    (by simpa only [Points.info_fst, Points.noise_infoSubWhole_snd] using (M i).isOpposite_info_infoSubWhole_for_noise (isFrame_fst_snd (A := A'' i) (B := A' i)))
    (fun p _ v => by simp [Splits, u])
    (by simp only [integral, d, Points.relabel_smul, ← Points.smul_sum, ← smul_coneAdd, EuclideanCone.dist_smul_smul, le_rfl])
    (fun p _ v => by simpa using (M i).height_relabel ((M i).height_smul ((M i).height_ofSet (K i p v)) (m.weight i p v)) (e i).symm)
  have a := (M i).innerPairing.abs_norm_sub_le_pairingDist (Z i) (m.centre x i)
  have b := (M i).innerPairing.abs_norm_sub_le_pairingDist ((M i).sum (Z'' i) (Z' i)) ((M i).sum (m.centre x'' i) (m.centre x' i))
  simp only [Points.innerPairing_dis_eq_dist, Points.norm_relabel] at a b this
  linarith [(abs_le.1 a).2, (abs_le.1 (b.trans ((M i).dist_sum_le ..))).1]

theorem IsLower.norm_sq_add_le [S.Moderate A] [BoundedPrimes A'] {θ : ∀ i, A i → A' i} {Z₀ K₀ Z₀' K₀'} (h : m.IsLower Z K)
    (h' : m.IsLower Z' K') (h₀ : m.IsLower (A := A) Z₀ K₀) (h₀' : m.IsLower (A := A') Z₀' K₀') (hθ : S.IsAlmostHom θ)
    (ms : ∀ c : m.Choice, S.IsMeetSum θ (fun i => K i _ (c.v i)) (fun i => K' i _ (c.v i)) (fun i => K₀ i _ (c.v i))
      fun i => K₀' i _ (c.v i)) : S.Small fun i => ‖Z i‖ ^ 2 + ‖Z' i‖ ^ 2 - (‖Z₀ i‖ ^ 2 + ‖Z₀' i‖ ^ 2) := by
  simpa only [Points.norm_relabel, Points.norm_sum_sq] using ((h.sum h').image hθ.shear).norm_sq_le_add h₀ h₀'
    (fun _ => ⟨_, isSplitting_prodComm⟩) fun c => (ms c).isExtension hθ (h'.approx c)

end FontaineMazurTheory.Fine.Scale.Marked
