import Gln.GaussianModel.RankTwo.Heights.Frames.RuzsaLengths
import Gln.GaussianModel.RankTwo.Heights.Frames.Links.NearlyAgreeingLattices
import Gln.GaussianModel.RankTwo.Foundations.Cuts.NewtonInequalityAtDepth

namespace RankTwoForms.Heights.Space
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} [v.IsMean] {N M : Space K P} {S : Set Site} {C G G' R : K.Sub Unit} {J : K.Mod Unit}
  {H η μ c e : ℝ} (n : N.Valid) (m : M.Valid)
include n

theorem Valid.generates (l : G ≤ N.source) (h : (1 - η) * H ≤ N.share v (fun _ => H) (ValuedField.lat G)) (p : 0 < H) (e : 0 ≤ η) :
    (RankTwoForms.sampledSystem₂ G N.kernel).Generates v N.rank η := by
  have := n.hasLim
  refine ((n.hasRank v).le.sub (Samp.isSub_sampled_of_le l)).generates ?_ n.rank_pos e
  have := v.lenShare_vanish_le (lat_mono l) N.kernel fun _ => le_refl H
  rw [n.lenShare_eq, span_lat] at this
  simp only [Samp.mean_rank_sampled, Weight.IsMean.mass_eq]
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left h n.rank_pos.le]) p

include m

theorem le_share_inf (i : N.sites ⊆ S) (d : Disjoint S M.sites) (l : G ≤ N.source) (l' : G' ≤ M.source) (o : On S G) (o' : On Sᶜ G') (p : 0 ≤ H) :
    N.share v (fun _ => H) (ValuedField.lat G) + M.share v (fun _ => H) (ValuedField.lat G') - H ≤ (N * M).share v (fun _ => H) (ValuedField.lat (G ⊓ G')) := by
  have x := n.mul m (d.mono_left i)
  have s := n.source_on; have s' := m.source_on
  have a : ValuedField.lat G ≤ N.lat := lat_mono l
  have a' : ValuedField.lat G' ≤ M.lat := lat_mono l'
  have b : ValuedField.lat (G ⊓ G') ≤ (N * M).lat := lat_mono (inf_le_inf l l')
  have := bdd_len (ValuedField.lat G) (N.vanish fun _ => H); have := bdd_len (ValuedField.lat G') (M.vanish fun _ => H)
  have key := v.mono (f := fun z => M.rank * len (ValuedField.lat G) (N.vanish (fun _ => H) z) + N.rank * len (ValuedField.lat G') (M.vanish (fun _ => H) z) -
    H * (N * M).rank) (fun z => ?_) (by fun_prop) (bdd_len (ValuedField.lat (G ⊓ G')) ((N * M).vanish fun _ => H))
  · simp only [Weight.map_sub, Weight.map_add, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq, ← Weight.lenShare_def] at key
    rw [n.lenShare_eq, m.lenShare_eq, x.lenShare_eq] at key
    exact le_of_mul_le_mul_left (by rw [mul_rank] at key ⊢; linarith) x.rank_pos
  have k := n.kernel_on z; have k' := m.kernel_on z
  have h := len_target_le_of_le (lat_mono (inf_le_inf_left G l')) (lat_mono (inf_le_inf_right M.source l)) (le_refl (N.kernel z ⊔ M.kernel z)) (by within) ⟨p, le_rfl⟩
  have h₁ := len_inf_target (S := S) (A := N.kernel z) (E := M.source) (B := M.kernel z) H a (lies_lat.2 o) (by sites) (by sites) (by sites) (by sites)
  have h₂ := len_inf_target (S := Sᶜ) (A := M.kernel z) (E := G) (B := N.kernel z) H a' (lies_lat.2 o') (by sites) (by sites) (by sites) (by sites)
  have h₃ := len_mono a' (le_refl (twist H M.lat ⊔ sub (M.kernel z)))
  have h₄ : exc G (N.kernel z) ≤ N.rank := n.rank_eq z ▸ by gcongr
  rw [lat_inf_sub] at h₁ h₂
  rw [inf_comm G', inf_comm M.source, sup_comm (M.kernel z)] at h₂
  rw [len_target _ _ p, span_lat, m.rank_eq] at h₃
  rw [h₁, h₂, span_lat, excess_inf_sup_of_on_compl₂ o (by sites) (by sites) (by sites), m.rank_eq] at h
  simp only [Space.vanish, vanish_apply, Space.lat, mul_rank, mul_source, mul_kernel] at h₃ ⊢
  linarith [mul_nonneg (sub_nonneg.2 h₃) (sub_nonneg.2 h₄)]

variable (d : Disjoint N.sites M.sites) (b : M.toSample₂.BalancedAt v H η μ) (l : G ≤ N.source) (o : On M.sitesᶜ G) (p : 0 < H) (q : 0 ≤ μ)
include d b l o p q

theorem le_len_inf (i : J ≤ (N * M).lat) (w : (N * M).lat ≲ J) :
    μ * (N * M).rank * (N.share v (fun _ => H) (ValuedField.lat G) - (N * M).share v (fun _ => H) J - H * η) ≤ len (ValuedField.lat (G ⊓ M.source)) J := by
  have := n.hasLim; have := m.hasLim
  have le : ValuedField.lat (G ⊓ M.source) ≤ (N * M).lat := lat_mono (inf_le_inf_right _ l)
  have lo := (n.hasRank v).le.mul_hullAt_le (m.hasRank v).le (Q := ⊤) (C := ValuedField.lat G) (lat_mono (le_inf l le_top)) (lies_lat.2 o) (On.compl n.source_on d.symm)
    (fun z => On.compl (n.kernel_on z) d.symm) (Class.top _) m.source_on m.kernel_on (by simp) (by simp) p q n.rank_pos.le m.rank_pos.le
  have hi : v.lenHull μ (ValuedField.lat (G ⊓ M.source)) ((N * M).vanish fun _ => H) ≤ len (ValuedField.lat (G ⊓ M.source)) J + μ * v.lenShare ((N * M).vanish fun _ => H) J :=
    (v.lenHull_le_inf μ _ _ J).trans (by gcongr; exact inf_le_right)
  have h := Samp.balancedAt_samp_iff_balanced.1 b
  have := n.rank_pos
  rw [Weight.Balanced, span_lat, m.mean_share] at h
  erw [lat_inf_sub, Weight.shareAt, n.lenShare_eq] at lo
  change _ ≤ v.lenHull μ _ ((N * M).vanish fun _ => H) / H + _ at lo
  simp only [rk_top, Nat.card_unique, Nat.cast_one, one_mul] at lo
  grw [← h, hi, (n.mul m d).lenShare_eq] at lo
  simp only [mul_rank, Weight.IsMean.mass_eq] at lo ⊢
  field_simp at lo
  linarith

theorem len_le_of_rankModulo (g : (1 - e) * H ≤ N.share v (fun _ => H) (ValuedField.lat G)) (lo : G ⊓ M.source ≤ C) (hi : C ≤ (N * M).source)
    (x : exc C R ≤ c * (N * M).rank) (r : v.share (N * M).kernel R ≤ e * (N * M).rank) :
    len (ValuedField.lat C) (ValuedField.lat (G ⊓ M.source) ⊔ (N * M).zero H R) ≤ H * (c - (1 - 2 * e - η) * μ) * (N * M).rank := by
  have y := n.mul m d; have pos := y.rank_pos
  have i : ValuedField.lat C ≤ (N * M).lat := lat_mono hi
  have h₁ := le_len_inf n m d b l o p q (zero_le _ H R) ⟨H, le_sup_right⟩
  have h₂ := len_sup_eq (ValuedField.lat C) (ValuedField.lat (G ⊓ M.source)) ((N * M).zero H R) ((sup_le i ((lat_mono lo).trans i)).within.trans ⟨H, le_sup_right⟩)
  have h₃ := len_le_of_sub_le (Y := ValuedField.lat C) (Z := twist H (N * M).lat ⊔ sub R) p.le (le_sup_of_le_left ((twist H).mono i)) le_sup_right
  rw [← len_inf_of_le i, sup_inf_assoc_of_le _ (twist_le _ p.le), sup_comm, inf_comm, span_lat] at h₃
  rw [sup_of_le_left (lat_mono lo)] at h₂
  grw [← g, y.share_rel_le v R (fun _ => le_rfl) p.le, r, mul_div_cancel_right₀ _ pos.ne'] at h₁
  grw [x] at h₃
  linarith

end RankTwoForms.Heights.Space
