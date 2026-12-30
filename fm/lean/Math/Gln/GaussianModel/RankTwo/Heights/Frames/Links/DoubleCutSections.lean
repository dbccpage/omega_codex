import Gln.GaussianModel.RankTwo.Heights.Frames.Links.Basic
import Gln.GaussianModel.RankTwo.Heights.Frames.GeneralSections

noncomputable section
namespace RankTwoForms.Heights.Huge
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Set Space

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j}
  {X G : Bool → Space ℋ.K ℋ.Q.P} {M W : Space ℋ.K ℋ.Q.P} {T U : Set Site} {R : ℋ.K.Sub Unit} {u : MainLog} {H η ξ ζ ε c d μ : ℝ}

variable (ℋ X G W T U H ξ) in
structure IsRoof : Prop where
  valid (k) : (X k).Valid
  const (k) : (G k).IsConst
  disjoint (k) : Disjoint (T ∪ (X k).sites) (G k).sites
  off : Disjoint T U
  sites_eq (k) : (X k * G k).sites = U
  rank_eq (k) : (X k * G k).rank = W.rank
  kernel_on (z) : On U (W.kernel z)
  le (k z) : (X k * G k).kernel z ≤ W.kernel z
  points (k l) : (X l * G l).Carries (X k * G k) ℋ.Q.w W.kernel H ξ
  gauss (k) : (1 - ξ) * W.rank ≤ ℋ.γ.share W.kernel (X k * G k).source

namespace IsRoof
variable (h : ℋ.IsRoof X G W T U H ξ)
include h

theorem valid_mul (k) : (X k * G k).Valid := (h.valid k).mul (h.const k).1 (disjoint_union_left.1 (h.disjoint k)).2

theorem apart (i : M.sites ⊆ T) (k) : Disjoint M.sites (X k * G k).sites := h.sites_eq k ▸ h.off.mono_left i

theorem fills (m : M.Valid) (i : M.sites ⊆ T) (p : 0 < H) (q : 0 ≤ μ) (b : ∀ k, (M * X k).toSample₂.BalancedAt ℋ.Q.w H ζ μ)
    (r : ℋ.Q.w.share (M * W).kernel R ≤ ε * (M * W).rank) {Y} (y : ∀ k, (X k * G k).source ≤ Y) (x : exc (M.source ⊓ Y) R ≤ d * (M * W).rank)
    (le : H * (d - μ + μ * (ζ + ξ + ε)) ≤ c) (k l) : (M * (X k * G k)).Fills (M * (X l * G l)) R H c := by
  have n := m.mul (h.valid_mul k) (h.apart i k)
  have e k : (M * (X k * G k)).rank = (M * W).rank := congrArg (M.rank * ·) (h.rank_eq k)
  have ⟨d₁, d₂⟩ := disjoint_union_right.1 (h.apart i k)
  refine ((carries_mul_iff m (h.valid_mul l) (h.valid_mul k) (h.apart i l) (h.apart i k) (fun z => On.compl (h.kernel_on z) (h.off.mono_left i)) (h.le k) p.le).2
    (h.points k l)).fills n (fun z => sup_le (sup_le_sup_left (h.le l z) _) (sup_le_sup_left (h.le k z) _)) (by rw [e, e]) p.le q ((n.balancedAt_iff p).1 ?_)
    (e k ▸ r) (e k ▸ le_trans ?_ x) le
  · rw [← mul_assoc, Space.toSample_mul (m.mul (h.valid k) d₁) (h.const k).1 (disjoint_union_left.2 ⟨d₂, (disjoint_union_left.1 (h.disjoint k)).2⟩)]
    exact (b k).mul ((h.const k).1.hasRank _) p q (h.const k).1.rank_pos.le
  · gcongr; exact sup_le (inf_le_inf_left _ (y k)) (inf_le_inf_left _ (y l))

theorem link (m : M.Valid) (i : M.sites ⊆ T) (p : 0 < H) (q : 0 < μ) (b : M.toSample₂.BalancedAt ℋ.γ H ζ μ) (r : ℋ.γ.share (M * W).kernel R ≤ ε * (M * W).rank)
    (f : ∀ k l, (M * (X k * G k)).Fills (M * (X l * G l)) R H c) (le : c ≤ μ * H * (η - ζ - ε - ξ)) (le' : ξ ≤ η) :
    ℋ.Link (X true * G true) (X false * G false) W.kernel H η := by
  suffices g : ∀ v ∈ ℋ.means, ∀ k l, (X l * G l).Carries (X k * G k) v W.kernel H η from
    ⟨h.valid_mul _, h.valid_mul _, by rw [h.sites_eq, h.sites_eq], by rw [h.rank_eq, h.rank_eq], h.sites_eq true ▸ h.kernel_on, fun z => sup_le (h.le _ z) (h.le _ z),
      fun v m => ⟨g v m _ _, g v m _ _⟩⟩
  rintro v (rfl | rfl) k l
  · have := (h.valid_mul k).rank_pos
    exact (h.points k l).trans (by gcongr)
  have n k := m.mul (h.valid_mul k) (h.apart i k)
  have e k : (M * (X k * G k)).rank = (M * W).rank := congrArg (M.rank * ·) (h.rank_eq k)
  have a z := On.compl (h.kernel_on z) (h.off.mono_left i)
  refine (carries_mul_iff m (h.valid_mul l) (h.valid_mul k) (h.apart i l) (h.apart i k) a (h.le k) p.le).1 <| (f k l).carries (n k)
    (fun z => sup_le (sup_le_sup_left (h.le l z) _) (sup_le_sup_left (h.le k z) _)) (by rw [e, e]) p.le q (((n l).balancedAt_iff p).1 ?_) (e l ▸ r) ?_ le
  · rw [Space.toSample_mul m (h.valid_mul l) (h.apart i l)]
    exact b.mul ((h.valid_mul l).hasRank _) p q.le (h.valid_mul l).rank_pos.le
  · rw [e, mul_source M, m.share_inf _ (On.compl (h.valid_mul k).source_on (h.apart i k)) a, mul_rank, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.gauss k) m.rank_pos.le

end IsRoof

variable [Complete E] [IsRich E]

theorem exists_isRoof {B : Space ℋ.K ℋ.Q.P} {Q : Set Site} {Y : Bool → ℋ.K.Sub Unit} {Z : Bool → Sys (Fun E)} {Z'} (x : ∀ k, ℋ.Holds u (Z k) (X k))
    (b : ℋ.Holds u Z' B) (o : ∀ k, (Z k * Z').Over (surface S j).const (surface S j).field) (d : Disjoint (X true).sites (X false).sites) (t : T.Countable)
    (dT : ∀ k, Disjoint T (X k).sites) (q : Q.Countable) (dB : Disjoint (T ∪ (X true * X false).sites) (B.sites ∪ Q)) (p : 0 < H) (e : 0 < ξ)
    (y : ∀ k, Y k ≤ (X k * B).source ∧ On ((X k * B).sites ∪ Q) (Y k) ∧ (X k * B).rank ≤ rk (Y k) ∧
      (1 - ξ) * H ≤ (X k * B).share ℋ.Q.w (fun _ => H) (ValuedField.lat (Y k))) :
    ∃ G U, ℋ.IsRoof X G (X true * X false * B) T U H (2 * ξ) ∧ (X true * X false * B).sites ∪ Q ⊆ U ∧ ∀ k, (G k).source ≤ Y !k := by
  set W := X true * X false * B
  have eW k : X k * (X (!k) * B) = W := by cases k <;> simp [W, mul_assoc, mul_left_comm]
  have d₁ k : Disjoint (T ∪ (X k).sites) (B.sites ∪ Q) := dB.mono_left (by cases k <;> simp only [mul_sites] <;> grind)
  have d₂ k : Disjoint (T ∪ (X k).sites) ((X (!k) * B).sites ∪ Q) := by
    have := d₁ k; have := dT !k; have : Disjoint (X k).sites (X !k).sites := by cases k; exacts [d.symm, d]
    simp_all
  have d₃ k := (disjoint_union_right.1 (d₂ k)).1
  have d₄ k := (disjoint_union_left.1 (d₃ k)).2
  have n k := (x k).mul b ((d₁ k).mono subset_union_right subset_union_left)
  have w : ℋ.Holds u _ W := eW true ▸ (x true).mul (n _) (d₄ _)
  choose g le on r s using fun k => (n !k).exists_section (o _) w_mem (y _).1 (y _).2.2.1 (t.union (x k).valid.countable) (d₃ k) (On.compl (y _).2.1 (d₂ k)) e
  obtain ⟨V, c, v⟩ := Sys.exists_sites (g true) (g false)
  have v k : On V (g k) := by cases k; exacts [v.2, v.1]
  let U := W.sites ∪ Q ∪ V \ T
  have off : Disjoint T U := by
    have := dT true; have := dT false; have := (disjoint_union_left.1 dB).1
    refine disjoint_union_right.2 ⟨?_, disjoint_sdiff_right⟩
    simp only [W, mul_sites, disjoint_union_right] at *; tauto
  have sub k : (X k).sites ⊆ U := fun _ m => .inl (.inl (eW k ▸ .inl m))
  let G k : Space ℋ.K ℋ.Q.P := .const (U \ (X k).sites) (g k)
  have const k : (G k).IsConst := isConst_const (((w.valid.countable.union q).union (c.mono sdiff_subset)).mono sdiff_subset)
    (On.mono (On.inter (v k) (on k)) (by simp only [U]; grind)) (r k ▸ (n _).valid.rank_pos)
  have rank k : (X k * G k).rank = W.rank := by rw [← eW k, mul_rank, mul_rank (X k), ← r k]; rfl
  have ker k z : (X k * G k).kernel z ≤ W.kernel z := by rw [← eW k]; simp [G]
  have src k : (X k * G k).source ≤ W.source := eW k ▸ inf_le_inf_left _ ((le k).trans (y _).1)
  have gen k : (1 - 2 * ξ) * H * W.rank ≤ ℋ.Q.w.lenShare (W.vanish fun _ => H) (X k * G k).lat := by
    have o : On (X k).sitesᶜ (g k) := On.mono (on k) (by simp)
    rw [w.valid.lenShare_eq, mul_comm, (x k).valid.lat_mul_lat (N := G k) o]
    refine mul_le_mul_of_nonneg_left ?_ w.valid.rank_pos.le
    rw [← eW k, show (G k).lat = ValuedField.lat (g k) from rfl,
      share_mul_left (X := ValuedField.lat (g k)) (x k).valid (n _).valid (d₄ k) _ _ (by unfold ValuedField.lat; sites) (lat_mono ((le k).trans (y _).1)).within]
    linarith [s k H p.le (fun _ => H) fun _ => ⟨p.le, le_rfl⟩, (y !k).2.2.2]
  refine ⟨G, U, ⟨fun k => (x k).valid, const, fun k => disjoint_union_left.2 ⟨off.mono_right sdiff_subset, disjoint_sdiff_right⟩, off,
    fun k => union_sdiff_cancel (sub k), rank, fun z => On.inl (On.inl (w.valid.kernel_on z)), ker, fun k l => ?_, fun k => ?_⟩, subset_union_left, le⟩
  · rw [carries_iff ((x k).valid.mul (const k).1 disjoint_sdiff_right) (ker k) p.le, rank]
    exact (gen k).trans (ℋ.Q.w.lenShare_mono (fun z => vanish_mono (sup_le (lat_mono (src l)) (lat_mono (src k))) (fun _ => le_rfl) fun _ => le_rfl) le_rfl)
  · have := (gen k).trans (ℋ.Q.w.lenShare_vanish_le (lat_mono (src k)) W.kernel fun _ => le_rfl)
    rw [span_lat, ← w.share_eq γ_mem (src k)] at this
    exact le_of_mul_le_mul_left (by linarith) p

end RankTwoForms.Heights.Huge
