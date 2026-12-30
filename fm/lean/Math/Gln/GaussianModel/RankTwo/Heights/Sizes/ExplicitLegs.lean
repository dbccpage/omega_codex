import Gln.GaussianModel.RankTwo.Heights.Sizes.Defs
import Gln.GaussianModel.RankTwo.Heights.ValuesAtLeg
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullBound

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Lin.Sub Filter Topology ValuedField

variable {ι κ : Type} [Finite ι] [Fintype κ] {θ Λ ε : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (w : Weight P) {N X : K.Sub ι}

theorem loss_kernels (p : 0 < θ) (C : K.Sub (κ × ι)) (A : κ → K.Sub ι) :
    exc (C.reindex (.prodComm ..)) (kernels A) - excMod θ (C.reindex (.prodComm ..)) (kernels A) = exc (.pi A) C - excMod θ (.pi A) C := by
  rw [kernels, excMod_eq_excess _ _ p, Lax.map_reindex, Lax.map_reindex, excess_reindex, excess_reindex, ← excMod_eq_excess _ _ p, excess_swap₂ (Lin.Sub.pi A) C, excMod_swap (.pi A) C p]; ring

theorem lenHull_mem (p : 0 < θ) (o : 0 ≤ Λ) (l : X ≤ N) (B : P → K.Sub ι) :
    w.lenHull Λ (lat X) (vanish (lat N) B fun _ => θ) / θ ∈ Set.Icc (w.hull Λ (redMod θ X) fun z => redMod θ (B z)) (rk X) := by
  rw [Set.mem_Icc, le_div_iff₀' p, div_le_iff₀' p]
  refine ⟨?_, (w.lenHull_le_len Λ _ (Z := twist θ (lat X)) fun _ => le_sup_of_le_left (by gcongr)).trans_eq (by simp [len_twist_self (lat X) p.le])⟩
  rw [← fibMod_lat, ← w.lenHull_eq_hull θ Λ (lat_le_ball X) B]
  exact w.lenHull_mono le_rfl le_rfl fun z => sup_le_sup_right ((twist θ).mono (lat_le_ball N)) _

end

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Tensor Ω] [Complete Ω]
  [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}

theorem Huge.Values.hull_eq {ℋ : Huge S j} {u A B} (h : ℋ.Values u A B) (a : (surface S j).field A) (o : 0 ≤ Λ) (X : E.Sub ι) :
    ℋ.Q.w.hull Λ (ℋ.emb u X) B = rawHull (surface S j).const Λ (Fun.const E X) A := by
  obtain ⟨c, e⟩ := S.surf.along (f := j) (ℋ.emb u) rfl
  rw [← c.rawHull (const_mem S j X) a o, e, Surf.const_eq]
  exact (Points.hull_eq_rawHull ((ℋ.generic_points u).share_eq h.points) ..).trans (by rw [← map_const]; rfl)

namespace Ground.AtPrime
variable {𝒢 : Ground Q R j} {F : Far W} (𝒜 : 𝒢.AtPrime F) {γ : Weight F.Pt} (g : (F.sample R ((𝒜.emb 0).comp j)).IsGeneric γ)

theorem mean_hull : ∃ C > 0, ∀ mean, IsUniform 0 1 mean → ∀ {ι : Type} [Finite ι] {i H H'} {X : E.Sub ι} {A Λ θ} {B : MainLog → F.Pt → F.K.Sub ι},
    𝒢.Sized i H A → 𝒢.Sized i H' (Fun.const E X) → 1 ≤ Λ → 0 < θ → (∀ u, (𝒜.huge g).Values u A (B u)) →
    (mean fun u => F.w.hull Λ (𝒜.emb u X) (B u) - F.w.hull Λ (redMod θ (𝒜.emb u X)) fun z => redMod θ (B u z)) ≤ C * (H' + Λ * H) / θ := by
  obtain ⟨C, pos, h⟩ := 𝒜.losses
  refine ⟨C, pos, fun mean m ι _ i H H' X A Λ θ B sA sX o p v => le_of_forall_pos_le_add fun η e => ?_⟩
  have := m.isMean
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt e (rk X + 2)
  obtain ⟨T, c, x, y⟩ := Site.exists_large ((eventually_on X).and (eventually_on A))
  obtain ⟨n, z, many⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat Λ).sqrt.const_mul 3).eventually_lt_const (u := ε) (by simpa))).exists
  obtain ⟨_, ⟨G, neutral, rfl⟩, off, r, test⟩ := exists_mean_hullTest (𝒢.neutral_isRich.image (𝒜.emb 0)) c o z many
  replace r : n / rk G = Λ := by simpa using r
  have q : 0 < rk G := (div_pos_iff_of_pos_left (by positivity)).1 (one_pos.trans_le (o.trans r.ge))
  have s := (sX.tens_neutral (T := T) neutral (by simpa) (by simpa using off)).reindex (.prodComm ..)
  obtain ⟨D, k, int, le⟩ := h ι n i H (rk G * H') θ (ε * rk G) A ((X.tens G).reindex (.prodComm ..)) sA (by simpa [tens] using s) p (by positivity)
  refine (m.le_integral (g := fun u => D u / rk G + (ε + ε * rk X)) (by fun_prop) fun u _ => ?_).trans ?_
  · obtain ⟨B', v', on⟩ := (𝒜.huge g).exists_values_on u sA.field y
    have near := ((𝒜.huge g).generic_points u).mean_dist (v u).points v'.points
    have one := test F.w ((𝒜.emb u).on x) on
    have two := F.w.mean_excMod_le_hull θ c ((𝒜.emb u).on x) on off
    have three := le u B' v'.points
    have four := F.w.hull_le_add_kernel (Λ := Λ) (redMod θ (𝒜.emb u X)) (fun z => redMod θ (B' z)) fun z => redMod θ (B u z)
    have five : (F.w fun z => exc (redMod θ (B u z)) (redMod θ (B' z))) ≤ 0 :=
      (F.w.mono fun z => ((redMod θ).excess_spec_le ..).trans (excess_le_dist₂ ..)).trans (near.trans (dist_self _)).le
    have e : (𝒜.emb u ((X.tens G).reindex (.prodComm ..))).reindex (.prodComm ..) = (𝒜.emb u X).tens (𝒜.emb 0 G) := by
      rw [← 𝒜.emb_neutral u neutral, Lax.map_reindex, tens, Hom.map_inf]; ext; simp
    have six : F.w.hull Λ (𝒜.emb u X) (B u) = F.w.hull Λ (𝒜.emb u X) B' := ((v u).hull_eq sA.field (by positivity) X).trans (v'.hull_eq sA.field (by positivity) X).symm
    simp only [← loss_kernels p, e] at three
    rw [Weight.map_sub, ← div_le_div_iff_of_pos_right q, sub_div, add_div, mul_div_cancel_right₀ _ q.ne'] at three
    simp only [hullTest, Weight.div_const, Emb.rk_eq, r] at one two
    nlinarith
  rw [MeasureTheory.integral_add (k.div_const _).integrableOn_legBox (by simp), MeasureTheory.integral_div, MeasureTheory.setIntegral_const, real_legBox zero_le_one,
    sub_zero, one_pow, one_smul]
  grw [int, ← small, ← r]; exact le_of_eq (by field)

abbrev legs (l : (0 : ℝ) < 1) : Legs S j where
  toSizes := 𝒢.toSizes
  toHuge := 𝒜.huge g
  lo := 0
  hi := 1
  lt := l
  continuous_emb := 𝒜.continuous_emb
  emb_neutral := 𝒜.emb_neutral
  red_sup := 𝒜.red_sup
  liouville := by
    obtain ⟨C, pos, h⟩ := 𝒜.mean_hull g
    refine ⟨C, pos, fun mean m ι _ i H H' N X A Λ θ B _ le _ sA sX o p v => ?_⟩
    have k u := lenHull_mem F.w p o ((𝒜.emb u).mono le) (B u)
    refine (mean.mono (g := fun u => F.w.hull Λ (𝒜.emb u X) (B u) - F.w.hull Λ (redMod θ (𝒜.emb u X)) fun z => redMod θ (B u z))
      (fun u => sub_le_sub ((v u).hull_eq sA.field o X).ge (k u).1)
      ((Bdd.const _).sub (.of_mem fun u => ⟨(F.w.hull_nonneg _ _ o).trans (k u).1, (k u).2.trans_eq (Emb.rk_eq ..)⟩))).trans ?_
    obtain one | one := le_total 1 Λ
    · exact h mean m sA sX one p v
    have := mul_le_mul_of_nonneg_left (h mean m sA sX le_rfl p v) o
    simp only [F.w.hull_of_le_one (Λ := Λ) _ _ (by simpa) o, F.w.hull_one, ← mul_sub, Weight.const_mul] at this ⊢
    rw [← mul_div_assoc, mul_left_comm] at this
    exact this.trans (by gcongr; nlinarith [sX.nonneg])

end Ground.AtPrime
end RankTwoForms.Heights
