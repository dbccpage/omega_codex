import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.BlindFields.TypicalPoints
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.BlindFields.Galois

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass GaussianFoundations.Flag Finset Filter Topology Algebraicity₂ Algebraicity₂.DeFinettiTheory
open Remote.Good (chance exists_event)
open Algebraicity₂.BlindNearClassOrthogonality (Pair)

variable {K F M : Ground} {e : K.Hom F} (j : F.Hom M) {Ω : Lin} [Tensor Ω] [Complete Ω] {Y : Ω.Sub Unit}

local notation "𝒱" => hyperfilter ℕ

theorem exists_state_below {f : SitedFieldEmbedding F.k Ω} (h : Averaged e.emb f Y) (big : 1 / 2 ≤ rk Y) :
    ∃ S : Set Site, S.Countable ∧ ∀ P : Spins, S ⊆ P.sites {0} → ∀ (tests : Finset (ℕ × F.k.Sub Unit)), ∀ δ > 0, ∀ ε > 0,
      ∃ (N : Ground) (b : K.Hom N) (p : Pair b (j.comp e)) (ρ : RankOneConstantFlag N.k), Typical p ∧ IsState (P.sites {0}) ρ ∧ (∀ t, ρ t = ⊥ ∨ ρ (t / (1 + δ)) = ⊤) ∧ ∀ t ∈ tests,
        (P.statePower (state (1 + δ * rk Y)⁻¹ δ (ind Y)) t.1).meanOn (f t.2) - ε ≤ (P.statePower (img p.left.emb.toEmb ρ) t.1).meanOn (p.right.emb (j.emb t.2)) := by
  classical
  obtain ⟨S, s, h⟩ := h; obtain ⟨T, t, o⟩ := exists_on Y
  refine ⟨_, s.union t, fun P l tests δ δ0 ε ε0 => ?_⟩
  replace o := On.mono (On.inr o) l
  have a0 : 0 < (1 + δ * rk Y)⁻¹ := by positivity
  have sum : (1 + δ * rk Y)⁻¹ * (1 + δ * rk Y) = 1 := inv_mul_cancel₀ (by positivity)
  generalize (1 + δ * rk Y)⁻¹ = a at *
  have y := isState_state o a0 δ0 sum
  obtain ⟨d, deg⟩ := Finite.exists_le fun t : tests => t.1.1
  choose Z oZ same using fun t => exists_test P (deg t) t.1.2
  obtain ⟨π, π0, h⟩ := h P (Set.subset_union_left.trans l) ({range d} ×ˢ range (d + 1) ×ˢ univ.image Z) (ε / 2 / (a ^ d * (1 + δ) ^ d)) (by positivity)
  obtain ⟨N, W, oW, event⟩ := exists_event oZ (fun t => (P.statePower (state a δ (ind Y)) d).meanOn (f (Z t)) - ε / 2) one_pos (half_pos ε0) (half_pos (half_pos π0))
  simp only [one_pow, mul_one] at event
  choose u th le using fun m => h m {W}
  obtain ⟨v, th, lim⟩ := exists_thresholds (j.comp e).emb th
  obtain ⟨σ, sys, ge⟩ := exists_system ((j.comp e).emb.upow _) th a0 δ0 sum big (rk_le_one Y)
  obtain ⟨Θ, p, off, old⟩ := exists_swap sys
  obtain ⟨B, _, ρ, I, 𝒰, _, A, const, st, ratio, l⟩ := exists_module (θ := π * (1 / 2)) sys p off old (by positivity) (by positivity)
      ((udiag 𝒱 _).on (j.emb.on oW)) fun n l => by
    refine le_trans (ge_of_tendsto (tendsto_finsetSum _ fun k _ => (lim ..).const_mul _) ?_) (ge ..)
    filter_upwards [(eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop] with m big
    refine (le m _ (range_mono big) W (by simp) (a ^ #(range n) * weight δ ·) _ (fun k => by have := weight_pos δ0 k; dsimp; positivity) fun L X o r k => ?_).trans_eq
      (sum_congr rfl fun k _ => ?_)
    · have x := isState_state o a0 δ0 (r ▸ sum)
      rw [card_range, ← meanOn_statePower x a0 δ0, ← pair_ind, P.pair_statePower x ⟨(isLat_class _).ind (L.j.on oW), _, _, Shadow.lawSupportedIn_ind _⟩ l, pair_ind]
      refine ((event L.j.toPoint x.bounded x.on x.mean).1 fun t => ?_).le
      rw [chance, meanOn_statePower x a0 δ0, meanOn_statePower y a0 δ0]
      refine le_trans (Eq.le ?_) (sum_le_sum fun b m => mul_le_mul_of_nonneg_left (k (range d, b, Z t) (by simp only [mem_product, mem_singleton, m, mem_image_of_mem Z (mem_univ t), and_self]))
        (by have := weight_pos δ0 b; positivity))
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_weight]; congr 1; field_simp
    rw [← (Map.isEmb_ofEmb j.emb.toEmb).meanOn]; rfl
  obtain ⟨U, c, oW⟩ := exists_on (udiag 𝒱 _ (j.emb W))
  obtain ⟨X, c, c0, mod, point⟩ := exists_stack (j := B.j) (d := (udiag 𝒰 _).comp ((j.comp e).emb.upow 𝒱)) (φ := (MatrixExtension.map (((j.comp e).emb.upow 𝒱).upow 𝒰)).comp A)
    (fun X => by simp [show A (B.j X) = _ from fEmb_congr const X]) (P.isWeight_statePower st.bounded N) c
  rw [mod _ (SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ oW))] at l
  obtain ⟨b, p, typ, l⟩ := exists_typical (j.comp e) ((K.upow 𝒱).toMap B.j) 𝒰 A X (j.emb W) (θ := π / 2 / 2 / c) const ((div_lt_iff₀' c0).2 (lt_of_lt_of_le (by linarith) l))
  refine ⟨_, b, p, ρ, typ, st, fun t => by convert ratio t using 3; field_simp, fun t m => ?_⟩
  have st' : IsState (P.sites {0}) (img p.left.emb.toEmb ρ) := ⟨fun t => p.left.emb.on (st.on t), IsWeight.map st.bounded _, ((Map.isEmb_ofEmb _).mean _).trans st.mean⟩
  rw [div_le_iff₀' c0, ← point p.left.emb _ (p.right.emb.on ((udiag 𝒱 _).on_iff.1 oW)), P.img_statePower st.bounded] at l
  let g := p.right.emb.comp j.emb
  refine le_trans ?_ (((event g.toPoint st'.bounded st'.on st'.mean).2 l ⟨t, m⟩).trans_eq (same _ g st'))
  rw [same _ f y]; linarith

variable {j} in
theorem exists_state {f : SitedFieldEmbedding M.k Ω} (gal : j.emb.range.IsGalois) (h : Averaged e.emb (f.comp j.emb) Y) (big : 1 / 2 ≤ rk Y) :
    ∃ S : Set Site, S.Countable ∧ ∀ P : Spins, S ⊆ P.sites {0} → ∀ (tests : Finset (ℕ × M.k.Sub Unit)), ∀ δ > 0, ∀ ε > 0,
      ∃ (Q : Residue (j.comp e)) (ρ : RankOneConstantFlag Q.N.k), IsLimit Q ∧ IsState (P.sites {0}) ρ ∧ (∀ t, ρ t = ⊥ ∨ ρ (t / (1 + δ)) = ⊤) ∧ ∀ t ∈ tests,
        (P.statePower (state (1 + δ * rk Y)⁻¹ δ (ind Y)) t.1).meanOn (f t.2) - ε ≤ (P.statePower (img Q.near.emb.toEmb ρ) t.1).meanOn (Q.far.emb t.2) := by
  obtain ⟨S, s, h⟩ := exists_state_below j h big; obtain ⟨T, t, o⟩ := exists_on Y
  refine ⟨_, s.union t, fun P l tests δ δ0 ε ε0 => ?_⟩
  obtain ⟨n, W, c, c0, k⟩ := exists_galois_test gal f (isState_state (a := (1 + δ * rk Y)⁻¹) (On.mono (On.inr o) l) (by positivity) δ0 (inv_mul_cancel₀ (by positivity)))
    (fun t : tests => t.1.1) (fun t => t.1.2) ε0
  obtain ⟨N, b, p, ρ, typ, st, ratio, le⟩ := h P (Set.subset_union_left.trans l) {(n, W)} δ δ0 c c0
  obtain ⟨g, fix, k⟩ := k p.right.emb (x := img p.left.emb.toEmb ρ)
    ⟨fun t => p.left.emb.on (st.on t), IsWeight.map st.bounded _, ((Map.isEmb_ofEmb _).mean _).trans st.mean⟩ (by simpa using le)
  let γ : M.Hom M := ⟨g, j.change.cancel j.change fix⟩
  have comm : (j.comp e).comp K.id = γ.comp (j.comp e) := Ground.Hom.ext (congrArg (·.comp e.emb) fix.symm)
  exact ⟨⟨N, p.Ω, b, p.left, p.right.comp γ, (pull p γ comm).comm⟩, ρ, fun _ _ _ _ _ _ h => h N _ (pull p γ comm) (typ.pull γ comm), st, ratio, fun t m => by simpa [γ] using k ⟨t, m⟩⟩

end RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct
