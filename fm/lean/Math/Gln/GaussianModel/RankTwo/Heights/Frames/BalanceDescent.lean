import Gln.GaussianModel.RankTwo.Heights.Frames.RuzsaLengths
import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Set
variable {θ η ξ ε μ μ' Λ τ ρ : ℝ}

namespace Space
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} [v.IsMean] {R : K.Sub Unit} {W C B F : Space K P}

def Spans (W C : Space K P) (Z : K.Mod Unit) (ρ e : ℝ) : Prop :=
  ∀ J ≤ W.lat, W.lat ≲ J → Lies W.sites J → len (W * C).lat (J * C.lat ⊔ Z) ≤ ρ * C.rank * (len W.lat J + e * W.rank)

variable (w : W.Valid) (c : C.Valid) (d : Disjoint W.sites C.sites)
include w c d

theorem IsRel.spans (r : (W * C).IsRel v R (ε ^ 2) (ρ * μ)) (h : W.toSample₂.BalancedAt v θ (ε ^ 2) μ) (b : B.Valid) (d' : Disjoint (W.sites ∪ C.sites) B.sites)
    (s : (W * B).Sparse v (fun _ => θ) μ' (4 * (θ * ε ^ 2))) (k : (C * B).toSample₂.BalancedAt v θ (ε ^ 2) (ρ * μ')) (e' : ε ≤ 1) (e : 0 < ε := by positivity)
    (p : 0 < θ := by positivity) (q : 0 < μ := by positivity) (q' : 0 < μ' := by positivity) (o : 0 < ρ := by positivity) :
    W.Spans C ((W * C).zero θ R) ρ (9 * ε * θ * μ) := by
  intro J i n j
  have := w.rank_pos; have := c.rank_pos; have := sub_nonneg.2 e'
  have pen := isPencil (J := (W * C).zero θ R) w c d (by within)
  obtain ⟨Y, y⟩ := pen.exists_isHallMin ((1 - ε) * ρ * C.rank)
  have h₁ := s.share_le w c b d d' (fun _ => ⟨p.le, le_rfl⟩) (zero_le ..) (r.lies θ) k y
  have h₁ : W.share v (fun _ => θ) Y ≤ 6 * ε * θ := le_of_mul_le_mul_left (by linarith [r.share_zero (m := fun _ => θ) fun _ => le_rfl]) e
  have ee : ε ^ 2 ≤ ε := by nlinarith
  have h₂ : μ * W.rank * (θ - 6 * ε * θ - θ * ε) ≤ len W.lat Y :=
    le_trans (by gcongr; simp) (w.le_len (m := fun _ => θ) h (fun _ => ⟨p.le, le_rfl⟩) y.le y.within)
  have h₃ := y.eq.trans_le (pen.hallLen_le ((1 - ε) * ρ * C.rank) i n (by sites))
  rw [← mul_eq_smul _ J, mul_comm _ J] at h₃
  have h₄ := r.len_zero θ
  rw [len_eq_of_le_left (mul_le_lat w c d i le_rfl j c.lies) ((W * C).zero θ R), mul_rank] at h₄
  have := len_nonneg W.lat J
  linarith [mul_le_mul_of_nonneg_left h₂ y.nonneg, len_nonneg (C.lat • Y) ((W * C).zero θ R),
    show 0 ≤ ε * ρ * C.rank * (len W.lat J + (1 + 6 * ε) * μ * W.rank * θ) by positivity]

theorem Spans.balancedAt (s : W.Spans C ((W * C).zero θ R) ρ (9 * τ ^ 2 * θ * μ)) (r : (W * C).IsRel v R ξ μ') (h : W.toSample₂.BalancedAt v θ ξ μ) (x : ξ ≤ τ)
    (f : F.Valid) (d' : Disjoint (W.sites ∪ C.sites) F.sites) (k : (C * F).toSample₂.BalancedAt v θ η (ρ * Λ)) (e : 0 ≤ η := by positivity)
    (t : 0 < τ := by positivity) (p : 0 < θ := by positivity) (q : 0 < μ := by positivity) (l : 0 ≤ Λ := by positivity) (o : 0 < ρ := by positivity) :
    (W * F).toSample₂.BalancedAt v θ (η + 12 * τ) Λ := by
  have := w.rank_pos; have := c.rank_pos; have := f.rank_pos
  have pen := isPencil (J := (W * C).zero θ R) w c d (by within)
  have wf := (disjoint_union_left.1 d').1
  obtain ⟨Y, y⟩ := pen.exists_isHallMin ((1 + τ) * ρ * C.rank)
  have a : Lies W.sites Y := y.lies w.lies (union_comm .. ▸ r.lies θ)
  have h₁ := y.mul_len_le le_rfl pen.off
  simp only [← mul_eq_smul, mul_comm C.lat, ← lat_mul w c d] at h₁
  have h₁ : len W.lat Y ≤ μ * W.rank * (9 * τ * θ) := le_of_mul_le_mul_left (by linarith [s Y y.le y.within a]) (show 0 < τ * ρ * C.rank by positivity)
  have h₂ := le_of_mul_le_mul_left ((w.le_len (m := fun _ => θ) h (fun _ => ⟨p.le, le_rfl⟩) y.le y.within).trans h₁) (by positivity)
  rw [show (v fun _ => θ) = θ by simp] at h₂
  refine (w.mul f wf).balancedAt_of_le_len fun V i b n => ?_
  have n : (W * F).lat ≲ V := ⟨θ, n⟩
  have h₃ := le_len_of_isHallMin (m := fun _ => θ) w c f d d' (fun _ => ⟨p.le, le_rfl⟩) (zero_le ..) (r.lies θ) y k i n b
  have h₄ := len_mono_left (mul_le_lat w f wf y.le le_rfl a f.lies) V
  have u : 0 ≤ Λ * (W.rank * F.rank) := by positivity
  have h₅ : Λ * (W.rank * F.rank) * (θ - (W * F).share v (fun _ => θ) V - θ * (η + 11 * τ)) ≤ (1 + τ) * len (W * F).lat V := by
    refine le_of_mul_le_mul_left (le_trans (le_trans ?_ h₃) ?_) o
    · simp only [← mul_assoc]; gcongr _ * ?_
      linarith [r.share_zero (m := fun _ => θ) fun _ => le_rfl, mul_le_mul_of_nonneg_left x p.le]
    · rw [← mul_assoc, mul_comm ρ]; gcongr _ * ?_
  rw [mul_rank]
  obtain z | z := le_total (len (W * F).lat V) (Λ * (W.rank * F.rank) * θ)
  · linarith [mul_le_mul_of_nonneg_left z t.le]
  · refine le_trans ?_ z; gcongr _ * ?_
    linarith [(w.mul f wf).share_nonneg v (fun _ => θ) V, show 0 ≤ θ * (η + 12 * τ) by positivity]

end Space

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E)

structure Fits (ξ μ : ℝ) (X : Sys (Fun E)) : Prop where
  «over» : X.Over (surface S j).const (surface S j).field
  hull : ∃ Λ > 0, X.hull (surface S j).const Λ ≤ (1 + ξ) * μ ∧ X.hull (surface S j).const Λ ≤ ξ * Λ

variable {S j} {ℋ : Huge S j} {u : MainLog} {X O T Z Z' : Sys (Fun E)} {v : Weight ℋ.Q.P} {N W C : Space ℋ.K ℋ.Q.P} {B F : Samp ℋ.K ℋ.Q.P}

theorem Fits.exists_isRel (h : Fits S j ξ μ X) (n : ℋ.Holds u X N) : ∃ R ≤ N.source, ∀ v ∈ ℋ.means, N.IsRel v R ξ μ := by
  obtain ⟨Λ, l, a, b⟩ := h.hull
  obtain ⟨R, i, o, k⟩ := n.exists_relations Λ
  have p := n.valid.rank_pos.le
  exact ⟨R, i, fun v m => ⟨n.valid, o, by linarith [k v m, mul_le_mul_of_nonneg_right a p, mul_nonneg l.le (v.share_nonneg N.kernel R)],
    le_of_mul_le_mul_left (by linarith [k v m, mul_le_mul_of_nonneg_right b p, exc_nonneg N.source R]) l⟩⟩

structure Huge.Precedes (ℋ : Huge S j) (u : MainLog) (v : Weight ℋ.Q.P) (θ ξ μ ρ : ℝ) (O T : Sys (Fun E)) (W C : Samp ℋ.K ℋ.Q.P) : Prop where
  balanced : W.BalancedAt v θ ξ μ
  fits : Fits S j ξ (ρ * μ) (O * T)
  larger : ∃ Z B, ∃ μ' > 0, Z.Over (surface S j).const (surface S j).field ∧ ℋ.IsLattice u Z B ∧ Fits S j ξ μ' (O * Z) ∧
    (W * B).BalancedAt v θ ξ μ' ∧ (C * B).BalancedAt v θ ξ (ρ * μ')

namespace Huge.Precedes

theorem close {W C W' C'} (h : ℋ.Precedes u v θ ξ μ ρ O T W C) (w : W.Close v W') (c : C.Close v C') (p : 0 < θ := by positivity) (q : 0 ≤ μ := by positivity)
    (o : 0 ≤ ρ := by positivity) : ℋ.Precedes u v θ ξ μ ρ O T W' C' :=
  let ⟨Z, B, μ', l, z, b, f, x, y⟩ := h.larger
  ⟨w.balancedAt h.balanced, h.fits, Z, B, μ', l, z, b, f, (w.mul B).balancedAt x, (c.mul B).balancedAt y⟩

theorem spans (h : ℋ.Precedes u v θ (ε ^ 2) μ ρ O T W.toSample₂ C.toSample₂) (m : v ∈ ℋ.means) (w : ℋ.Holds u O W) (c : ℋ.Holds u T C) (d : Disjoint W.sites C.sites)
    (e' : ε ≤ 1) (e : 0 < ε := by positivity) (p : 0 < θ := by positivity) (q : 0 < μ := by positivity) (o : 0 < ρ := by positivity) :
    ∃ R, (∀ v ∈ ℋ.means, (W * C).IsRel v R (ε ^ 2) (ρ * μ)) ∧ W.Spans C ((W * C).zero θ R) ρ (9 * ε * θ * μ) := by
  have := isMean_of_mem m
  obtain ⟨Z, _, μ', l, z, b, f, x, y⟩ := h.larger
  obtain ⟨B, b, d', k⟩ := b.exists_holds z (w.valid.countable.union c.valid.countable)
  obtain ⟨wb, cb⟩ := disjoint_union_left.1 d'
  obtain ⟨R, -, r⟩ := h.fits.exists_isRel (w.mul c d)
  obtain ⟨_, -, r'⟩ := f.exists_isRel (w.mul b wb)
  exact ⟨R, r, (r v m).spans w.valid c.valid d h.balanced b.valid d'
    ((r' v m).sparse (Space.toSample_mul w.valid b.valid wb ▸ ((k v m).mul_left _).balancedAt x)) (Space.toSample_mul c.valid b.valid cb ▸ ((k v m).mul_left _).balancedAt y) e'⟩

theorem balancedAt {W C} (h : ℋ.Precedes u v θ ((τ ^ 2) ^ 2) μ ρ O T W C) (m : v ∈ ℋ.means) (w : ℋ.IsLattice u O W) (c : ℋ.IsLattice u T C) (f : ℋ.IsLattice u X F)
    (ov : ∀ Z ∈ [O, T, X], Z.Over (surface S j).const (surface S j).field) (b : (C * F).BalancedAt v θ η (ρ * Λ)) (t' : τ ≤ 1) (t : 0 < τ := by positivity)
    (e : 0 ≤ η := by positivity) (p : 0 < θ := by positivity) (q : 0 < μ := by positivity) (l : 0 ≤ Λ := by positivity) (o : 0 < ρ := by positivity) :
    (W * F).BalancedAt v θ (η + 12 * τ) Λ := by
  have := isMean_of_mem m
  obtain ⟨W', w, -, kw⟩ := w.exists_holds (ov _ (by simp)) countable_empty
  obtain ⟨C', c, d, kc⟩ := c.exists_holds (ov _ (by simp)) w.valid.countable
  obtain ⟨F', f, d', kf⟩ := f.exists_holds (ov _ (by simp)) (w.valid.countable.union c.valid.countable)
  obtain ⟨wf, cf⟩ := disjoint_union_left.1 d'
  have h := h.close (kw v m) (kc v m)
  obtain ⟨R, r, s⟩ := h.spans m w c d (pow_le_one₀ t.le t')
  have := s.balancedAt w.valid c.valid d (r v m) h.balanced (pow_mul τ 2 2 ▸ pow_le_of_le_one t.le t' (by simp)) f.valid d'
    (Space.toSample_mul c.valid f.valid cf ▸ ((kf v m).mul_left _).balancedAt (((kc v m).mul _).balancedAt b))
  exact ((kw v m).symm.mul _).balancedAt (((kf v m).symm.mul_left _).balancedAt (Space.toSample_mul w.valid f.valid wf ▸ this))

end RankTwoForms.Heights.Huge.Precedes
