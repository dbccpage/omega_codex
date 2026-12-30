import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Twist.Hulls
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.GaussHullMultiplications

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Heights Heights.Complete
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {M C J Y G G₀ G₁ : K.Mod Unit} {b b' k k' η η' τ θ e Λ D : ℝ}

structure Covers (w : Weight P) (X : Space K P) (k η : ℝ) (M : K.Mod Unit) : Prop where
  valid : X.Valid
  le : M ≤ X.lat
  within : X.lat ≲ M
  lies : Lies X.sites M
  gap : (w fun z => len (twist k X.lat) (M ⊔ sub (X.kernel z))) ≤ η * X.rank

namespace Covers
variable {X N : Space K P}

theorem of_le (w) (x : X.Valid) (i : M ≤ X.lat) (o : Lies X.sites M) (j : twist k X.lat ≤ M) : Covers w X k 0 M :=
  ⟨x, i, ⟨k, j⟩, o, by simp [len_of_le (le_sup_of_le_left j)]⟩

variable (h : Covers w X k η M)
include h

theorem excess_span_kernel_eq_rank (z) : exc (span M) (X.kernel z) = X.rank := by rw [(span.mono h.le).antisymm h.within.span_le, span_lat, h.valid.rank_eq]

theorem bounded : M ≲ ball 0 := (h.le.trans (lat_le_ball _)).within

theorem mul (h' : Covers w N k' η' C) (d : Disjoint X.sites N.sites) : Covers w (X * N) (k + k') (η + η') (M * C) := by
  have ⟨x, i, v, o, g⟩ := h; have ⟨n, i', v', o', g'⟩ := h'; have := x.lies; have := n.lies
  refine ⟨x.mul n d, Space.mul_le_lat x n d i i' o o', by rw [Space.lat_mul x n d]; gcongr, Lies.mul (Lies.inl o) (Lies.inr o'), ?_⟩
  have l (z) := len_smul_target_le (S := N.sites) (Z := twist k X.lat) (N := M) (Y := twist k' N.lat) (M := C) (n.kernel_on z) (On.compl (x.kernel_on z) d.symm)
    (by simpa) (by simpa) h.bounded (by simp)
  simp only [← mul_eq_smul, twist_mul, mul_twist, twist_twist, add_comm k', pow_unit, sup_comm (N.kernel _), h.excess_span_kernel_eq_rank, span_twist, span_lat, n.rank_eq] at l
  have := bdd_len (twist k X.lat) fun z => M ⊔ sub (X.kernel z)
  have := bdd_len (twist k' N.lat) fun z => C ⊔ sub (N.kernel z)
  rw [Space.lat_mul x n d]; refine (w.mono l (.of_le (fun _ => len_nonneg ..) l)).trans ?_
  rw [w.map_add, w.mul_const, w.const_mul, Space.mul_rank]; nlinarith [x.rank_pos, n.rank_pos]

theorem lenHull_le (i : Y ≤ X.lat) (θ : ℝ) (l : 0 ≤ Λ) :
    w.lenHull Λ Y (vanish M X.kernel fun _ => θ) ≤ w.lenHull Λ Y (X.vanish fun _ => θ + k) + Λ * (η * X.rank) := by
  have := h.within
  grw [← h.gap, w.lenHull_le_add_kernel Λ Y (vanish M X.kernel fun _ => θ) (X.vanish fun _ => θ + k)]
  gcongr _ + _ * ?_
  refine w.mono (fun z => ?_) (bdd_len_of_le (M := Y) (fun _ => inf_le_left) (vanish M X.kernel fun _ => θ)) (bdd_len _ fun z => M ⊔ sub (X.kernel z))
  rw [← len_twist θ (twist k X.lat) (M ⊔ sub (X.kernel z)), twist_twist, Hom.map_sup, twist_sub, ← len_sup_of_le (Y := twist (θ + k) X.lat) le_sup_right]
  exact len_mono_left inf_le_right _ (by simp only [Space.vanish, vanish]; within)

end Covers

theorem generates [w.IsMean] {H : Space K P} (h : H.Valid) (i : J ≤ G) (j : G ≤ H.lat) (p : 0 ≤ τ) :
    (w fun z => len (G ⊔ twist b H.lat) (J ⊔ vanish (G ⊔ twist b H.lat) H.kernel (fun _ => τ) z)) ≤
      H.rank * (τ + H.share w (fun _ => b) G - H.share w (fun _ => b + τ) J) := by
  let V := H.vanish fun _ => b + τ
  have u : G ⊔ twist b H.lat ≲ᵤ V := .vanish (by fun_prop) (by within)
  have t : w.lenShare V (twist b H.lat) = H.rank * τ := by
    simpa [h.lenShare_eq w fun _ => τ, h.share_self w fun _ => p, add_comm] using w.lenShare_twist b (H.vanish fun _ => τ) H.lat
  refine (w.lenShare_mono (C := fun z => V z ⊔ J) (fun z => ?_) le_rfl u.sup_left).trans ?_
  · simp only [V, Space.vanish, vanish, Hom.map_sup, twist_twist, add_comm τ]; order
  have := w.lenShare_mono (B := fun z => V z ⊔ twist b H.lat) (C := H.vanish fun _ => b) (fun z => by simp only [V, Space.vanish, vanish]; order) (le_refl G)
  rw [w.lenShare_quot (le_sup_of_le_left i) V u, w.lenShare_sup V _ _ u]
  linarith [h.lenShare_eq w (fun _ => b) G, h.lenShare_eq w (fun _ => b + τ) J]

variable {𝓢 : Surface K P} {X H : Frame K P} {m m' s : Level}

variable (𝓢) in
structure Exactly (H : Frame K P) (m : Level) (b τ e : ℝ) (G : K.Mod Unit) : Prop where
  le : G ≤ H.lat
  lies : Lies H.sites G
  defect : H.defect 𝓢 m b G ≤ e
  generates : τ - e ≤ H.share 𝓢.g (fun _ => b + τ) G

theorem Covers.mul_le (c : Covers w X.toSpace k η M) (x : X.Valid) (h : H.Valid) (d : Disjoint X.sites H.sites) (c' : Covers w H.toSpace k' η' C) (i : Y ≤ M)
    (o : Lies X.sites Y) (y : X.defect 𝓢 m b Y ≤ e) : Y * C ≤ M * C ∧ Lies (X.sites ∪ H.sites) (Y * C) ∧ (X.toSpace • H).defect 𝓢 m b (Y * C) ≤ e := by
  have := c.lies; have := c'.lies; have := h.lies; have := c'.le; have j := i.trans c.le
  refine ⟨by gcongr, by sites, le_trans ?_ ((Frame.defect_right x h d (by sites) j.within).trans_le y)⟩
  exact (h.smul x.toValid d).defect_mono 𝓢 (by gcongr) le_rfl le_rfl (Space.mul_le_lat x.toValid h.toValid d j le_rfl o h.lies).within

theorem defect_mul (x : X.Valid) (h : H.Valid) (d : Disjoint X.sites H.sites) (i : Y ≤ X.lat) (o : Lies X.sites Y) (y : X.defect 𝓢 m b Y ≤ η)
    (g : Exactly 𝓢 H (s - m) b' τ e G) : (X.toSpace • H).defect 𝓢 s (b + b') (Y * G) ≤ η + e := by
  have u := Frame.share_mul_le h x.toValid d i g.le o (Lies.compl g.lies d) 𝓢.w (fun z => m (𝓢.plane z)) fun z => (s - m) (𝓢.plane z)
  have v := Frame.share_mul_le h x.toValid d i g.le o (Lies.compl g.lies d) 𝓢.g (fun _ => b) fun _ => b'
  simp only [← MeasureTheory.SimpleFunc.add_apply, add_sub_cancel] at u
  have := g.defect
  unfold Frame.defect at *; linarith

theorem pieces_le (x : X.Valid) (h : H.Valid) (d : Disjoint X.sites H.sites) (c : Covers 𝓢.g X.toSpace k η M) (j : J ≤ M) (i : Y ≤ M)
    (oJ : Lies X.sites J) (oY : Lies X.sites Y) (dJ : X.defect 𝓢 m b J ≤ η) (dY : X.defect 𝓢 m' b Y ≤ η)
    (g₀ : Exactly 𝓢 H (s - m) b' τ e G₀) (g₁ : Exactly 𝓢 H (s - m') b' τ e G₁) (pb : 0 ≤ b') (p : 0 < τ) (q : τ ≤ θ) (l : 0 ≤ Λ)
    (top : letI F := H.toSpace • X; ∀ Z ≤ F.lat, F.defect 𝓢 s (b + b') Z ≤ 2 * (η + e) → F.hull 𝓢 (θ + (k + b')) Λ Z ≤ D) :
    𝓢.g.lenHull (Λ * X.κ) J (vanish M X.kernel fun _ => τ) + 𝓢.g.lenHull (Λ * X.κ) Y (fun z => vanish M X.kernel (fun _ => τ) z ⊔ J) ≤
      (τ * ((D + Λ * η) / θ) + 6 * Λ * e) * (X.κ * X.rank) := by
  have := g₀.lies; have := g₁.lies; have := h.lies; have := x.hasLim; have := x.κ_pos; have := x.rank_pos; have := p.trans_le q
  have le := sup_le g₀.le g₁.le
  have g := Covers.of_le 𝓢.g h.toValid (sup_le le (twist_le _ pb)) (by sites) le_sup_right
  have gen {m G} (t : Exactly 𝓢 H m b' τ e G) (i : G ≤ G₀ ⊔ G₁) := (generates (w := 𝓢.g) (b := b') h.toValid i le p.le).trans <|
    mul_le_mul_of_nonneg_left (c := 3 * e) (by
      linarith [t.generates, h.share_sup_le 𝓢.g (fun _ => b') G₀ G₁ le.within, (h.gauss_le 𝓢 _ _ _ g₀.le.within).trans g₀.defect,
        (h.gauss_le 𝓢 _ _ _ g₁.le.within).trans g₁.defect]) h.rank_pos.le
  have z := sup_le (Space.mul_le_lat x.toValid h.toValid d (j.trans c.le) g₀.le oJ g₀.lies) (Space.mul_le_lat x.toValid h.toValid d (i.trans c.le) g₁.le oY g₁.lies)
  rw [show H.toSpace • X = ⟨X.toSpace * H.toSpace, X.κ⟩ from congrArg (Frame.mk · X.κ) (mul_comm ..)] at top
  have top := top _ z <| ((h.smul x.toValid d).defect_sup_le 𝓢 s (b + b') _ _ z.within).trans <| by
    linarith [defect_mul x h d (j.trans c.le) oJ dJ g₀, defect_mul x h d (i.trans c.le) oY dY g₁]
  have := h.rank_pos
  dsimp only [Frame.hull, Space.mul_rank] at top
  refine le_of_mul_le_mul_left ((two_hulls_le 𝓢.g (Λ := Λ * X.κ) x.kernel_on (fun z => On.compl (h.kernel_on z) d) c.excess_span_kernel_eq_rank g.excess_span_kernel_eq_rank c.bounded g.bounded c.lies
    (Lies.compl g.lies d) (by positivity) h.rank_pos.le i j (le_sup_of_le_left le_sup_left) (le_sup_of_le_left le_sup_right) p q).trans ?_) h.rank_pos
  grw [gen g₀ le_sup_left, gen g₁ le_sup_right, show (fun z => X.kernel z ⊔ H.kernel z) = (X.toSpace * H.toSpace).kernel from rfl,
    (c.mul g d).lenHull_le z θ (by positivity), (div_le_iff₀ (by positivity)).1 top, Space.mul_rank]
  exact le_of_eq (by ring)

end RankTwoForms.Congruence.Fibre.Twist
