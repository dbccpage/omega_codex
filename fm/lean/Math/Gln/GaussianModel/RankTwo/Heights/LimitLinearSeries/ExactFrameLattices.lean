import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Dimension
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.StandardFrameTransport

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Limit Filter
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} (𝓕 : Frames 𝓢) {τ : Kind} {θ H W Λ : ℝ} {X : Frame K P} {Y D S : K.Mod Unit}

namespace Frame.Valid
variable (x : X.Valid) (m : Level) {k k' t : ℝ}
include x

private theorem defect_twist (l : Y ≤ X.lat) (p : 0 ≤ t) (e : k + t = k') : X.defect 𝓢 m k' (twist t Y) ≤ X.defect 𝓢 m k Y :=
  add_le_add (x.toValid.share_mono _ (twist_le _ p) fun _ => le_rfl) (by simp [Space.share, ← 𝓢.g.lenShare_twist t (X.vanish fun _ => k) Y, e])

private theorem defect_inf (d : D ≤ X.lat) (s : S ≤ X.lat) (e : k + t = k') : X.defect 𝓢 m k' (D ⊓ twist t S) ≤ X.defect 𝓢 m 0 D + X.defect 𝓢 m k S :=
  add_le_add ((x.toValid.share_mono _ inf_le_left fun _ => le_rfl).trans (x.points_le 𝓢 m 0 D)) <| (x.toValid.share_mono _ inf_le_right fun _ => le_rfl).trans <|
    le_trans (by simp [Space.share, ← 𝓢.g.lenShare_twist t (X.vanish fun _ => k) S, e]) (x.gauss_le 𝓢 m k S)

end Frame.Valid

namespace Frames

structure Lattices (τ : Kind) (θ H Λ : ℝ) (X : Frame K P) (D S : K.Mod Unit) : Prop where
  valid : X.Valid
  lies : Lies X.sites D
  lies' : Lies X.sites S
  le : S ≤ D
  le_lat : D ≤ X.lat
  within : X.lat ≲ S
  share : Λ * X.share 𝓢.g (fun _ => τ.k + θ) S ≤ 1
  short : X.len (D ⊓ twist (-θ) S) S ≤ θ * 𝓕.dim τ θ + 1
  big : θ * 𝓕.dim (τ.raise (-(2 * θ))) θ ≤ X.len (D ⊓ twist (-(3 * θ)) S) (twist (-(2 * θ)) S) + 1
  deep : Deep 𝓢.w (X.vanish fun z => τ.m (𝓢.plane z)) (Λ * X.κ) (X.κ * X.rank) X.lat D
  null : ∀ J ≤ X.lat, X.len J S ≤ τ.a * τ.b * X.share 𝓢.w (fun _ => H) J + 1

theorem eventually_lattices [Counted 𝓢] (v : τ.Valid) (p : 0 < θ) (k₀ : 2 * θ ≤ τ.k) (hm : τ.m ≤ H) (hk : τ.k + θ ≤ H) (H₁ : 1 ≤ H) (hW : (τ.a + H) * (τ.b + H) ≤ W)
    (big : 128 * W ^ 5 ≤ Λ) {q : Frame K P × K.Mod Unit → Prop} (h : ∀ᶠ y in 𝓕.complete τ, q y) : ∀ᶠ X in 𝓕.frames τ.a τ.b, ∃ D S, 𝓕.Lattices τ θ H Λ X D S ∧ q (X, D ⊓ twist (-θ) S) := by
  have a0 := v.a; have b0 := v.b
  have ab := mul_pos a0 b0
  have HW : H ≤ W := by nlinarith
  have abW : τ.a * τ.b ≤ W := by nlinarith
  have W₁ := H₁.trans HW
  have Λ0 : 0 < Λ := big.trans_lt' (by positivity)
  have val {t} (l : -τ.k ≤ t) : (τ.raise t).Valid := ⟨a0, b0, v.m, by simp; linarith⟩
  have v₀ : Kind.Valid { τ with k := 0 } := ⟨a0, b0, v.m, le_rfl⟩
  obtain ⟨ε₀, p₀, h⟩ := 𝓕.eventually_complete.1 h
  obtain ⟨ε₁, p₁, h₁⟩ := 𝓕.colength_le v one_half_pos
  obtain ⟨ε₂, p₂, h₂⟩ := 𝓕.colength_le (val (t := -θ) (by linarith)) one_half_pos
  obtain ⟨ε, e0, e⟩ := exists_pos_mul_lt (show 0 < min (min ε₀ ε₁) (min ε₂ (min 1 Λ⁻¹)) by positivity) 11
  simp only [lt_min_iff] at e
  have eΛ : Λ * (11 * ε) ≤ 1 := (mul_le_mul_of_nonneg_left e.2.2.2.le Λ0.le).trans (mul_inv_cancel₀ Λ0.ne').le
  have ex {t} (l : -τ.k ≤ t) := 𝓕.eventually_exists (val l) (𝓕.eventually_holds _ e0)
  have rate := 𝓕.len_le_rate v₀ (d := (64 * W ^ 3)⁻¹) (s := (4 * W ^ 2)⁻¹) rfl hm (by positivity) (by positivity) ⟨by positivity, inv_lt_one_of_one_lt₀ (by nlinarith)⟩
  filter_upwards [h, h₁, h₂, ex (t := θ) (by linarith), 𝓕.eventually_exists v (𝓕.eventually_holds _ e0), ex (t := -(2 * θ)) (by linarith),
    𝓕.eventually_exists (τ := { τ with k := 0 }) v₀ ((𝓕.eventually_holds _ e0).and rate), 𝓕.exists_relations a0 b0 (H := H) (by positivity) e0, 𝓕.balanced a0 b0 (H := H) (by positivity) e0]
    with X h h₁ h₂ ⟨S₁, o₁, x, s₁⟩ ⟨L₁, o₂, _, l₁⟩ ⟨L₃, o₃, _, l₃⟩ ⟨D₁, o₄, ⟨_, d₁⟩, rate⟩ ⟨R, o₅, r⟩ bal
  simp only [Kind.raise_m, Kind.raise_k] at s₁ l₃ h₂
  obtain ⟨S, oS, lS, dS, i₁, i₂, i₃, i₄⟩ : ∃ S, Lies X.sites S ∧ S ≤ X.lat ∧ X.defect 𝓢 τ.m (τ.k + θ) S ≤ 4 * ε ∧ S₁ ≤ S ∧ twist θ L₁ ≤ S ∧ twist (3 * θ) L₃ ≤ S ∧ R ≤ S := by
    have := s₁.le; have := r.le; have := (twist_le _ p.le).trans l₁.le; have := (twist_le (t := 3 * θ) _ (by positivity)).trans l₃.le
    refine ⟨S₁ ⊔ R ⊔ (twist θ L₁ ⊔ twist (3 * θ) L₃), Class.sup _ (Class.sup _ o₁ o₅) (Class.sup _ (lies_twist.2 o₂) (lies_twist.2 o₃)), by order, ?_, by order, by order, by order, by order⟩
    clear rate bal h h₁ h₂
    linarith [x.defect_sup_le 𝓢 τ.m (τ.k + θ) (S₁ ⊔ R) (twist θ L₁ ⊔ twist (3 * θ) L₃), x.defect_sup_le 𝓢 τ.m (τ.k + θ) S₁ R, x.defect_sup_le 𝓢 τ.m (τ.k + θ) (twist θ L₁) (twist (3 * θ) L₃),
      x.defect_mono 𝓢 (le_refl R) hm hk, x.defect_twist (𝓢 := 𝓢) τ.m l₁.le p.le (k := τ.k) rfl, s₁.defect, r.defect, l₁.defect, l₃.defect,
      x.defect_twist (𝓢 := 𝓢) τ.m l₃.le (t := 3 * θ) (k := τ.k + -(2 * θ)) (k' := τ.k + θ) (by positivity) (by ring)]
  obtain ⟨D, oD, lD, dD, j₁, j₂, j₃, j₄⟩ : ∃ D, Lies X.sites D ∧ D ≤ X.lat ∧ X.defect 𝓢 τ.m 0 D ≤ 7 * ε ∧ D₁ ≤ D ∧ L₁ ≤ D ∧ L₃ ≤ D ∧ S ≤ D := by
    have := d₁.le; have := l₁.le; have := l₃.le
    refine ⟨D₁ ⊔ S ⊔ (L₁ ⊔ L₃), Class.sup _ (Class.sup _ o₄ oS) (Class.sup _ o₂ o₃), by order, ?_, by order, by order, by order, by order⟩
    clear rate bal h h₁ h₂
    linarith [x.defect_sup_le 𝓢 τ.m 0 (D₁ ⊔ S) (L₁ ⊔ L₃), x.defect_sup_le 𝓢 τ.m 0 D₁ S, x.defect_sup_le 𝓢 τ.m 0 L₁ L₃, d₁.defect, (l₁.lower x le_rfl v.k).defect,
      (l₃.lower (k := 0) x le_rfl (by linarith)).defect, x.defect_mono 𝓢 (le_refl S) (le_refl τ.m) (add_nonneg v.k p.le)]
  have wS := r.within.trans_le i₄
  have wD := wS.trans_le j₄
  have w (t) : X.lat ≲ D ⊓ twist t S := wD.inf (by simpa)
  have le (t) : D ⊓ twist t S ≤ X.lat := inf_le_of_left_le lD
  have de {t k} (e : τ.k + θ + t = k) : X.defect 𝓢 τ.m k (D ⊓ twist t S) ≤ 11 * ε := by linarith [x.defect_inf (𝓢 := 𝓢) τ.m lD lS e]
  have add {Y Z} (a : Z ≤ Y) (b : Y ≤ X.lat) (w : X.lat ≲ Z) : X.len X.lat Y + X.len Y Z = X.len X.lat Z := by simp only [Frame.len, ← add_div, len_add a b w]
  have c₁ := (x.len_mono le_rfl (le_inf j₂ (twist_le_iff.1 i₂)) l₁.within).trans l₁.len
  have c₃ := (x.len_mono le_rfl (le_inf j₃ (twist_le_iff.1 i₃)) l₃.within).trans l₃.len
  have b {Y} (l : Y ≤ X.lat) : Y ≲ X.lat := l.within
  refine ⟨D, S, ⟨x, oD, oS, j₄, lD, wS, ?_, ?_, ?_, ⟨?_, ?_⟩, fun J l => ?_⟩, h _ ⟨le _, w _, (de (by ring)).trans e.1.1.le, by linarith⟩⟩
  · exact le_trans (by gcongr; linarith [x.gauss_le 𝓢 τ.m (τ.k + θ) S (b lS)]) eΛ
  · linarith [add (le_inf j₄ (le_twist S (neg_nonpos.2 p.le))) (le _) wS, h₁ _ (le (-θ)) (w _) ((de (by ring)).trans e.1.2.le), x.len_mono le_rfl i₁ s₁.within, s₁.len,
      𝓕.colength_raise τ θ]
  · have c := 𝓕.colength_raise (τ.raise (-(2 * θ))) θ
    rw [show (τ.raise (-(2 * θ))).raise θ = τ.raise (-θ) by ext : 1 <;> simp; ring] at c
    have a := add (inf_le_inf_left D (twist_le_twist (show -(3 * θ) ≤ -(2 * θ) by linarith) (le_refl S))) (le _) (w _)
    rw [Frame.len.eq_1 X (D ⊓ _), inf_comm D (twist (-(2 * θ)) S), len_inf_of_le inf_le_left, inf_comm _ D, ← Frame.len] at a
    linarith [h₂ _ (le (-(2 * θ))) (w _) ((de (by ring)).trans e.2.1.le)]
  · have : Λ * X.share 𝓢.w (fun z => τ.m (𝓢.plane z)) D ≤ 1 := le_trans (by gcongr; linarith [x.points_le 𝓢 τ.m 0 D (b lD)]) eΛ
    rw [x.toValid.lenShare_eq]; linarith [mul_le_mul_of_nonneg_left this x.unit_pos.le]
  · refine sub_le_iff_le_add.1 (𝓢.w.le_lenHull fun J l j => ?_)
    suffices X.len X.lat D ≤ X.len X.lat J + Λ * X.share 𝓢.w (fun z => τ.m (𝓢.plane z)) J + 1 by
      rw [x.toValid.lenShare_eq, x.len_eq, x.len_eq]; linarith [mul_le_mul_of_nonneg_left this x.unit_pos.le]
    have z : X.share 𝓢.w (fun z => τ.m (𝓢.plane z)) J = X.defect 𝓢 τ.m 0 J := by
      simp [Frame.defect, Space.share, 𝓢.g.lenShare_eq_zero (B := X.vanish fun _ => 0) fun _ => l.trans (le_vanish le_rfl)]
    rw [z]
    obtain s | s := le_total (X.defect 𝓢 τ.m 0 J) (64 * W ^ 3)⁻¹
    · have : X.len J D₁ ≤ 1 / 2 := (rate J l s).trans (by grw [hW, HW]; field_simp; norm_num)
      linarith [x.len_triangle X.lat J D₁ j (l.trans_within d₁.within), x.len_mono le_rfl j₁ d₁.within, mul_nonneg Λ0.le (x.defect_nonneg 𝓢 τ.m 0 J (b l))]
    · have : 128 * W ^ 5 * (64 * W ^ 3)⁻¹ = 2 * (W * W) := by field_simp; norm_num
      linarith [mul_le_mul big s (by positivity) Λ0.le, x.len_mono le_rfl (i₄.trans j₄) r.within, r.len, x.len_nonneg X.lat J,
        mul_le_mul abW HW (by positivity) (by positivity), mul_self_nonneg W]
  · linarith [bal (J ⊔ R) (sup_le l r.le) (r.within.trans_le le_sup_right), x.len_sup_add l r.le r.within, r.len, x.len_mono le_rfl i₄ (l.trans_within r.within),
      mul_le_mul_of_nonneg_left ((x.toValid.share_sup_le 𝓢.w (fun _ => H) J R (b (sup_le l r.le))).trans (add_le_add le_rfl ((x.points_le 𝓢 H H R (b r.le)).trans r.defect))) ab.le,
      mul_le_mul_of_nonneg_right (show τ.a * τ.b ≤ Λ by linarith [le_self_pow₀ W₁ (n := 5) (by simp)]) e0.le]

end Frames
end RankTwoForms.Heights.Complete
