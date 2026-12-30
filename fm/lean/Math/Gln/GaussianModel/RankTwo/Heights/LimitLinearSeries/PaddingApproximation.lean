import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.SystemModule
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.ExactFrameLattices
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.CompleteSystemModule

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Limit FinModule
variable {K : Lin} [Tensor K] [ValuedField K] {P α : Type} {T : Set Site} {θ H Λ Λ' δ d x l : ℝ} {L D S J : K.Mod Unit} {C C' : K.Sub Unit}

namespace Limit

theorem lenLe_source (i : S ≤ L) (w : L ≲ S) (o : ValuedField.Lies Tᶜ L) (o' : ValuedField.Lies Tᶜ S) (c : On T C) (c' : On T C') :
    LenLe (exc C C' * len L S) (L ⊓ sub C) (L ⊓ sub C' ⊔ S) := by
  have := len_smul_target_right (S := Tᶜ) (A := ⊥) (A' := C') (Class.bot _) (by sites) (lat C) L S
  rw [lat_smul, lat_smul, span_lat] at this
  simp only [pow_unit, bot_sup_eq, Lax.map_bot, sup_bot_eq] at this
  refine (LenLe.mk (by within) this.le).inf_self.trans_le ?_
  rw [inf_sup_assoc_of_le _ i]; order

variable {X V : Space K P} (n : X.Valid) (dT : Disjoint T X.sites)
include n dT

theorem lenShare_kernel (γ : Weight P) {a a' : P → K.Sub Unit} (o : ∀ z, On T (a z)) (o' : ∀ z, On T (a' z)) (i : L ≤ X.lat) (i' : S ≤ X.lat) (k : twist θ L ≤ S) (p : 0 ≤ θ) :
    γ.lenShare (vanish X.lat (fun z => X.kernel z ⊔ a' z) fun _ => l) (L ⊔ S) ≤ γ.lenShare (vanish X.lat (fun z => X.kernel z ⊔ a z) fun _ => l) L +
      (γ.lenShare (X.vanish fun _ => l) S + θ * (γ fun z => dist (a z) (a' z)) * X.rank) := by
  have a₁ : γ.lenShare (vanish X.lat (fun z => X.kernel z ⊔ a' z) fun _ => l) S ≤ γ.lenShare (X.vanish fun _ => l) S :=
    γ.lenShare_mono (fun _ => vanish_mono le_rfl (by simp) (by simp)) le_rfl
  have a₂ (z) : len L (twist l X.lat ⊔ sub (X.kernel z ⊔ a' z) ⊔ S) ≤ len L (twist l X.lat ⊔ sub (X.kernel z ⊔ a z)) + θ * dist (a z) (a' z) * X.rank := by
    have e := (Nearly.nearly_zero_excess (X.source ⊓ a z) (X.kernel z ⊔ a' z)).sup (.of_le (sub.mono (inf_le_of_right_le (a := X.source) le_sup_left)))
    have h := inf_inf_sup (N' := ⊤) n.source_on (n.kernel_on z) (Class.top _) (On.compl (o z) dT.symm)
    rw [excess_inf_sup_of_on_compl₂ n.source_on (n.kernel_on z) (On.compl (o z) dT.symm) (On.compl (o' z) dT.symm), n.rank_eq] at e
    simp only [inf_top_eq, top_inf_eq] at h
    rw [← Hom.map_sup, sup_comm, ← h, Hom.map_inf, inf_comm] at e
    have := ((e.sup_left (twist l X.lat)).trans_le (le_sup_left (b := S))).len_le (le_sup_of_le_right k) le_rfl
    rw [← sup_inf_assoc_of_le _ (twist_le_sub.2 (lat_le_sub _)), len_inf_of_le (i.trans (lat_le_sub _))] at this
    linarith [mul_le_mul_of_nonneg_left (excess_le_dist₂ (a z) (a' z)) (mul_nonneg p n.rank_pos.le)]
  have := γ.mono a₂ (bdd_len ..) ((bdd_len ..).add (by fun_prop))
  rw [γ.map_add, γ.mul_const, γ.const_mul] at this
  rw [γ.lenShare_sup _ L S, add_left_comm]; exact add_le_add a₁ this

theorem inf_vanish_pad (v : V.Valid) (s : V.sites ⊆ T) (i : L ≤ sub (V.source ⊓ X.source)) (z) :
    L ⊓ (V * X).vanish (fun _ => l) z = L ⊓ vanish X.lat (fun z => X.kernel z ⊔ V.source ⊓ V.kernel z) (fun _ => l) z := by
  have d := dT.mono_left s
  have a := On.compl n.source_on d; have b := On.compl (n.kernel_on z) d
  have ap {Y : K.Mod Unit} (o : ValuedField.Lies V.sitesᶜ Y) : Apart Y (sub V.source) := .symm ⟨_, lies_sub.2 v.source_on, o⟩
  apply le_antisymm
  · rw [Space.vanish, ← inf_vanish (M := (V * X).lat) i (lat_le_sub _), vanish, Space.mul_kernel, inf_inf_sup v.source_on (v.kernel_on z) a b]
    exact inf_le_inf_left _ (sup_le_sup ((twist l).mono (lat_mono inf_le_right)) (sub.mono (by order)))
  · have : (twist l X.lat ⊔ sub (X.kernel z) ⊔ sub (V.source ⊓ V.kernel z)) ⊓ sub V.source ≤ (V * X).vanish (fun _ => l) z := by
      rw [sup_comm, sup_inf_assoc_of_le _ (sub.mono inf_le_left), sup_inf_pad (ap (by simpa)) (ap (by simpa))]
      simp only [Space.vanish, vanish, twist_lat, Space.mul_source, Space.mul_kernel, Hom.map_inf, Hom.map_sup]; order
    rw [Hom.map_inf] at i
    rw [vanish, Hom.map_sup, ← sup_assoc]; order

omit n dT in
theorem _root_.RankTwoForms.Heights.Tight.perturb {γ : Weight P} {B B' : P → K.Mod Unit} {c σ y} (h : Tight γ Λ c x (L ⊓ sub C) B J) (i : S ≤ L) (w : L ≲ S) (u : L ≲ᵤ B) (u' : L ≲ᵤ B')
    (a : LenLe y (L ⊓ sub C) (L ⊓ sub C' ⊔ S)) (a' : LenLe y (L ⊓ sub C') (L ⊓ sub C ⊔ S)) (s : ∀ Y ≤ L, γ.lenShare B' (Y ⊔ S) ≤ γ.lenShare B Y + σ)
    (s' : ∀ Y ≤ L, γ.lenShare B (Y ⊔ S) ≤ γ.lenShare B' Y + σ) (Λ0 : 0 ≤ Λ) (c0 : 0 < c) (c1 : c ≤ 1) (small : Λ * σ ≤ 2 * y) :
    Tight γ Λ c (x + 10 * y / c) (L ⊓ sub C') B' ((J ⊔ S) ⊓ sub C') := by
  have l := h.le.trans inf_le_left
  have k := (a'.trans ((LenLe.mk h.within le_rfl).sup_right S)).inf_right (sub C')
  rw [inf_right_idem] at k
  refine ⟨inf_le_inf_right _ (sup_le l i), k.within, fun t e => ?_⟩
  have ⟨t₁, t₂⟩ := abs_le.1 e.le
  have t0 : 0 ≤ 1 + t := by linarith
  have q := mul_nonneg t0 Λ0
  have := lenHull_carry (M' := L) u (fun Y' l Y k => (γ.lenShare_le_lenShare B (k.trans inf_le_right) (u.of_within (sup_le l i).within)).trans (s' Y' l)) q inf_le_left inf_le_left a
  linarith [h.cost e, k.le, mul_le_mul_of_nonneg_left ((γ.lenShare_le_lenShare B' (inf_le_left (b := sub C')) (u'.of_within (sup_le l i).within)).trans (s J l)) q,
    mul_le_mul_of_nonneg_left small t0, mul_le_of_le_one_left a.nonneg (t₂.trans c1), mul_div_cancel₀ (10 * y) c0.ne']

omit dT in
theorem Sharp.price {γ : Weight P} [γ.IsMean] {V : α → Space K P} {C J Λ' c ε v t η} (h : Sharp γ (kernels X V l) C Λ Λ' θ c ε x v X.lat D S J) (p : 0 ≤ θ) (t0 : 0 ≤ t)
    (hc : c ∈ Set.Ioc 0 1) (Λ0 : 0 < Λ) (small : v * ε + Λ * (θ * X.rank) ≤ Λ * X.rank) (a : |t - 1| * (Λ * X.rank) ≤ v * η)
    (b : ∀ i, 0 ≤ Λ' i ∧ |t - 1| * (Λ' i * X.rank) ≤ v * η) : Sharp γ (kernels X V l) C (t * Λ) (t * Λ' ·) θ c (ε + η) (x + 4 * η / c) v X.lat D S J := by
  have ⟨lS, lD, wS, wB, short, big, flat, tight⟩ := h
  have r0 := n.rank_pos
  have η0 : 0 ≤ v * η := a.trans' (by positivity)
  have w (b) {Y} (i : Y ≤ D ⊓ twist (-θ) S) := (wB b).of_within (i.trans (inf_le_of_left_le lD)).within
  have sh (b) {Y Λ} (i : Y ≤ D ⊓ twist (-θ) S) (q : 0 ≤ Λ) : |(t - 1) * (Λ * γ.lenShare (kernels X V l b) Y)| ≤ |t - 1| * (Λ * X.rank) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg q (γ.lenShare_nonneg _ _ (w b i)))]; gcongr
    have k : γ.lenShare (fun z => kernels X V l none z ⊔ S) (D ⊓ twist (-θ) S) ≤ γ fun _ => θ * X.rank := γ.mono (fun z =>
      (len_le_of_sub_le (C := X.kernel z) p (le_sup_of_le_right (twist_le_iff.2 inf_le_right)) (le_sup_of_le_left (by simp [kernels]))).trans <| by
        rw [← n.rank_eq z]; exact mul_le_mul_of_nonneg_left (excess_mono₃ (le_lat_iff.1 (inf_le_of_left_le lD)).1 le_rfl) p) (bdd_len _ _ (w _ le_rfl).sup_left)
    rw [γ.lenShare_quot (le_inf lS (le_twist S (neg_nonpos.2 p))) _ (w _ le_rfl), γ.const, Weight.IsMean.mass_eq] at k
    exact (γ.lenShare_mono (C := kernels X V l none) (fun _ => vanish_mono le_rfl (by simp) (by simp)) i (w none le_rfl)).trans
      (le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left k Λ0.le, flat.share]) Λ0)
  have hull (b) {Y Λ} (i : Y ≤ D ⊓ twist (-θ) S) (q : 0 ≤ Λ) : γ.lenHull Λ Y (kernels X V l b) ≤ γ.lenHull (t * Λ) Y (kernels X V l b) + |t - 1| * (Λ * X.rank) :=
    γ.lenHull_le_lenHull_add (fun I k _ => by linarith [(abs_le.1 (sh b (k.trans i) q)).1]) (w b i) q
  refine ⟨lS, lD, wS, wB, by linarith, by linarith, ⟨?_, by linarith [flat.len, hull none le_rfl Λ0.le]⟩, fun i => ⟨(tight i).1, (tight i).2, fun s e => ?_⟩⟩
  · linarith [flat.share, (abs_le.1 (sh none (le_inf lS (le_twist S (neg_nonpos.2 p))) Λ0.le)).2]
  have ⟨s₁, s₂⟩ := abs_le.1 (e.trans_le hc.2)
  have s0 : 0 ≤ 1 + s := by linarith
  have q := mul_nonneg s0 (b i).1
  have : c * (v * (x + 4 * η / c)) = c * (v * x) + 4 * (v * η) := by have := hc.1; field_simp
  rw [mul_left_comm _ t]
  linarith [(tight i).cost e, hull (some i) (inf_le_left (b := sub (C i))) q, (abs_le.1 (sh (some i) ((tight i).1.trans inf_le_left) q)).2,
    mul_le_mul_of_nonneg_left (b i).2 s0, mul_le_of_le_one_left η0 s₂]

end Limit

namespace Complete.Frames.Lattices
variable {𝓢 : Surface K P} {𝓕 : Frames 𝓢} {τ : Kind} {X : Frame K P} {c g : ℝ} (h : 𝓕.Lattices τ θ H Λ' X D S) (dT : Disjoint T X.sites) (hi : θ * 𝓕.dim τ θ ≤ θ * d + x)
  (p : 0 < θ) (x₁ : 1 ≤ x) (hc : c ∈ Set.Ioc 0 (1 / 2)) (δ₁ : δ * (θ * d + 2 * x) ≤ x)

variable (𝓢 T δ) in
structure IsNear (V : Space K P) (C : K.Sub Unit) (a : P → K.Sub Unit) : Prop where
  valid : V.Valid
  sites : V.sites ⊆ T
  source_on : On T C
  kernel_on (z) : On T (a z)
  source : dist V.source C ≤ δ
  kernel : (𝓢.g fun z => dist (V.source ⊓ V.kernel z) (a z)) ≤ δ

include h dT hi p x₁

theorem rel_near {Λ₀} (flat : θ * d - x ≤ X.hull 𝓢 (τ.k + θ) (3 * Λ₀) (D ⊓ twist (-θ) S)) (Λ0 : 0 < Λ₀) (lΛ : 4 * Λ₀ ≤ Λ') :
    LenLe (X.κ * X.rank * x) S (X.rel 𝓢 (τ.k + θ) (4 * Λ₀) (D ⊓ twist (-θ) S)) ∧ LenLe (16 * (X.κ * X.rank * x)) (X.rel 𝓢 (τ.k + θ) (4 * Λ₀) (D ⊓ twist (-θ) S)) S ∧
      Deep 𝓢.g (X.vanish fun _ => τ.k + θ) (4 * Λ₀ * X.κ) (3 * (X.κ * X.rank * x)) (D ⊓ twist (-θ) S) S := by
  obtain ⟨n, -, -, lS, lD, wS, share, short, -, -, -⟩ := h
  have u0 := n.unit_pos; have κ0 := n.κ_pos
  have SL := le_inf lS (le_twist S (neg_nonpos.2 p.le))
  have lL : D ⊓ twist (-θ) S ≤ X.lat := inf_le_of_left_le lD
  generalize D ⊓ twist (-θ) S = L at *
  have wL := lL.trans_within wS
  have m := n.isLenMinimiser 𝓢 (τ.k + θ) (4 * Λ₀) L
  have m₁ := m.tangent (3 * Λ₀ * X.κ); have m₂ := m.cost_minimiser_length_le SL wL
  have m₃ := flat.trans (n.hull_le_of_le 𝓢 _ (show 3 * Λ₀ ≤ 4 * Λ₀ by linarith) le_rfl)
  replace share := ((mul_le_mul_of_nonneg_right lΛ (n.toValid.share_nonneg 𝓢.g _ S)).trans share).trans x₁
  have m₄ := (n.len_rel_le 𝓢 _ (4 * Λ₀) SL).trans share
  have u {a b} (h : a ≤ b) : X.κ * X.rank * a ≤ X.κ * X.rank * b := mul_le_mul_of_nonneg_left h u0.le
  have a := (n.len_eq ..).trans_le (u m₄)
  replace flat := u flat; replace m₃ := u m₃
  rw [Frame.hull, mul_div_cancel₀ _ u0.ne'] at flat m₃
  have e := congr(Λ₀ * X.κ * $(n.toValid.lenShare_eq 𝓢.g (fun _ => τ.k + θ) S))
  have := n.len_eq L S; have := u short; have := u hi; have := u x₁; have := u share
  exact ⟨⟨SL.trans_within m.within, a⟩, ⟨m.le.trans_within wL, by linarith [len_sub_len_of_ge SL m.le (wL.inf m.within), m.eq]⟩, by linarith, by linarith⟩

include hc δ₁

set_option maxHeartbeats 500000 in
theorem tight {V : Space K P} {a} (v : IsNear T δ 𝓢 V C a) (Λ0 : 0 < Λ) (lΛ : Λ ≤ Λ') (δ₂ : Λ * θ * δ ≤ x) :
    letI J (Λ) := (V • X).rel 𝓢 (τ.k + θ) Λ (V.lat * (D ⊓ twist (-θ) S))
    (V • X).len (J ((1 - c) * Λ)) (J ((1 + c) * Λ)) ≤ g → ValuedField.Lies (T ∪ X.sites) (J Λ) ∧ LenLe (X.κ * X.rank * x) (J Λ ⊔ S) ((J Λ ⊔ S) ⊓ sub C ⊔ S) ∧
      Tight 𝓢.g (Λ * X.κ) c (X.κ * X.rank * (2 * g + 10 * x / c)) (D ⊓ twist (-θ) S ⊓ sub C) (vanish X.lat (fun z => X.kernel z ⊔ a z) fun _ => τ.k + θ) ((J Λ ⊔ S) ⊓ sub C) := by
  intro gap
  beta_reduce at gap ⊢
  obtain ⟨⟨n, oD, oS, lS, lD, wS, share, short, -, -, -⟩, v, s, oC, oa, n₁, n₂⟩ := And.intro h v
  have u0 := n.unit_pos; have κ0 := n.κ_pos
  have oL : ValuedField.Lies X.sites (D ⊓ twist (-θ) S) := Class.inf _ oD (lies_twist.2 oS)
  have kills : twist θ (D ⊓ twist (-θ) S) ≤ S := twist_le_iff.2 inf_le_right
  have SL := le_inf lS (le_twist S (neg_nonpos.2 p.le))
  have lL : D ⊓ twist (-θ) S ≤ X.lat := inf_le_of_left_le lD
  replace share := ((mul_le_mul_of_nonneg_right lΛ (n.toValid.share_nonneg 𝓢.g _ S)).trans share).trans x₁
  generalize D ⊓ twist (-θ) S = L at *
  have wL := lL.trans_within wS
  have y := n.smul v (dT.mono_left s)
  have eL : V.lat * L = L ⊓ sub V.source := by rw [lat_mul (ValuedField.Lies.apart (lies_sub.2 v.source_on) oL (dT.mono_left s)), inf_comm]
  have lV : L ⊓ sub V.source ≤ (V • X).lat := fun _ m => ⟨(sub.map_inf ..).ge ⟨m.2, (lL m.1).1⟩, (lL m.1).2⟩
  rw [eL] at gap ⊢
  have o := y.lies_rel 𝓢 (τ.k + θ) Λ (Y := L ⊓ sub V.source) (Class.inf _ (ValuedField.Lies.inr oL) (lies_sub.2 (On.inl v.source_on)))
  have u {a b} (h : a ≤ b) : X.κ * X.rank * a ≤ X.κ * X.rank * b := mul_le_mul_of_nonneg_left h u0.le
  have src {C C'} (c : On T C) (c' : On T C') (h : dist C C' ≤ δ) : LenLe (X.κ * X.rank * x) (L ⊓ sub C) (L ⊓ sub C' ⊔ S) :=
    (lenLe_source SL wL (ValuedField.Lies.compl oL dT) (ValuedField.Lies.compl oS dT) c c').mono <| by
      rw [n.len_eq, mul_left_comm]; exact u ((mul_le_mul ((excess_le_dist₂ ..).trans h) (by linarith) (n.len_nonneg ..) (dist_nonneg.trans h)).trans δ₁)
  have := 𝓢.g.nonempty
  have r₁ : V.rank ≤ 1 := (rank_le_source v).trans (by simpa using rk_le_card V.source)
  have t : Tight 𝓢.g (Λ * X.κ) c (2 * (X.κ * X.rank * g)) (L ⊓ sub V.source) ((V • X).vanish fun _ => τ.k + θ) ((V • X).rel 𝓢 (τ.k + θ) Λ (L ⊓ sub V.source)) := by
    have k {Y Z} (h : (V • X).len Y Z ≤ g) : len Y Z ≤ X.κ * X.rank * g := by
      rw [y.len_eq]; change X.κ * (V.rank * X.rank) * _ ≤ _; linarith [u ((mul_le_of_le_one_left (y.len_nonneg Y Z) r₁).trans h)]
    replace gap := k gap
    simp only [Frame.rel, mul_assoc _ Λ, show (V • X).κ = X.κ from rfl] at gap ⊢
    exact tight_of_gap (.vanish (by fun_prop) lV.within) (mul_pos Λ0 κ0) hc.1 hc.2 gap
  clear gap
  generalize (V • X).rel 𝓢 (τ.k + θ) Λ (L ⊓ sub V.source) = J at t o ⊢
  replace t := t.congr (inf_vanish_pad (l := τ.k + θ) (V := V) n.toValid dT v s (lV.trans (lat_le_sub _)))
  have oV (z) : On T (V.source ⊓ V.kernel z) := On.mono (Class.inf _ v.source_on (v.kernel_on z)) s
  have s₁ := src (On.mono v.source_on s) oC n₁
  have ker {a a'} (o o') (Y) (l : Y ≤ L) := lenShare_kernel (a := a) (a' := a') (l := τ.k + θ) n.toValid dT 𝓢.g o o' (l.trans lL) (SL.trans lL) (((twist θ).mono l).trans kills) p.le
  have k₂ := ker oa oV
  rw [show (fun z => dist (a z) (V.source ⊓ V.kernel z)) = fun z => dist (V.source ⊓ V.kernel z) (a z) from funext fun _ => dist_comm ..] at k₂
  have w (A : P → K.Sub Unit) : L ≲ᵤ vanish X.lat A fun _ => τ.k + θ := .vanish (by fun_prop) lL.within
  have t' := t.perturb SL wL (w _) (w fun z => X.kernel z ⊔ a z) s₁ (src oC (On.mono v.source_on s) ((dist_comm ..).trans_le n₁)) (ker oV oa) k₂ (mul_pos Λ0 κ0).le hc.1
    (hc.2.trans (by norm_num)) (by rw [n.toValid.lenShare_eq]; linarith only [u share, u ((mul_le_mul_of_nonneg_left n₂ (mul_pos Λ0 p).le).trans δ₂)])
  refine ⟨ValuedField.Lies.mono o (Set.union_subset_union_left _ s), ((s₁.of_le_left t.le).sup_right S).inf_self.trans_le ?_, t'.mono (le_of_eq (by ring))⟩
  rw [inf_sup_assoc_of_le (sub C) (le_sup_right (b := S)), sup_right_idem]; exact inf_le_inf_left _ (sup_le_sup_right inf_le_right _)

theorem sharp {V V' : α → Space K P} {C : α → K.Sub Unit} {Λ : Option α → ℝ} {Λ₀} (v : ∀ i, IsNear T δ 𝓢 (V i) (C i) (V' i).kernel) (d0 : 0 < d)
    (hΛ : ∀ b, 0 < Λ b ∧ Λ b ≤ Λ' ∧ Λ b * θ * δ ≤ x) (e : Λ none = 4 * Λ₀) (lo : θ * d - x ≤ θ * 𝓕.dim (τ.raise (-(2 * θ))) θ)
    (flat : θ * d - x ≤ X.hull 𝓢 (τ.k + θ) (3 * Λ₀) (D ⊓ twist (-θ) S))
    (gap : ∀ i, letI J (t) := (V i • X).rel 𝓢 (τ.k + θ) (t * Λ (some i)) ((V i).lat * (D ⊓ twist (-θ) S)); (V i • X).len (J (1 - c)) (J (1 + c)) ≤ g) :
    ∃ J : α → K.Mod Unit, (∀ i, ValuedField.Lies (T ∪ X.sites) (J i)) ∧
      Sharp 𝓢.g (kernels X.toSpace V' (τ.k + θ)) C (Λ none * X.κ) (fun i => Λ (some i) * X.κ) θ c (3 * x / d) ((2 * g + 10 * x / c) / d) (d * (X.κ * X.rank)) X.lat D S J ∧
      Alike T (17 * x) (moduleOf θ D S J (X.κ * X.rank)) (X.module 𝓢 V (τ.k + θ) Λ (D ⊓ twist (-θ) S)) := by
  have n := h.valid
  have u0 := n.unit_pos
  have u {a b} (h : a ≤ b) : X.κ * X.rank * a ≤ X.κ * X.rank * b := mul_le_mul_of_nonneg_left h u0.le
  have q (x) : d * (X.κ * X.rank) * (x / d) = X.κ * X.rank * x := by field_simp
  have x0 : 0 ≤ X.κ * X.rank * x := by positivity
  have pad (i) := h.tight dT hi p x₁ hc δ₁ (v i) (hΛ _).1 (hΛ _).2.1 (hΛ _).2.2 (gap i)
  obtain ⟨a, b, deep⟩ := e ▸ h.rel_near dT hi p x₁ flat (by linarith [(hΛ none).1]) (e ▸ (hΛ none).2.1)
  refine ⟨_, fun i => Class.inf _ (Class.sup _ (pad i).1 (ValuedField.Lies.inr h.lies')) (lies_sub.2 (On.inl (v i).source_on)),
    ⟨h.le, h.le_lat, h.within, fun _ => .vanish (by fun_prop) .rfl, ?_, ?_, ?_, fun i => (pad i).2.2.mono (q _).ge⟩, ?_⟩
  · rw [n.len_eq]; linarith [u h.short, u hi, u x₁, q (3 * x)]
  · rw [n.len_eq]; linarith [u h.big, u lo, u x₁, q (3 * x)]
  · rw [q, mul_left_comm]; simpa [kernels] using deep
  have z : LenLe (17 * (X.κ * X.rank * x)) _ _ := (LenLe.of_le (le_refl (D ⊓ twist (-θ) S))).mono
  have oL : ValuedField.Lies X.sites (D ⊓ twist (-θ) S) := Class.inf _ h.lies (lies_twist.2 h.lies')
  refine (matches_of_near (by exact z) (by exact z) (fun i => .of_le_left ?_ inf_le_right) fun i => .of_le_left ?_ inf_le_right).alike
    (ValuedField.Lies.compl (Class.inf _ (Class.relOfMat _) (Class.prod _ oL oL)) dT) u0 rfl (le_of_eq (by simp only [moduleOf_unit]; ring)) <;> obtain _ | i := i
  exacts [a.mono, ((LenLe.of_le inf_le_left).sup (.of_le le_sup_right) |>.trans (a.sup_left _)).mono, b.mono, ((b.sup_left _).trans (pad i).2.1).mono]

end Complete.Frames.Lattices
end RankTwoForms.Heights
