import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Basic
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {I : Type} [Finite I] {T : Frame Ω G P} {E β : Profile G} {M N A C K Q X Z : Ω.Sub Unit} {f : Ω.Map Unit Unit} {δ η τ : ℝ}

namespace Filling

theorem acts_inf_le (e : S.IsCell E) (a : v.field A) (q : v.const Q) (X) : v.acts E (X ⊓ Q) (A ⊓ Q) ≤ v.acts E X A := by
  have b := v.const_le q
  linarith [v.acts_sup_add_inf e a b X Q, v.acts_const_left e b q, excess_self₃ Q, v.acts_nonneg E (X ⊔ Q) (A ⊔ Q)]

variable (v) in
def Detects (E : Profile G) (τ η : ℝ) (M C K : Ω.Sub Unit) : Prop := ∃ X Z, X ≤ K ∧ K ≤ Z ∧ Z ≤ M ∧ rk Z ≤ rk X + η ∧
  v.acts E X C ≤ 0 ∧ ∀ Y ≤ M, 2 * τ * exc Y Z ≤ v.acts E Y C

theorem Detects.dist_le (h : Detects v E τ η M C K) (e : S.IsCell E) (t : τ ∈ Set.Ioo 0 1) (m : v.const M) (n : v.const N) (c : v.field C)
    (a : v.field A) (g : v.const f.graph) (l : A ≤ N) (into : f.image M ≤ N) (d : dist C (M ⊓ f.preimage A) ≤ τ * η)
    (ker : rk (M ⊓ f.ker) ≤ η) (size : rk N ≤ rk M + η) : dist (f.image K) (v.shade E τ A) ≤ 13 * η := by
  obtain ⟨X, Z, lo, hi, top, gap, zero, dear⟩ := h
  have a' : v.field (f.preimage A) := Class.relPreimage _ (v.const_le g) a
  have h₁ : v.acts E (f.image X) A ≤ τ * η := by
    grw [← v.acts_preimage e a g, v.acts_le_add e a' c X X, zero, ← d, ← excess_le_dist₂, excess_self₃, zero_add, zero_add]
    exact excess_mono₃ le_rfl inf_le_right
  have h₂ := le_of_mul_le_mul_left ((v.mul_excess_shade_le₂ e a τ _).trans h₁) t.1
  have h₃ := v.shade_max e a τ (f.image X)
  have sub := v.shade_le_const e a n l t.2
  generalize v.shade E τ A = B at *
  have h₄ : 2 * τ * exc (M ⊓ f.preimage B) Z ≤ v.acts E B A + τ * η := by
    grw [dear _ inf_le_left, v.acts_le_add e c (v.field.inf (v.const_le m) a') _ (M ⊓ f.preimage B), excess_self₃, zero_add, excess_le_dist₂, dist_comm, d,
      inf_comm M, inf_comm M, acts_inf_le e a' m, v.acts_preimage e a g, v.acts_mono e a a (f.gc.l_u_le B) le_rfl]
  have h₅ : 2 * exc (M ⊓ f.preimage B) Z ≤ rk B - rk (f.image X) + 2 * η := le_of_mul_le_mul_left (by linarith) t.1
  have h₆ := f.rk_image_le (M ⊓ f.preimage B)
  rw [f.image_inf_preimage] at h₆
  linarith [dist_triangle_left (f.image K) B (f.image X), f.dist_image_le X K, dist_of_le lo, rk_mono hi, dist_eq_two_mul_excess (f.image X) B,
    rk_sup_add_inf (f.image M) B, rk_mono (sup_le into sub), f.rk_exact M, f.rk_exact X, rk_le_rk_add_excess (M ⊓ f.preimage B) Z,
    rk_mono (inf_le_inf_right f.ker (lo.trans (hi.trans top)))]

theorem thin_detects (m : T ∈ v.frames) (f : S.Fits T E) (z : E ≠ 0) (p : 0 < η) : ∀ᶠ β : Profile G in thin G, ∀ Q, v.const Q → On T.sitesᶜ Q →
    Detects v E (β.area / (2 * E.area)) (T.unit * η * rk Q) (T.space ⊓ Q) (T.K v.pt β ⊓ Q) (T.K v.pt E ⊓ Q) := by
  obtain ⟨δ, d, lo⟩ := E.exists_lower_area (half_pos p)
  obtain ⟨E', i', -, -, hi⟩ := E.exists_outside univ_mem (half_pos p)
  have i := E.inside_lower d
  have e := f.isCell z
  filter_upwards [S.thin_fits f.mem, i'.margin_left, tendsto_star_thin.eventually ((S.thin_fits f.mem).and i.margin_left)] with β b out ⟨b', inn⟩ Q q o
  have k := v.field_K m β
  refine ⟨T.K v.pt E' ⊓ Q, T.K v.pt (E.lower δ) ⊓ Q, inf_le_inf_right _ (T.K_anti _ i'.le), inf_le_inf_right _ (T.K_anti _ i.le),
    inf_le_inf_right _ (T.K_le ..), ?_, (acts_inf_le e k q _).trans (v.acts_K_eq_zero e m b out).le, fun Y y => ?_⟩
  · have r (ψ) : rk (T.K v.pt ψ ⊓ Q) = rk (T.K v.pt ψ) * rk Q := Indep.rk_inf (by have := T.on_K v.pt ψ; sites)
    rw [r, r, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (rk_nonneg _)
    nlinarith [T.exc_le v.pt (i.le.trans i'.le), rk_le_rk_add_excess (T.K v.pt (E.lower δ)) (T.K v.pt E'), T.unit_pos]
  · have h := v.le_acts_K (Y := Y) e m (f.lower δ) b b' inn (by simpa using y.trans inf_le_left)
    have := e.pos
    rw [pow_unit, pow_unit] at h
    grw [Jets.excess_inf_of_le₈ (y.trans inf_le_right), ← v.acts_mono e k (v.field.inf k (v.const_le q)) le_rfl inf_le_left]
    linear_combination (norm := (apply le_of_eq; field)) h / E.area

omit [IsRich Ω] in
theorem nearIso_of_map {k : SubField Ω} {X X' : I → Ω.Sub Unit} {Q' : Ω.Sub Unit} {R : Set Site} (r : k.Rich) (c : k M ∧ k N ∧ k Q ∧ k Q') (g : k f.graph)
    (m : On R M) (n : On R N) (q : On Rᶜ Q) (q' : On Rᶜ Q') (x : ∀ i, X i ≤ M ∧ On R (X i) ∧ old k (X i))
    (x' : ∀ i, X' i ≤ N ∧ On R (X' i) ∧ old k (X' i)) (z : M ⊓ Q ≠ ⊥) (z' : N ⊓ Q' ≠ ⊥) (p : 0 < δ)
    (size : |rk (M ⊓ Q) - rk (N ⊓ Q')| ≤ δ * rk (M ⊓ Q)) (top : dist (f.image (M ⊓ Q)) (N ⊓ Q') ≤ δ * rk (M ⊓ Q))
    (h : ∀ i, dist (f.image (X i ⊓ Q)) (X' i ⊓ Q') ≤ δ * rk (M ⊓ Q)) : NearIso k (100 * δ) M X N X' := by
  have all {M Q : Ω.Sub Unit} {X : I → Ω.Sub Unit} (c : k M) (m : On R M) (q : On Rᶜ Q) (x : ∀ i, X i ≤ M ∧ On R (X i) ∧ old k (X i)) :
      ∀ j, let Y := Option.elim' ⊥ (Option.elim' M X) j; Y ≤ M ∧ Indep Y Q ∧ old k Y
    | none => ⟨bot_le, show Indep ⊥ Q by sites, Class.bot _⟩
    | some none => ⟨le_rfl, show Indep M Q by sites, Nullstellensatz.Constants.le_baseConstantPart c⟩
    | some (some i) => let ⟨l, o, a⟩ := x i; ⟨l, show Indep (X i) Q by sites, a⟩
  refine (NearIso.of_sends (X := Option.elim' ⊥ (Option.elim' M X)) (X' := Option.elim' ⊥ (Option.elim' N X')) r none (some none) ⟨_, g, ?_⟩ c
    (all c.1 m q x) (all c.2.1 n q' x') ⟨rfl, rfl⟩ z z' p size).comp fun i => some (some i)
  rintro (_ | _ | i)
  · exact le_trans (show dist (f.image (⊥ ⊓ Q)) (⊥ ⊓ Q') ≤ _ by simp) top
  · exact top
  · exact h i

theorem price_eventually_area_div_mem_Ioo₂ (z : E ≠ 0) : ∀ᶠ β : Profile G in thin G, β.area / (2 * E.area) ∈ Set.Ioo 0 1 := by
  have p := mul_pos two_pos (Divisor.area_pos.2 z)
  filter_upwards [thin_ne_zero, tendsto_area_thin.eventually_lt_const p] with β n l
  exact ⟨div_pos (Divisor.area_pos.2 n) p, (div_lt_one p).2 l⟩

theorem thin_full (m : T ∈ v.frames) (p : 0 < δ) : ∀ᶠ β : Profile G in thin G,
    (1 - δ) * (T.width ^ 2 / β.area) ≤ (v.pad T β).hull v.const (T.width ^ 2 / β.area) := by
  have h := v.le_hull_pad (U := ⊥) (show S.nhd ∈ 𝓝ˢ {1} from nhdsSet_singleton (X := G) ▸ S.nhd_mem) m (mul_pos p (pow_pos T.width_pos 2))
  filter_upwards [Level.thin_bot (G := G) ▸ h, thin_ne_zero] with β h n
  rw [← mul_div_assoc, div_le_iff₀ (Divisor.area_pos.2 n)]; linarith

end Filling
open Filling

theorem thin_nearIso_shade {ψ : I → Profile G} (m : T ∈ v.frames) (fits : ∀ i, S.Fits T (ψ i)) (z : ∀ i, ψ i ≠ 0) (p : 0 < δ) :
    ∀ᶠ β : Profile G in thin G, ∀ N A, (sys N A).Over v.const v.field → A ≤ N → Into v.const δ (v.pad T β) (sys N A) →
      rk N ≤ (1 + δ) * (T.width ^ 2 / β.area) * exc N A →
        NearIso v.const (7800 * δ) T.space (fun i => T.K v.pt (ψ i)) N fun i => v.shade (ψ i) (β.area / (2 * (ψ i).area)) A := by
  have w := T.width_pos
  have u := T.unit_pos
  filter_upwards [S.thin_fits (v.subset m), thin_ne_zero, thin_full m p, eventually_all.2 fun i => price_eventually_area_div_mem_Ioo₂ (z i),
    eventually_all.2 fun i => thin_detects (η := 6 * δ * T.width ^ 2) m (fits i) (z i) (by positivity)] with β b b0 full price detects N A y l into size
  obtain ⟨n, a, pos⟩ := Sys.over_sys.1 y
  obtain ⟨R, c, oN, oA⟩ := Sys.exists_sites N A
  have oT := T.on_space
  have oK := T.on_K v.pt β
  obtain ⟨Q, Q', f, q, q', q0, q0', o, o', rank, g, -, into, -, -, d⟩ := into.exists_spectators (δ := 3 * δ) v.rich
    (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) (v.over_pad m b b0) y (by linarith) Set.countable_empty (T.countable.union c) (by simp)
    ⟨by sites, by sites, by sites, by sites⟩
  rw [Set.empty_union] at o o'
  have off : On T.sitesᶜ Q := by sites
  have const := v.const.inf (v.const_space m) q
  replace b0 := Divisor.area_pos.2 b0
  replace q0 : 0 < rk Q := (rk_nonneg Q).lt_of_ne' (by simpa)
  replace q0' : 0 < rk Q' := (rk_nonneg Q').lt_of_ne' (by simpa)
  have rM : rk (T.space ⊓ Q) = T.unit * T.width ^ 2 * rk Q := by rw [Indep.rk_inf (by sites), T.rk_space]
  have rN : rk (N ⊓ Q') = rk N * rk Q' := Indep.rk_inf (by sites)
  have pM : 0 < δ * rk (T.space ⊓ Q) := by rw [rM]; positivity
  rw [S.exc_K b] at rank d
  replace size : rk (N ⊓ Q') ≤ (1 + δ) * rk (T.space ⊓ Q) := by
    grw [rN, size, mul_assoc, ← rank, rM]; exact le_of_eq (by field)
  have ker : rk (T.space ⊓ Q ⊓ f.ker) ≤ 4 * δ * rk (T.space ⊓ Q) := by
    have h := rawHull_le (N := T.space ⊓ Q) (A := T.K v.pt β) (Λ := T.width ^ 2 / β.area) (K := T.space ⊓ Q ⊓ f.ker) (by positivity)
      (v.const.inf const (Class.relPreimage _ g (Class.bot _)))
    have e : exc (T.space ⊓ Q ⊓ f.ker) (T.K v.pt β) ≤ _ :=
      (excess_mono₃ (inf_le_inf_left _ (f.preimage_mono bot_le)) inf_le_right).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le d))
    rw [pad, Sys.hull_sys, S.exc_K b, le_div_iff₀ (by positivity)] at full
    grw [unnormalisedHull_inf_const v.rich (by positivity) (v.const_space m) q oT oK off, ← full, e, excess_of_ge₂ inf_le_left] at h
    rw [rM] at h ⊢
    linear_combination (norm := (apply le_of_eq; field)) h
  have exact := f.rk_exact (T.space ⊓ Q)
  have le := rk_mono into
  have e (i) := (fits i).isCell (z i)
  refine (nearIso_of_map (δ := 78 * δ) v.rich ⟨v.const_space m, n, q, q'⟩ g (On.inl oT) (On.inr oN) o o'
    (fun i => ⟨T.K_le .., On.inl (T.on_K ..), v.field_le_overfield_const (v.field_K m _)⟩)
    (fun i => ⟨v.shade_le_const (e i) a n l (price i).2, v.on_shade (e i) a (On.inr oA) _, v.field_le_overfield_const (v.field_shade (e i) a _)⟩)
    (fun h => by simp [h, rk_bot] at pM) (fun h => (mul_pos (pos.trans_le (excess_le_rk₂ ..)) q0').ne' (by rw [← rN, h, rk_bot])) (by positivity)
    (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith [dist_of_le into]) fun i => ?_).mono (by linarith)
  have h := detects i Q q off
  rw [show T.unit * (6 * δ * T.width ^ 2) * rk Q = 6 * δ * rk (T.space ⊓ Q) by rw [rM]; ring] at h
  have shade := v.shade_inf_pow (e i) a q' (by sites) (price i).2
  rw [pow_unit] at shade
  rw [← shade]
  refine (h.dist_le (e i) (price i) const (v.const.inf n q') (v.field.inf (v.field_K m β) (v.const_le q)) (v.field.inf a (v.const_le q')) g
    (inf_le_inf_right _ l) into ?_ (by linarith) (by linarith)).trans (by linarith)
  have area : (ψ i).area ≤ T.width ^ 2 := le_of_mul_le_mul_left (by rw [← S.exc_K (fits i) v.pt, ← T.rk_space]; exact excess_le_rk₂ ..) u
  have := (e i).pos
  rw [inf_right_comm, inf_of_le_right (T.K_le ..)] at d
  grw [inf_comm A, f.preimage_inf, ← inf_assoc, inf_of_le_left (Lin.Map.image_le_iff.1 (into.trans inf_le_right)), d, rM, ← area]
  exact le_of_eq (by field)

end SteinbergRankThree.Surface.Var
