import Gln.GaussianModel.MaassForms.Curve.Extension
import Gln.GaussianModel.MaassForms.Descent.TameElements.Oscillation

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Descent.Oscillation

variable {k Ω : Lin} [Tensor k] [Complete k] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P]
  [MulAction G P'] [Points G P'] {C : Curve k G P} {C' : Curve Ω G P'} {O : Set P} {A : P → k.Sub Unit} {r h : ℝ} {m : Modulus G} {x : P}

theorem neBot_farIn (o : MulAction.orbit G x ⊆ O) : (farIn G O).NeBot := frequently_mem_iff_neBot.1 ((Points.unbounded x).mono fun _ m => o m)

namespace HasSections
variable (s : HasSections C O A r h m) (e : C.Ext C') (v : C'.Var) (c : e.emb.range ≤ v.const) (f : ∀ T ∈ C.frames, e.frame T ∈ v.frames)
include s c f

theorem exists_off {R : Set Site} (n : R.Countable) (o : ∀ᶠ y in farIn G O, On R (A y)) :
    ∀ᶠ w : ℝ in atTop, ∀ η > 0, ∃ T ∈ v.frames, ∃ S, T.width = w ∧ Disjoint T.sites R ∧ v.const S ∧ S ≤ (T.K 0).pow Unit ∧
      w * r - h - η ≤ rk S / T.unit ∧
        ∀ ε > 0, ∀ α ∈ m.profiles ε, ∀ᶠ y in farIn G O, T.jets (α.about (e.pt y)) S (e.emb (A y)) ≤ (ε + η) * α.mass := by
  filter_upwards [s.sections] with w s η p
  obtain ⟨T, t, rfl, o', S, l, big, j⟩ := s η p
  obtain ⟨g, fix, d⟩ := exists_copy (n.mono (Set.sdiff_subset (t := T.sites))) T.countable n Set.disjoint_sdiff_left
  have t' := C.move_mem t g
  refine ⟨_, f _ t', e.emb (perm g S), e.width_eq t', e.sites_eq t' ▸ d.symm, c (e.emb.range_self _), ?_, ?_, fun ε q α a => ?_⟩
  · simpa [e.K_zero t'] using l
  · simpa [e.unit_eq t', le_div_iff₀' T.unit_pos] using big
  filter_upwards [j ε q α a, o, o'] with y j o o'
  have z : perm g (A y) = A y := by obtain ⟨U, l, -, u⟩ := On.inter o o'; exact u g fun s m => fix s (l m)
  have : (e.frame (T.move g)).mark (α.about (e.pt y)) (e.emb (A y)) = e.emb (perm g ((T.K (α.about y) ⊔ A y) ⊓ T.K 0)) := by
    rw [sup_inf_assoc_of_le _ (T.K_le _), Hom.map_sup, Hom.map_inf, z]; simp [Frame.mark, e.K_zero t', e.K_about t']
  rwa [Frame.jets, this, Emb.excess_hom_eq, Emb.excess_hom_eq, e.unit_eq t', Frame.move_unit, div_le_iff₀' T.unit_pos, excess_eq_rank_sub_rank_inf₂, inf_comm _ (T.K 0), ← inf_assoc,
    inf_eq_left.2 l, ← excess_eq_rank_sub_rank_inf₂]

variable (o : MulAction.orbit G x ⊆ O)
include o

theorem exists_bundle_tendsto : ∃ B, v.Subbundle₃ B ∧ v.ht B ≤ h ∧ Tendsto (fun y => dist (v.val (e.pt y) B) (e.emb (A y))) (farIn G O) (𝓝 0) := by
  have := neBot_farIn o
  obtain ⟨R, n, a⟩ := s.on
  obtain ⟨B, b, l, -, t⟩ := v.exists_of_family (l := (farIn G O).map e.pt) ((tendsto_far_of_injective _ e.injective).mono_left inf_le_left)
    (A := Function.extend e.pt (fun y => e.emb (A y)) ⊥) (r := r) (h := h) n (by simpa [e.injective.extend_apply] using a.and s.rk_eq) <|
    (s.exists_off e v c f n a).frequently.mono fun w s η p => by
      obtain ⟨T, t, S, a, b, c, d, l, j⟩ := s _ (half_pos p)
      exact ⟨T, t, S, a, b, c, d, by linarith, Eventually.frequently <| Eventually.mono (m.mem (half_pos p)) fun α a => by
        simpa [e.injective.extend_apply] using j _ (half_pos p) α a⟩
  exact ⟨B, b, l, by simpa [Function.comp_def, e.injective.extend_apply] using t⟩

theorem oscLe {B} (b : v.Subbundle₃ B) (t : Tendsto (fun y => dist (v.val (e.pt y) B) (e.emb (A y))) (farIn G O) (𝓝 0)) {ε : ℝ} (p : 0 < ε) {α}
    (a : α ∈ m.profiles ε) (q : 0 < α.mass) : HalfOscillationLe v B α (ε * α.mass) := by
  have := neBot_farIn o
  obtain ⟨R, n, oB, oA⟩ : ∃ R : Set Site, R.Countable ∧ On R B ∧ ∀ᶠ y in farIn G O, On R (A y) :=
    let ⟨_, n, a⟩ := s.on; let ⟨_, n', b⟩ := exists_sites B; ⟨_, n.union n', On.inr b, a.mono fun _ => On.inl⟩
  obtain rfl : rk B = r := eq_of_abs_sub_nonpos <| ge_of_tendsto t <| s.rk_eq.mono fun y z => by
    simpa [(v.val _).rk_eq b.1, z] using abs_rk_sub_le (v.val (e.pt y) B) (e.emb (A y))
  refine .of_sections b q (h + 3) (Eventually.frequently ?_)
  filter_upwards [s.exists_off e v c f n oA, eventually_gt_atTop 0] with w s z δ pδ
  obtain ⟨η, pη, l₁, l₂⟩ : ∃ η > 0, η * α.mass ≤ δ ∧ η * (3 * (w + 1)) ≤ 1 :=
    ⟨min (δ / α.mass) (1 / (3 * (w + 1))), by positivity, (le_div_iff₀ q).1 (min_le_left ..), (le_div_iff₀ (by positivity)).1 (min_le_right ..)⟩
  obtain ⟨T, mT, S, rfl, d, cS, l, big, j⟩ := s η pη
  have dom : v.dom T B := ⟨b.1, On.compl oB d⟩
  replace j (ε) (p : 0 < ε) (α) (a : α ∈ m.profiles ε) : T.jets (Divisor.about α v.pt) S B ≤ (ε + η) * α.mass := by
    refine le_of_tendsto_of_tendsto ((tendsto_jets mT dom cS α).comp ((tendsto_far_of_injective _ e.injective).mono_left inf_le_left))
      (by simpa using (t.const_mul α.mass).const_add ((ε + η) * α.mass)) ?_
    filter_upwards [j ε p α a, oA] with y j o
    refine (T.jets_triangle (e.emb.on (On.compl o d)) ((v.val _).on b.1 dom.2) ..).trans (add_le_add j ?_)
    rw [Divisor.mass_about, dist_comm]; exact mul_le_mul_of_nonneg_left (excess_le_dist₂ _ _) α.mass_nonneg
  refine ⟨T, mT, rfl, dom.2, S, cS, ?_, ?_⟩
  · obtain ⟨β, mβ, γ, pβ, lβ⟩ := (Eventually.and (m.mem pη) <| (v.jets_Γ_val b.1 pη).and <| thin_mass_pos.and <|
      tendsto_mass_thin.eventually_le_const one_pos).exists
    have γ := γ T mT dom.2 v.pt
    rw [v.val_pt b.1] at γ
    have n₁ := Nat.le_ceil (T.width / β.mass)
    have n₂ := Nat.ceil_lt_add_one (div_pos z pβ).le
    generalize ⌈T.width / β.mass⌉₊ = n at n₁ n₂
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ pβ] at n₂
    have h₁ := v.rk_le_jets mT (v.const.toClass.sup (v.const_Γ T B) cS) (sup_le (v.Γ_le T B) l) ((div_le_iff₀ pβ).1 n₁)
    have h₂ := T.jets_triangle dom.2 (Class.bot _) (β.about v.pt) (v.Γ T B ⊔ S)
    have h₃ : T.jets (β.about v.pt) (v.Γ T B ⊔ S) B ≤ T.jets (β.about v.pt) (v.Γ T B) B + T.jets (β.about v.pt) S B :=
      (div_le_div_of_nonneg_right (excess_sup_le₂ ..) T.unit_pos.le).trans_eq (add_div ..)
    have h₄ : T.jets (β.about v.pt) (v.Γ T B ⊔ S) ⊥ ≤ β.mass * (rk B + 3 * η) := by rw [excess_bot₂, Divisor.mass_about] at h₂; linarith [j η pη β mβ]
    have h₅ : n * β.mass * (rk B + 3 * η) ≤ (T.width + 1) * (rk B + 3 * η) := mul_le_mul_of_nonneg_right (by linarith) (by linarith [rk_nonneg B])
    rw [exc, sub_div]
    linarith [mul_le_mul_of_nonneg_left h₄ n.cast_nonneg, rk_le_one B, mul_pos pη z]
  · linarith [j ε p α a]

end HasSections

theorem HasSections.equicontinuous {A : ℕ → P → k.Sub Unit} {r h : ℕ → ℝ} {B : ℕ → Ω.Sub Unit} (s : ∀ n, HasSections C O (A n) (r n) (h n) m)
    (e : C.Ext C') (v : C'.Var) (c : e.emb.range ≤ v.const) (f : ∀ T ∈ C.frames, e.frame T ∈ v.frames) (o : MulAction.orbit G x ⊆ O)
    (b : ∀ n, v.Subbundle₃ (B n)) (t : ∀ n, Tendsto (fun y => dist (v.val (e.pt y) (B n)) (e.emb (A n y))) (farIn G O) (𝓝 0)) : Equicontinuous v B :=
  (equicontinuous_iff b).2 fun ε p => by
    filter_upwards [m.mem p, thin_mass_pos] with α a q n using (s n).oscLe e v c f o (b n) (t n) p a q

end Maass.Descent
