import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Actions

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Profile G} {A B X Y Z : Ω.Sub ι} {N C Q : Ω.Sub Unit} {R : Set Site} {ε σ τ : ℝ}

open Nullstellensatz in
def shadowFlag₂ (E : Profile G) (A : Ω.Sub ι) : GaussianFoundations.Flag (Ω.Sub ι) := shadowOf (fun _ => True) fun Y => rk Y - v.acts E Y A

variable (e : S.IsCell E) (a : v.field A)
include e a

section
open Nullstellensatz GaussianFoundations.Flag
variable {v} {U : Set Site} (D : v.JetEmb E U) (r : R.Countable) (o : On R A) (d : Disjoint U R)
include r o d

theorem JetEmb.isShadow : IsShadow (fun _ => True) (fun Y => rk Y - v.acts E Y A) (shadow R (ind (D.emb A))) := by
  have u := On.compl o d
  have ⟨h, _⟩ := shadow_spec (Shadow.lawSupportedIn_ind (D.emb A)) (U := U ∪ R) (fun t => by have := D.on a u o; rw [ind_apply]; split_ifs <;> in_class) R
  have s := shadow_on (Shadow.lawSupportedIn_ind (D.emb A)) R
  have k {Y} (y : On Uᶜ Y) : rk Y - v.acts E Y A = (ind (D.emb A)).meanOn Y := by simp [D.acts_eq a u y, excess_eq_rank_sub_rank_inf₂, inf_comm]
  refine ⟨fun _ => trivial, fun {Z} _ => ?_, fun t => (k (On.compl (s t) d)).trans (h.eq t), h.mean.trans (k (Class.top _)).symm⟩
  obtain ⟨g, V, f, -, -, n, z⟩ := exists_perm_fresh r D.countable Z
  rw [← Shadow.meanOn_perm s f, ← v.acts_perm e a g, On.fixed o f, ← (perm g).rk_eq Z]
  exact (k (On.compl z (Set.disjoint_union_right.2 ⟨d, n⟩))).trans_le (h.le (On.mono z (by grind)))

theorem JetEmb.shadeFlag_eq : v.shadowFlag₂ E A = shadow R (ind (D.emb A)) := (D.isShadow e a r o d).shadowOf_eq

omit r o d
variable (v)

theorem shadeFlag_spec (o : On R A) : IsShadow (fun _ => True) (fun Y => rk Y - v.acts E Y A) (v.shadowFlag₂ E A) ∧
    (v.shadowFlag₂ E A).LawSupportedIn (.Icc 0 1) ∧ ∀ t, v.field (v.shadowFlag₂ E A t) ∧ On R (v.shadowFlag₂ E A t) := by
  obtain ⟨R, s, r, o⟩ := On.exists_countable o
  obtain ⟨U, D, d⟩ := v.exists_jetEmb e r
  rw [D.shadeFlag_eq e a r o d]
  refine ⟨D.isShadow e a r o d, lawSupportedIn_shadow (Shadow.lawSupportedIn_ind _) R, fun t => ⟨?_, On.mono (shadow_on (Shadow.lawSupportedIn_ind _) R t) s⟩⟩
  obtain ⟨I, i⟩ := v.field.exists_incl (D.field a (On.compl o d))
  have h := shadow_img (Shadow.lawSupportedIn_ind I) v.field.incl R
  rw [img, map_ind] at h
  exact i ▸ (congr($h t)).symm ▸ v.field.incl_mem _

theorem isShadow_shadeFlag : IsShadow (fun _ => True) (fun Y => rk Y - v.acts E Y A) (v.shadowFlag₂ E A) := (v.shadeFlag_spec e a (on_univ _)).1

theorem le_shadeFlag (h : τ * rk (v.shadowFlag₂ E A (1 - τ)) - v.acts E (v.shadowFlag₂ E A (1 - τ)) A ≤ τ * rk Y - v.acts E Y A) :
    Y ≤ v.shadowFlag₂ E A (1 - τ) := by
  have s := v.isShadow_shadeFlag e a
  generalize v.shadowFlag₂ E A = F at *
  refine ge_of_tendsto (F.tendsto_lt _) (eventually_nhdsWithin_of_forall fun t (l : t < _) => excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..)))
  have k := v.acts_sup_add_inf e a a Y (F t)
  have i := s.max (Z := Y ⊓ F t) (1 - τ) trivial
  rw [sup_idem, inf_idem] at k
  rw [eq_sub_of_add_eq' (rk_sup_add_inf Y (F t))] at i
  exact le_of_mul_le_mul_left (by rw [exc]; linarith [s.max (Z := Y ⊔ F t) t trivial]) (sub_pos.2 l)

end

theorem shade_eq (τ) : v.shade E τ A = v.shadowFlag₂ E A (1 - τ) := by
  have ⟨s, _, f⟩ := v.shadeFlag_spec e a (on_univ _)
  unfold shade
  exact le_antisymm (iSup_le fun Y => v.le_shadeFlag e a (Y.2.le (f _).1))
    (IsMaximiser.le_greatestMax ⟨(f _).1, fun Y _ => by linarith [s.max (Z := Y) (1 - τ) trivial]⟩)

theorem field_shade (τ) : v.field (v.shade E τ A) := v.shade_eq e a τ ▸ ((v.shadeFlag_spec e a (on_univ _)).2.2 _).1

theorem on_shade (o : On R A) (τ) : On R (v.shade E τ A) := v.shade_eq e a τ ▸ ((v.shadeFlag_spec e a o).2.2 _).2

theorem shade_max (τ Y) : τ * rk Y - v.acts E Y A ≤ τ * rk (v.shade E τ A) - v.acts E (v.shade E τ A) A := by
  rw [v.shade_eq e a]; linarith [(v.isShadow_shadeFlag e a).max (Z := Y) (1 - τ) trivial]

theorem le_shade (h : τ * rk (v.shade E τ A) - v.acts E (v.shade E τ A) A ≤ τ * rk Y - v.acts E Y A) : Y ≤ v.shade E τ A := by
  rw [v.shade_eq e a] at *; exact v.le_shadeFlag e a h

theorem shade_mono (b : v.field B) (l : A ≤ B) (t : σ ≤ τ) : v.shade E σ A ≤ v.shade E τ B := by
  refine (le_sup_left (b := v.shade E τ B)).trans (v.le_shade e b ?_)
  have k := v.acts_sup_add_inf e a b (v.shade E σ A) (v.shade E τ B)
  have i := v.shade_max e a σ (v.shade E σ A ⊓ v.shade E τ B)
  rw [sup_eq_right.2 l, inf_eq_left.2 l] at k
  rw [eq_sub_of_add_eq' (rk_sup_add_inf ..)] at i
  nlinarith [rk_mono (le_sup_right (a := v.shade E σ A) (b := v.shade E τ B))]

theorem monotone_shade : Monotone (v.shade E · A) := fun _ _ => v.shade_mono e a a le_rfl

theorem tendsto_shade (τ) : Tendsto (v.shade E · A) (𝓝[≥] τ) (𝓝 (v.shade E τ A)) := by
  simp only [v.shade_eq e a]
  exact ((v.shadowFlag₂ E A).tendsto_left _).comp ((continuous_sub_left 1).continuousWithinAt.tendsto_nhdsWithin fun _ h => sub_le_sub_left h (1 : ℝ))

theorem shade_of_neg (t : τ < 0) : v.shade E τ A = ⊥ :=
  (v.shade_eq e a τ).trans ((Flag.lawSupportedIn_Icc_iff.1 (v.shadeFlag_spec e a (on_univ _)).2.1).2 _ (by linarith))

theorem shade_of_one_le (t : 1 ≤ τ) : v.shade E τ A = ⊤ := top_unique <|
  (Flag.lawSupportedIn_Icc_iff.1 (v.shadeFlag_spec e a (on_univ _)).2.1).1.ge.trans (v.shade_eq e a τ ▸ Flag.antitone _ (by linarith))

theorem le_shade_of_acts (h : v.acts E Y A = 0) (t : 0 ≤ τ) : Y ≤ v.shade E τ A :=
  (le_sup_left (b := v.shade E τ A)).trans <| v.le_shade e a <| by
    nlinarith [v.acts_sup_le e a Y (v.shade E τ A), rk_mono (le_sup_right (a := Y) (b := v.shade E τ A))]

theorem const_le_shade (c : v.const X) (l : X ≤ A) (t : 0 ≤ τ) : X ≤ v.shade E τ A :=
  v.le_shade_of_acts e a ((v.acts_const_left e a c).trans (excess_eq_zero₂.2 l)) t

theorem shade_le_const (c : v.const X) (l : A ≤ X) (t : τ < 1) : v.shade E τ A ≤ X := by
  have k := v.acts_sup_add_inf e a (v.const_le c) (v.shade E τ A) X
  simp only [sup_eq_right.2 l, inf_eq_left.2 l, v.acts_const_right e c, excess_sup_self₁₀, excess_self₃] at k
  refine excess_eq_zero₂.1 (le_antisymm (le_of_mul_le_mul_left ?_ (sub_pos.2 t)) (exc_nonneg ..))
  rw [excess_eq_rank_sub_rank_inf₂] at k ⊢; linarith [v.shade_max e a τ (v.shade E τ A ⊓ X)]

omit a in
theorem shade_const (c : v.const X) (t : τ ∈ Set.Ico 0 1) : v.shade E τ X = X :=
  (v.shade_le_const e (v.const_le c) c le_rfl t.2).antisymm (v.const_le_shade e (v.const_le c) c le_rfl t.1)

theorem mul_excess_shade_le₂ (τ Y) : τ * exc Y (v.shade E τ A) ≤ v.acts E Y A := by
  rw [exc]; linarith [v.shade_max e a τ (Y ⊔ v.shade E τ A), v.acts_sup_le e a Y (v.shade E τ A)]

theorem integrable_rk_shade (Y s t) : IntervalIntegrable (fun τ => rk (Y ⊓ v.shade E τ A)) volume s t :=
  Monotone.intervalIntegrable fun _ _ l => rk_mono (inf_le_inf_left _ (v.monotone_shade e a l))

theorem integrable_excess_shade (Y s t) : IntervalIntegrable (fun τ => exc Y (v.shade E τ A)) volume s t :=
  Antitone.intervalIntegrable fun _ _ l => excess_mono₃ le_rfl (v.monotone_shade e a l)

theorem integral_rk_inf_shade (Y) : ∫ τ in 0..1, rk (Y ⊓ v.shade E τ A) = (v.shadowFlag₂ E A).meanOn Y := by
  have h := Flag.lawSupportedIn_Icc_iff.1 (v.shadeFlag_spec e a (on_univ _)).2.1
  simp only [v.shade_eq e a, inf_comm Y]
  generalize v.shadowFlag₂ E A = y at *
  rw [intervalIntegral.integral_comp_sub_left (fun t => rk (y t ⊓ Y)), sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    ((y.integrates_meanOn Y).on measurableSet_Ioc fun t => ?_).2]
  by_cases l : t ≤ 0
  · simp [l, l.not_gt, top_unique (h.1 ▸ y.antitone l : ⊤ ≤ y t)]
  obtain r | r := le_or_gt t 1
  exacts [by simp [l, not_le.1 l, r], by simp [l, r.not_ge, h.2 t r]]

theorem integral_rk_shade : ∫ τ in 0..1, rk (v.shade E τ A) = rk A := by
  simpa [(v.isShadow_shadeFlag e a).mean, v.acts_const_left e a (Class.top _), exc] using v.integral_rk_inf_shade e a ⊤

theorem integral_excess_shade_eq_rank_sub (Y) : ∫ τ in 0..1, exc Y (v.shade E τ A) = rk Y - (v.shadowFlag₂ E A).meanOn Y := by
  simp [excess_eq_rank_sub_rank_inf₂, intervalIntegral.integral_sub intervalIntegrable_const (v.integrable_rk_shade e a Y 0 1), v.integral_rk_inf_shade e a]

theorem integral_excess_shade_le (Y) : ∫ τ in 0..1, exc Y (v.shade E τ A) ≤ v.acts E Y A := by
  linarith [v.integral_excess_shade_eq_rank_sub e a Y, (v.isShadow_shadeFlag e a).le (Z := Y) trivial]

theorem acts_shade (σ) : v.acts E (v.shade E σ A) A = ∫ τ in 0..1, exc (v.shade E σ A) (v.shade E τ A) := by
  rw [v.integral_excess_shade_eq_rank_sub e a, v.shade_eq e a, ← (v.isShadow_shadeFlag e a).eq, sub_sub_cancel]

theorem integrable_excess_shade_shade (b : v.field B) : IntervalIntegrable (fun τ => exc (v.shade E τ A) (v.shade E τ B)) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (integrable_excess₃ (v.monotone_shade e a).stronglyMeasurable (v.monotone_shade e b).stronglyMeasurable)

theorem integral_excess_shade_shade_le (b : v.field B) : ∫ τ in 0..1, exc (v.shade E τ A) (v.shade E τ B) ≤ exc A B := by
  have s := Class.sup _ a b
  have i {A : Ω.Sub ι} (a : v.field A) : IntervalIntegrable (fun τ => rk (v.shade E τ A)) volume 0 1 := by simpa using v.integrable_rk_shade e a ⊤ 0 1
  conv_rhs => rw [exc, ← v.integral_rk_shade e s, ← v.integral_rk_shade e b, ← intervalIntegral.integral_sub (i s) (i b)]
  exact intervalIntegral.integral_mono zero_le_one (v.integrable_excess_shade_shade e a b) ((i s).sub (i b)) fun τ =>
    sub_le_sub_right (rk_mono (sup_le (v.shade_mono e a s le_sup_left le_rfl) (v.shade_mono e b s le_sup_right le_rfl))) _

theorem integral_dist_shade_shade (b : v.field B) : ∫ τ in 0..1, dist (v.shade E τ A) (v.shade E τ B) ≤ dist A B := by
  simp only [dist_eq_excess_add_excess]
  grw [intervalIntegral.integral_add (v.integrable_excess_shade_shade e a b) (v.integrable_excess_shade_shade e b a), v.integral_excess_shade_shade_le e a b,
    v.integral_excess_shade_shade_le e b a]

theorem shade_perm (g τ) : v.shade E τ (perm g A) = perm g (v.shade E τ A) := by
  have h {A : Ω.Sub ι} (a : v.field A) (g) : perm g (v.shade E τ A) ≤ v.shade E τ (perm g A) := v.le_shade e (v.field.perm_mem g a) <| by
    simpa [← v.acts_perm e a g] using v.shade_max e a τ (perm g⁻¹ (v.shade E τ (perm g A)))
  exact (h a g).antisymm' (by simpa using (perm g).mono (h (v.field.perm_mem g a) g⁻¹))

end SteinbergRankThree.Surface.Var
