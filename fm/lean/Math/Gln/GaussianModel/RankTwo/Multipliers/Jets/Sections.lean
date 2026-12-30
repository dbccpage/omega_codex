import Gln.GaussianModel.RankTwo.Multipliers.Jets.BaseChangeHulls

namespace RankTwoForms.Jets
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Varieties.Stable Lin.Sub Filter Topology

theorem mul_excess_quot_le {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {N A W C : Ω.Sub Unit} {S : Set Site} {v : ℝ} (r : k.Rich) (l : 0 ≤ v)
    (kn : k N) (kw : k W) (c : k C) (n : On S N) (a : On S A) (w : On Sᶜ W) :
    v * exc (N ⊓ W) (A ⊔ C) ≤ exc (N ⊓ W) C + (v * exc N A - rawHull k v N A) * rk W := by
  have d := mul_exc_sub_unnormalisedHull_anti (k.inf kn kw) l (le_sup_left (a := A) (b := C))
  have h := rawHull_le (N := N ⊓ W) (A := A ⊔ C) l c
  rw [excess_eq_zero₂.2 le_sup_right] at h
  rw [unnormalisedHull_inf_const r l kn kw n a w, excess_inf_eq_mul_rk₂ n a w] at d
  linarith

variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)]
  {𝓕 : Varieties Ω (Fin 2)} {𝓖 : Varieties Ω' (Fin 2)} {T X F P : ∀ n, Sys (Ω' n)} {κ : I → ℝ} {a : Fin 2 → ℝ} {Λ ε v c : ℝ}

theorem exists_stable (t : 𝓖.IsPad T κ a) (x : 𝓖.Over X) (l : 0 ≤ Λ) (h : 𝓖.hullIn (T * X) κ Λ < 𝓖.hull X Λ + ε) : ∃ S : ∀ n, Sys (Ω' n),
    (∀ᶠ n in 𝓖.𝒰, (S n).IsSub (𝓖.const n) (T n * X n) ∧ (T n * X n).raw (𝓖.const n) (Λ * κ n) = (T n * X n).size - (S n).size + Λ * κ n * (S n).rank) ∧
    ∀ T' κ' a', 𝓖.IsPad T' κ' a' → ∀ᶠ n in 𝓖.𝒰, (S n).rank / (T n * X n).rank * (Λ - (T' n * S n).hull (𝓖.const n) (Λ * κ' n) / κ' n) < ε := by
  have o := t.box.even.over.mul x
  have p := t.unit_pos
  obtain ⟨S, s⟩ := skolem.1 (o.mono fun n o => Sys.exists_minimiser o.source (mul_nonneg l (p n).le))
  refine ⟨S, s.mono fun _ s => ⟨s.1, s.2.1⟩, fun T' κ' a' t' => ?_⟩
  have mem : ∀ᶠ n in 𝓖.𝒰, (S n).rank / (T n * X n).rank ∈ Set.Icc 0 1 :=
    s.mono fun _ s => ⟨div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _), div_le_one_of_le₀ s.1.rank_le (Sys.rank_nonneg _)⟩
  have share := 𝓖.tendsto_lim mem
  have z := (𝓖.lim_mem mem).1
  generalize (𝓖.lim fun n => (S n).rank / (T n * X n).rank) = σ at share z
  obtain rfl | z := z.eq_or_lt
  · filter_upwards [(share.mul_const Λ).eventually_lt_const (u := ε) (by linarith [t.hull_le x l]), mem] with n e m
    have := t'.unit_pos n
    exact e.trans_le' (mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg (Sys.hull_nonneg (by positivity)) this.le)) m.1)
  have k : 𝓖.Over S := by
    filter_upwards [s, o, share.eventually_const_lt z] with n s o e using s.1.over o ((div_pos_iff_of_pos_right o.pos).1 e)
  refine (share.mul ((tendsto_hullIn (t'.box.even.over.mul k) t'.unit_pos l).const_sub Λ)).eventually_lt_const ?_
  obtain ⟨c, lo, hi⟩ := exists_between h
  have := t.hull_le_sub (c := c - Λ * σ) x l (share := share) <| by
    filter_upwards [s, o, ((tendsto_hullIn o p l).sub (share.const_mul Λ)).eventually_le_const (sub_lt_sub_right lo _)] with n s o e
    have := o.pos; have := p n
    rw [Sys.hull_eq_div, s.2.1] at e
    dsimp only [Pi.mul_apply] at *
    field_simp at e
    exact ⟨s.1, by linarith⟩
  linear_combination this + hi + σ * t'.hull_le k l

variable (𝓖) in
def Sections (ε Λ : ℝ) (F P : ∀ n, Sys (Ω' n)) : Prop := ∀ T κ a, 𝓖.IsPad T κ a → ∀ᶠ n in 𝓖.𝒰, ∃ S : Sys (Ω' n), S.IsSub (𝓖.const n) (F n * P n) ∧
  S.rank * (Λ * κ n - (T n * S).hull (𝓖.const n) (Λ * κ n)) ≤ ε * κ n * (F n * P n).rank ∧
    ∀ (U : Set Site) (N A W Y C), sys N A = F n → sys W Y = P n → sys C (A ⊔ Y) = S → C ≤ N ⊓ W → On U N → On U A → On Uᶜ W →
      exc (N ⊓ W) (A ⊔ C) ≤ (1 + ε) * (F n * P n).rank

theorem sections_of_hull (t : 𝓖.IsPad T κ a) (f : 𝓖.Over F) (p : 𝓖.Over P) (b : ∀ᶠ n in 𝓖.𝒰, (P n).size ≤ c * (P n).rank) (l : 0 ≤ Λ) (z : 0 < v)
    (full : 𝓖.hull F v = v) (h : 𝓖.hullIn (T * (F * P)) κ Λ < 𝓖.hull (F * P) Λ + ε) (few : 𝓖.hullIn (T * F * P) κ Λ < (1 + ε) * v) : Sections 𝓖 ε Λ (T * F) P := by
  intro T' κ' a' t'
  obtain ⟨S, s, stable⟩ := exists_stable t (f.mul p) l h
  have o := t.box.even.over.mul f
  have e : 𝓖.hullIn (T * F) κ v = v := (hullIn_le o t.unit_pos z.le).antisymm (full.ge.trans (t.hull_le f z.le))
  filter_upwards [s, stable _ _ _ t', o, p, b, ((tendsto_hullIn (o.mul p) t.unit_pos l).add
    (((tendsto_hullIn o t.unit_pos z.le).const_sub v).mul_const c)).eventually_le_const (u := (1 + ε) * v) (by simpa [e])] with n s stable o p b few
  simp only [Pi.mul_apply, ← mul_assoc] at s stable o few ⊢
  generalize T n * F n = G at *
  have := t.unit_pos n; have := t'.unit_pos n; have := (o.mul p).pos
  refine ⟨S n, s.1, by field_simp at stable; linarith, ?_⟩
  rintro U N A W Y C rfl y e le n' a w
  rw [Sys.hull_eq_div, s.2] at few
  have kc := s.1.source
  simp only [← y, ← e, Sys.over_sys, Sys.source_mem_sys, Sys.size_mul, Sys.rank_mul, Sys.size_sys, Sys.rank_sys, Sys.hull_sys] at kc o p b few ⊢
  have pos : 0 < v * κ n := by positivity
  have q := mul_excess_quot_le (𝓖.term n).rich pos.le o.1 p.1 kc n' a w
  rw [excess_of_ge₂ le, (On.indep_compl n' w).rk_inf] at q
  have d := mul_le_mul_of_nonneg_left b (sub_nonneg.2 (unnormalisedHull_le_mul (A := A) o.1 pos.le))
  have := o.2.2; have := p.2.2
  have : 0 ≤ Λ * κ n * exc C (A ⊔ Y) := mul_nonneg (by positivity) (exc_nonneg ..)
  generalize rawHull (𝓖.term n).const (v * κ n) N A = H at *
  field_simp at few
  exact le_of_mul_le_mul_left (by linarith) pos

theorem eventually_sections (e : Changes 𝓕 𝓖) (p : 𝓖.Rational P) (b : ∀ᶠ n in 𝓖.𝒰, (P n).size ≤ c * (P n).rank) (l : 0 < Λ) (z : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ F, 𝓖.Box F (fun _ => x) → ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, Sections 𝓖 ε (Λ * x ^ 2) (e.sys T.sys * F) P := by
  obtain ⟨δ, d, few⟩ := exists_hullIn_lt_one_add_mul_prod 𝓖 l z
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun i => (tendsto_id.const_mul_atTop d).eventually_ge_atTop (𝓖.deg P i)] with x pos deg F f
  have o := f.even.over.mul p.over
  have l : 0 ≤ Λ * x ^ 2 := by positivity
  filter_upwards [e.eventually_isPad₂ .univ, eventually_absorbed_map e o, eventually_width_le_of_mem .univ (mul_pos d pos),
    (tendsto_hullIn_map e o l).eventually_lt_const (lt_add_of_pos_right _ z)] with T t ab w h
  refine sections_of_hull t f.even.over p.over b l (pow_pos pos 2) (by simp [f.hull_eq (sq_nonneg x)]) h ?_
  simpa using few (b := fun _ => x) (mul_assoc _ F P ▸ ab) T.κ_pos (t.box.mul f).even p fun i => ⟨pos, by dsimp; linarith [w i (by simp)], deg i⟩

end RankTwoForms.Jets
