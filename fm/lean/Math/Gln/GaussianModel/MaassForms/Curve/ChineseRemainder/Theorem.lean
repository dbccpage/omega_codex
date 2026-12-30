import Gln.GaussianModel.MaassForms.Curve.ChineseRemainder.EnoughSections
import Gln.GaussianModel.Foundations.Fibres.FlatFamilies

noncomputable section

namespace Maass.Curve.Remainder

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Finset
open Fibres (overlap)

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι]
  {C : Curve Ω G P} {v : C.Var} {T : Frame Ω G P} {ε : ℝ} (σ : PartialFieldEmb v.const Ω') {B : Ω.Sub ι}

def defect (B : Ω.Sub ι) (T : Frame Ω G P) (L : Ω'.Sub Unit) : ℝ := (exc (σ (v.Γ T B)) (L.pow ι) - rk B * (rk (T.K 0) - rk L)) / T.unit

def stray (B : Ω.Sub ι) (T : Frame Ω G P) (K L : Ω'.Sub Unit) (X : Ω'.Sub ι) : ℝ := exc (σ (v.Γ T B) ⊓ K.pow ι) (L.pow ι ⊔ X) / T.unit

theorem defect_sup_add_inf (B : Ω.Sub ι) (T L L') : defect σ B T (L ⊔ L') + defect σ B T (L ⊓ L') ≤ defect σ B T L + defect σ B T L' := by
  simp only [defect, ← add_div, div_le_div_iff_of_pos_right T.unit_pos, excess_eq_rank_sub_rank_inf₂, Lin.Sub.pow_sup, Lin.Sub.pow_inf]
  have := rk_sup_add_inf (σ (v.Γ T B) ⊓ L.pow ι) (σ (v.Γ T B) ⊓ L'.pow ι)
  rw [← inf_inf_distrib_left] at this
  linarith [rk_mono (le_inf_sup (a := σ (v.Γ T B)) (b := L.pow ι) (c := L'.pow ι)), congrArg (rk B * ·) (rk_sup_add_inf L L')]

theorem stray_inf {R} {K L N : Ω'.Sub Unit} {X : Ω'.Sub ι} (l : On R L) (n : On R N) (x : On Rᶜ X) : stray σ B T (K ⊓ N) (L ⊓ N) X ≤ stray σ B T K L X := by
  have e := Fibres.left_inf_sup_right l n x
  have left (N : Ω'.Sub Unit) : N.left ι = (N.pow ι).right Unit := by ext; simp [Unique.forall_iff]
  simp only [left, ← right_sup, ← right_inf, right_inj] at e
  refine div_le_div_of_nonneg_right ?_ T.unit_pos.le
  grw [e, excess_inf_le₂, excess_eq_zero₂.2 (show _ ⊓ (K ⊓ N).pow ι ≤ N.pow ι ⊔ X from inf_le_right.trans (le_sup_of_le_left (pow_mono inf_le_right))), add_zero]
  gcongr; exact inf_le_left

theorem overlap_le {R} {K K' : ℕ → Ω'.Sub Unit} {X X' : ℕ → Ω'.Sub ι} {n n' : ℕ} {d : ℝ} (k : ∀ a, On R (K a)) (k' : ∀ a, On R (K' a)) (l : Antitone K)
    (l' : Antitone K') (x : ∀ a, On Rᶜ (X a) ∧ rk (X a) = rk B) (x' : ∀ c, On Rᶜ (X' c)) (h : ∀ a < n, ∀ c < n', d ≤ exc (X a) (X' c)) :
    overlap (K 0) (K n) (K' 0) (K' n') / T.unit * d ≤ ∑ a ∈ range n, stray σ B T (K a) (K (a + 1)) (X a) + ∑ c ∈ range n', stray σ B T (K' c) (K' (c + 1)) (X' c) +
      ∑ a ∈ range n, ∑ c ∈ range n', (defect σ B T (K a ⊓ K' c) - defect σ B T (K (a + 1) ⊓ K' c ⊔ K a ⊓ K' (c + 1))) := by
  have e := Fibres.overlap_mul_le (Γ := (σ (v.Γ T B)).right Unit) k k' l l' (fun a _ => x a) (fun c _ => x' c) h
  have left (N : Ω'.Sub Unit) : N.left ι = (N.pow ι).right Unit := by ext; simp [Unique.forall_iff]
  simp only [Fibres.defect, Fibres.corank, left, ← right_sup, ← right_inf, excess_right₃, Nat.card_unique, Nat.cast_one, one_mul] at e
  simp only [stray, defect, ← sub_div, ← sum_div, ← add_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right T.unit_pos]
  exact e.trans_eq (congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring))

structure Flat (N : Frame Ω G P → Ω'.Sub Unit) : Prop where
  le {T : Frame Ω G P} : T ∈ v.frames → N T ≤ σ (T.K 0)
  on {T : Frame Ω G P} : T ∈ v.frames → On T.sites (N T)
  bounded : ∃ M, ∀ᶠ T in wide v, rk (T.K 0) - rk (N T) ≤ M * T.unit
  small {ι : Type} [Finite ι] {B : Ω.Sub ι} {ε : ℝ} : v.Subbundle₃ B → 0 < ε → ∀ᶠ T in wide v, defect σ B T (N T) < ε

variable [IsRich Ω] {σ} {N N' : Frame Ω G P → Ω'.Sub Unit} {y y' : PPoint v.field Ω'} {ψ ψ' : Profile G}

theorem lt_defect (l : ∀ {T}, T ∈ v.frames → N T ≤ σ (T.K 0)) (o : ∀ {T}, T ∈ v.frames → On T.sites (N T)) {M}
    (h : ∀ᶠ T in wide v, rk (T.K 0) - rk (N T) ≤ M * T.unit) (b : v.Subbundle₃ B) (p : ε < 0) : ∀ᶠ T in wide v, ε < defect σ B T (N T) := by
  obtain ⟨W, f⟩ := fill b M (ε := -ε / 2) (by linarith)
  filter_upwards [h, wide_mem v, wide_width v W, wide_off v B] with T h m w t
  rw [defect, lt_div_iff₀ T.unit_pos]
  nlinarith [f T m w t σ _ (l m) (o m) h, T.unit_pos]

theorem Flat.tendsto (f : Flat σ N) (b : v.Subbundle₃ B) : Tendsto (fun T => defect σ B T (N T)) (wide v) (𝓝 0) :=
  tendsto_order.2 ⟨fun _ => lt_defect f.le f.on f.bounded.choose_spec b, fun _ => f.small b⟩

theorem Flat.sup_inf (f : Flat σ N) (f' : Flat σ N') : (Flat σ fun T => N T ⊔ N' T) ∧ Flat σ fun T => N T ⊓ N' T := by
  obtain ⟨M, h⟩ := f.bounded
  obtain ⟨M', h'⟩ := f'.bounded
  have l {T} (m : T ∈ v.frames) := sup_le (f.le m) (f'.le m)
  have l' {T} (m : T ∈ v.frames) : N T ⊓ N' T ≤ _ := inf_le_left.trans (f.le m)
  have o {T} (m : T ∈ v.frames) := Class.sup _ (f.on m) (f'.on m)
  have o' {T} (m : T ∈ v.frames) := Class.inf _ (f.on m) (f'.on m)
  have c : ∀ᶠ T in wide v, rk (T.K 0) - rk (N T ⊔ N' T) ≤ M * T.unit := h.mono fun T h => by grw [← le_sup_left, h]
  have c' : ∀ᶠ T in wide v, rk (T.K 0) - rk (N T ⊓ N' T) ≤ (M + M') * T.unit := by
    filter_upwards [h, h', wide_mem v] with T h h' m
    linarith [rk_sup_add_inf (N T) (N' T), σ.rk_eq (v.const_K_zero m) ▸ rk_mono (l m)]
  refine ⟨⟨l, o, ⟨_, c⟩, ?_⟩, l', o', ⟨_, c'⟩, ?_⟩
  all_goals
    intro ι _ B ε b p
    have q : 0 < ε / 3 := by positivity
    filter_upwards [f.small b q, f'.small b q, lt_defect l o c b (neg_neg_of_pos q), lt_defect l' o' c' b (neg_neg_of_pos q)] with T _ _ _ _
    linarith [defect_sup_add_inf σ B T (N T) (N' T)]

theorem Flat.sup (f : Flat σ N) (f' : Flat σ N') : Flat σ fun T => N T ⊔ N' T := (f.sup_inf f').1
theorem Flat.inf (f : Flat σ N) (f' : Flat σ N') : Flat σ fun T => N T ⊓ N' T := (f.sup_inf f').2

theorem excess_sections_kernel_pow (m : T ∈ v.frames) (b : v.dom T B) (E : Divisor G P) :
    exc (v.Γ T B) ((T.K E).pow ι) = T.unit * (v.h0 B T.width - v.h0 B (T.width - E.mass)) := by rw [excess_eq_rank_sub_rank_inf₂, v.rk_Γ m b, v.rk_Γ_inf m b, mul_sub]

theorem excess_inf_point_le_neg_defect (m : T ∈ v.frames) (e : y.Extends σ) (b : v.dom T B) (w : ψ.mass ≤ T.width) :
    exc (σ (v.Γ T B) ⊓ (y (T.K (ψ.about v.pt))).pow ι) (y (v.Γ T B ⊓ (T.K (ψ.about v.pt)).pow ι)) / T.unit ≤ -defect σ B T (y (T.K (ψ.about v.pt))) := by
  have k := v.field_K m ψ
  have := y.dist_inf (v.const_le (v.const_Γ T B)) (Class.pow _ k)
  rw [e.eq (v.const_Γ T B), y.map_pow k, excess_sections_kernel_pow m b, Divisor.mass_about] at this
  grw [defect, ← neg_div, div_le_div_iff_of_pos_right T.unit_pos, excess_le_dist₂ (_ ⊓ _), dist_comm, this, rk_point m, max_eq_left (sub_nonneg.2 w),
    T.rk_K_of_le (by simpa using ψ.mass_nonneg.trans w), Divisor.mass_zero]
  nlinarith [v.h0_le_add (v.dom_iff.1 b).1 (sub_le_self T.width ψ.mass_nonneg), T.unit_pos]

omit [Complete Ω] [IsRich Ω] in
theorem corank_point (m : T ∈ v.frames) (y : PPoint v.field Ω') (w : ψ.mass ≤ T.width) : rk (T.K 0) - rk (y (T.K (ψ.about v.pt))) = ψ.mass * T.unit := by
  rw [rk_point m, max_eq_left (sub_nonneg.2 w), T.rk_K_of_le (by simpa using ψ.mass_nonneg.trans w), Divisor.mass_zero]; ring

theorem flat_point (e : y.Extends σ) (ψ : Profile G) : Flat σ fun T => y (T.K (ψ.about v.pt)) := by
  refine ⟨fun m => point_le m e ψ, fun m => on_point m y ψ, ⟨ψ.mass, ?_⟩, fun {ι _ B ε} b p => ?_⟩
  · filter_upwards [wide_mem v, wide_width v ψ.mass] with T m w using (corank_point m y w).le
  · filter_upwards [wide_mem v, wide_width v ψ.mass, wide_off v B] with T m w o
    linarith [(div_nonneg (exc_nonneg ..) T.unit_pos.le).trans (excess_inf_point_le_neg_defect m e (v.dom_iff.2 ⟨v.mem_field_of_bdl b, o⟩) w)]

theorem exists_layers (e : y.Extends σ) (ψ : Profile G) (b : v.Subbundle₃ B) (p : 0 < ε) : ∃ (n : ℕ) (φ : ℕ → Profile G) (g : ℕ → G), φ 0 = 0 ∧ φ n = ψ ∧ Monotone φ ∧
    (∀ a < n, g a ∈ tsupport ψ) ∧
    ∀ᶠ T in wide v, ∑ a ∈ range n, stray σ B T (y (T.K ((φ a).about v.pt))) (y (T.K ((φ (a + 1)).about v.pt))) (shift (g a) y B) ≤ ε := by
  have f := v.mem_field_of_bdl b
  obtain ⟨η, q, s⟩ := exists_pos_mul_lt p ψ.mass
  obtain ⟨n, α, g, h, rfl⟩ := ψ.exists_cells (thin_layer f q)
  obtain ⟨α, rfl⟩ := Fin.val_injective.surjective_comp_right α
  obtain ⟨g, rfl⟩ := Fin.val_injective.surjective_comp_right g
  let φ n := ∑ a ∈ range n, (α a).about (g a)
  have t := (tendsto_finsetSum (range n) fun a _ => ((flat_point e (φ a)).tendsto b).const_sub ((α a).mass * η)).eventually_le_const (u := ε)
    (by simpa [sum_range, sum_mul] using s)
  have mono : Monotone φ := fun _ _ l => sum_le_sum_of_subset (range_mono l)
  refine ⟨n, φ, g, sum_range_zero _, sum_range _, mono, fun a l => subset_tsupport _ (h ⟨a, l⟩).2.ne', ?_⟩
  filter_upwards [t, wide_mem v, wide_width v (φ n).mass, wide_off v B] with T t m w o
  refine (sum_le_sum fun a l => ?_).trans t
  rw [mem_range] at l
  have r := (h ⟨a, l⟩).1 T m o ((φ a).about v.pt) (g a • v.pt)
  dsimp only [Function.comp_apply] at r
  rw [← Divisor.about_about, ← Divisor.about_add, show φ a + _ = φ (a + 1) from (sum_range_succ ..).symm, ← v.tr_apply, sup_comm] at r
  have k := v.field_K m
  have x := v.field_tr (g a) f
  replace r := (y.exc_value_le₂ (Class.inf _ (v.const_le (v.const_Γ T B)) (Class.pow _ (k _))) (Class.sup _ x (Class.pow _ (k _)))).trans r
  rw [y.map_sup_pow x (k _) (On.indep_compl (T.on_K _) ((v.val _).on f o)).symm, sup_comm, ← div_le_iff₀ T.unit_pos] at r
  have u := T.unit_pos
  grw [stray, excess_triangle₄ _ (y (v.Γ T B ⊓ (T.K ((φ a).about v.pt)).pow ι)), add_div, shift_apply, r,
    excess_inf_point_le_neg_defect m e (v.dom_iff.2 ⟨f, o⟩) ((Divisor.mass_mono (mono l.le)).trans w)]
  linarith

theorem exists_separate {K : Set (G × G)} (k : IsCompact K) (h : ∀ p ∈ K, ¬Same p.1 y p.2 y') :
    ∃ (ι : Type) (_ : Finite ι) (B : Ω.Sub ι), v.Subbundle₃ B ∧ ∃ d > 0, ∀ p ∈ K, d ≤ exc (shift p.1 y B) (shift p.2 y' B) := by
  refine k.induction_on ⟨Unit, inferInstance, ⊤, Class.top _, 1, by simp⟩ (fun s t l ⟨ι, i, B, b, d, p, h⟩ => ⟨ι, i, B, b, d, p, fun _ m => h _ (l m)⟩) ?_ fun p m => ?_
  · rintro s t ⟨ι, _, B, b, d, p, h⟩ ⟨ι', _, B', b', d', p', h'⟩
    refine ⟨_, inferInstance, _, Class.prod _ b b', _, lt_min p p', fun q m => ?_⟩
    simp only [PSpec.map_prod _ (v.mem_field_of_bdl b) (v.mem_field_of_bdl b'), excess_prod₂]
    exact m.elim (fun m => (min_le_left ..).trans ((h q m).trans (by simp))) fun m => (min_le_right ..).trans ((h' q m).trans (by simp))
  obtain ⟨ι, i, A, a, n⟩ : ∃ (ι : Type) (_ : Finite ι) (A : Ω.Sub ι), v.field A ∧ shift p.1 y A ≠ shift p.2 y' A := by simpa [Same] using h p m
  obtain ⟨B, b, d⟩ := v.exists_subbundle_dist_lt₃ a (half_pos (dist_pos.2 n))
  have f := v.mem_field_of_bdl b
  have q : 0 < exc (shift p.1 y B) (shift p.2 y' B) := by
    have := dist_eq_two_mul_excess (shift p.1 y B) (shift p.2 y' B)
    simp only [PSpec.rk_eq _ f] at this
    linarith [dist_triangle4_right (shift p.1 y A) (shift p.2 y' A) (shift p.1 y B) (shift p.2 y' B), (shift p.1 y).dist_le a f, (shift p.2 y').dist_le a f]
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (((continuous_excess₃ (continuous_shift y f).fst' (continuous_shift y' f).snd').tendsto p).eventually_const_le (half_lt_self q)),
    ι, i, B, b, _, half_pos q, fun _ h => h⟩

theorem tendsto_overlap (e : y.Extends σ) (e' : y'.Extends σ) (h : ∀ g ∈ tsupport ψ, ∀ g' ∈ tsupport ψ', ¬Same g y g' y') (f : Flat σ N) :
    Tendsto (fun T => (exc (N T) (y' (T.K (ψ'.about v.pt))) - exc (y (T.K (ψ.about v.pt)) ⊓ N T) (y' (T.K (ψ'.about v.pt)))) / T.unit) (wide v) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε p => .of_forall fun T => p.trans_le (div_nonneg (sub_nonneg.2 (excess_mono₃ inf_le_right le_rfl)) T.unit_pos.le), fun ε p => ?_⟩
  obtain ⟨ι, _, B, b, d, q, s⟩ := exists_separate (ψ.hasCompactSupport.prod ψ'.hasCompactSupport) fun p m => h _ m.1 _ m.2
  have r : 0 < ε * d / 3 := by positivity
  obtain ⟨n, φ, g, z, rfl, l, k, t⟩ := exists_layers e ψ b r
  obtain ⟨n', φ', g', z', rfl, l', k', t'⟩ := exists_layers e' ψ' b r
  have F a c := ((flat_point e (φ a)).inf f).inf (flat_point e' (φ' c))
  have D := tendsto_finsetSum (range n) fun a _ => tendsto_finsetSum (range n') fun c _ => ((F a c).tendsto b).sub (((F (a + 1) c).sup (F a (c + 1))).tendsto b)
  filter_upwards [t, t', D.eventually_lt_const (u := ε * d / 3) (by simpa using r), wide_mem v, wide_off v B] with T t t' D m o
  have x := v.mem_field_of_bdl b
  have := overlap_le σ (T := T) (n := n) (n' := n') (fun a => Class.inf _ (on_point m y (φ a)) (f.on m)) (fun c => on_point m y' (φ' c))
    (fun _ _ h => inf_le_inf_right _ (point_anti m y (l h))) (fun _ _ h => point_anti m y' (l' h))
    (fun a => ⟨(shift (g a) y).on x o, (shift (g a) y).rk_eq x⟩) (fun c => (shift (g' c) y').on x o) fun a u c w => s (g a, g' c) ⟨k a u, k' c w⟩
  grw [sum_le_sum fun a _ => stray_inf σ (on_point m y (φ (a + 1))) (f.on m) ((shift (g a) y).on x o), t, t', z, z', point_zero m e, point_zero m e',
    inf_eq_right.2 (f.le m), Fibres.overlap_eq inf_le_right (point_le m e' _), inf_eq_left.2 (f.le m), inf_eq_left.2 (inf_le_right.trans (f.le m)),
    ← excess_eq_rank_sub_rank_inf₂, ← excess_eq_rank_sub_rank_inf₂] at this
  exact lt_of_mul_lt_mul_right (by linarith) q.le

variable (σ) in
def meet (y : κ → PPoint v.field Ω') (ψ : κ → Profile G) (s : Finset κ) (T : Frame Ω G P) : Ω'.Sub Unit :=
  σ (T.K 0) ⊓ s.inf fun k => y k (T.K ((ψ k).about v.pt))

variable {y : κ → PPoint v.field Ω'} {ψ : κ → Profile G}

omit [Complete Ω] [IsRich Ω] in
@[simp] theorem meet_empty : meet σ y ψ ∅ = fun T => σ (T.K 0) := by ext1; simp [meet]

omit [Complete Ω] [IsRich Ω] in
theorem meet_cons {k s} (n : k ∉ s) : meet σ y ψ (cons k s n) = fun T => y k (T.K ((ψ k).about v.pt)) ⊓ meet σ y ψ s T := by
  ext1; rw [meet, inf_cons, inf_left_comm, meet]

theorem flat_meet (e' : y'.Extends σ) (e : ∀ k, (y k).Extends σ) (s) : Flat σ (meet σ y ψ s) := by
  induction s using cons_induction with
  | empty =>
    have f := flat_point e' 0
    have z := (wide_mem v).mono fun T m => point_zero m e'
    exact meet_empty (σ := σ) ▸ ⟨fun _ => le_rfl, fun m => on_K σ m v.div_zero, f.bounded.imp fun _ h => h.mp (z.mono fun _ z h => z ▸ h),
      fun b p => (f.small b p).mp (z.mono fun _ z h => z ▸ h)⟩
  | cons k s n ih => exact meet_cons (σ := σ) n ▸ (flat_point (e k) _).inf ih

theorem tendsto_meet (e : ∀ k, (y k).Extends σ) (h : Pairwise fun a b => ∀ g ∈ tsupport (ψ a), ∀ g' ∈ tsupport (ψ b), ¬Same g (y a) g' (y b)) (s) :
    Tendsto (fun T => (rk (T.K 0) - rk (meet σ y ψ s T)) / T.unit) (wide v) (𝓝 (∑ k ∈ s, (ψ k).mass)) := by
  have one k s (n : k ∉ s) : Tendsto (fun T => exc (meet σ y ψ s T) (y k (T.K ((ψ k).about v.pt))) / T.unit) (wide v) (𝓝 (ψ k).mass) := by
    induction s using cons_induction with
    | empty =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [wide_mem v, wide_width v (ψ k).mass] with T m w
      rw [meet_empty, excess_of_ge₂ (point_le m (e k) _), σ.rk_eq (v.const_K_zero m), corank_point m _ w, mul_div_cancel_right₀ _ T.unit_pos.ne']
    | cons j s u ih =>
      rw [mem_cons, not_or] at n
      simpa [meet_cons, sub_div] using (ih n.2).sub (tendsto_overlap (e j) (e k) (h (Ne.symm n.1)) (flat_meet (ψ := ψ) (e k) e s))
  induction s using cons_induction with
  | empty => exact tendsto_const_nhds.congr' ((wide_mem v).mono fun T m => by simp [σ.rk_eq (v.const_K_zero m)])
  | cons k s n ih => rw [sum_cons, meet_cons]; exact ((one k s n).add ih).congr fun T => by rw [excess_eq_rank_sub_rank_inf₂, inf_comm]; ring

end Maass.Curve.Remainder
