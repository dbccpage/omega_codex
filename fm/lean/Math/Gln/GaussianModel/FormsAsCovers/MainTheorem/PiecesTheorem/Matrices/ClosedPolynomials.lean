import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SlowlyGrowingDiagonals

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Matrix
open Submodule (span)

local notation "I" => ℕ × ℕ × ℕ

variable {K F M N : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup M] [Module Kᵐᵒᵖ M] [AddCommGroup N] [Module Kᵐᵒᵖ N] {u v w : ℝ × ℝ} {ε : ℝ}

theorem Rk_eq_zero {X Y : Submodule Kᵐᵒᵖ M} (h : ∀ ε > (0 : ℝ), Rk X Y ≤ .ofReal ε) : Rk X Y = 0 :=
  bot_unique (ENNReal.le_of_forall_pos_le_add fun ε p _ => by simpa using h ε p)

theorem exists_dense {X : Submodule Kᵐᵒᵖ M} (f : Rk X ⊥ ≠ ⊤) : ∃ A : Set M, A.Countable ∧ A ⊆ X ∧ Rk X (span _ A) = 0 := by
  choose Z le g l using fun n : ℕ => Rk.exists_fg_near f (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n))).ne'
  choose A e using g
  refine ⟨⋃ n, A n, Set.countable_iUnion (A · |>.countable_toSet), Set.iUnion_subset fun n => Submodule.span_le.1 ((e n).trans_le (le n)), Rk_eq_zero fun ε p => ?_⟩
  obtain ⟨n, k⟩ := exists_nat_one_div_lt p
  exact (Rk.anti_right (sup_le ((e n).ge.trans (Submodule.span_mono (Set.subset_iUnion (fun n => (A n : Set M)) n))) bot_le)).trans ((l n).le.trans (ENNReal.ofReal_le_ofReal k.le))

theorem exists_iso [IsLat K M] {Z : Submodule Kᵐᵒᵖ N} (g : Z.FG) (s : Saturated (⊥ : Submodule Kᵐᵒᵖ N)) {R : Submodule Kᵐᵒᵖ (M × N)} (graph : ∀ x ∈ R, x.1 = 0 → x.2 = 0)
    (le : R.map (.snd ..) ≤ Z) (dense : Rk Z (R.map (.snd ..)) = 0) (size : Rk (⊤ : Submodule Kᵐᵒᵖ M) ⊥ ≤ Rk Z ⊥) :
    ∃ f : M →ₗ[Kᵐᵒᵖ] N, Function.Injective f ∧ f.range = Z ∧ ∀ x ∈ R, f x.1 = x.2 := by
  have := s.isLat_of_fg g
  obtain ⟨n, l⟩ := ENNReal.exists_nat_gt (Rk_ne_top g ⊥)
  obtain ⟨i, p, e⟩ := IsLat.exists_split (A := K) (M := Z) (N := Fin n → K) (by simpa [Rk_top_pi] using l.le)
  obtain ⟨ι, null⟩ := exists_embedding (size.trans l.le)
  have inj : (ι ∘ₗ .fst .. ∘ₗ R.subtype).ker = ⊥ := bot_unique fun x m =>
    have z : x.1.1 = 0 := saturated_bot null m
    Subtype.ext (Prod.ext z (graph _ x.2 z))
  obtain ⟨E, shows⟩ := exists_shows ((congrArg (Rk · ⊥) inj).trans (Rk.self _))
  obtain ⟨A, -, k⟩ := shows.exists_matrix (i ∘ₗ (LinearMap.snd .. ∘ₗ R.subtype).codRestrict Z fun x => le ⟨x, x.2, rfl⟩)
  have val (x) (m : x ∈ R) : ((p ∘ₗ Mx.lin A ∘ₗ ι) x.1).1 = x.2 := congrArg Subtype.val ((congrArg p (k ⟨x, m⟩)).trans (e _))
  generalize p ∘ₗ Mx.lin A ∘ₗ ι = f at val
  have onto : f.range = ⊤ := top_unique <| saturated_iff_fg.2 (Submodule.fg_range f) <| bot_unique <| by
    rw [← Rk.map_eq Z.injective_subtype, Z.map_subtype_top]
    exact (Rk.anti_right (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, ⟨x.1, rfl⟩, val x m⟩)).trans dense.le
  exact ⟨Z.subtype ∘ₗ f, Z.injective_subtype.comp (IsLat.injective_of_surjective (LinearMap.range_eq_top.1 onto) (by simpa using size)), by simp [LinearMap.range_comp, onto], val⟩

variable (K) in
abbrev times (y : Up F) : AmbientSpace K F →ₗ[(Up K)ᵐᵒᵖ] AmbientSpace K F := DistribSMul.toLinearMap _ _ y

theorem tendsto_area (v : ℝ × ℝ) (c : ℝ) : Tendsto (fun δ : ℝ => area (v + (c * δ, c * δ))) (𝓝[>] 0) (𝓝 (area v)) :=
  (Continuous.tendsto' (by unfold area; fun_prop) 0 _ (by simp [Prod.mk_zero_zero])).mono_left nhdsWithin_le_nhds

namespace Pads
variable (S : Pads K F) {x : AmbientSpace K F}

theorem upTo_fg (v) : (S.upTo v).FG := by
  classical
  obtain ⟨m, lt⟩ := exists_nat_gt (area v)
  let E (q) : Matrix (Fin (S.n q)) _ K := diagonal fun _ => S.cut q v
  obtain ⟨U, h⟩ := Filter.skolem.1 (((S.size v).eventually_le_const lt).mono fun q l => exists_compress (E := E q) (n := m) (by simp [E, S.cut_cut]) <| by
    simpa [E, Mx.rk_diagonal, cut, (evenEmbedding_apart_oddEmbedding ..).rank_mul, corner_spec.2, div_eq_mul_inv, mul_assoc] using l)
  obtain ⟨W, h⟩ := Filter.skolem.1 h
  refine Submodule.fg_iff_exists_fin_generating_family.2 ⟨m, fun b => S.out fun q l => S.cut q v * W q l b,
    le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun b => by exact ⟨_, fun q l => by rw [← mul_assoc, S.cut_cut q le_rfl], rfl⟩)) ?_⟩
  rintro _ ⟨c, has, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun b => op (mk₃ fun q => (U q *ᵥ c q) b), ?_⟩
  simp only [op_out, ← map_sum]
  refine vec_congr (h.mono fun q e => congrArg _ (funext fun l => ?_))
  simp only [Finset.sum_apply, Pi.smul_apply, op_smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  change _ * (W q *ᵥ _) l = _
  rw [mulVec_mulVec, e, mulVec_diagonal, has, has]

theorem eventually_along {y : ℕ → Up F} (h : ∀ ε > (0 : ℝ), ∀ᶠ l in atTop, Rk ((Up K)ᵐᵒᵖ ∙ x) ((S.upTo v).map (times K (y l))) < .ofReal ε) :
    ∀ᶠ ℓ in slow, x ∈ (S.upTo v).map (times K (along ℓ y)) := by
  obtain ⟨z, rfl⟩ := vec_surjective x
  let Close (q : I) (Y : F) (c : Fin (S.n q) → K) (ε : ℝ) := c ∈ fixed _ (S.cut q v) ∧
    ∃ s a u w, ‖s‖ ≤ ε ∧ ‖a‖ ≤ ε ∧ z q - ev Y * comb K (ev <| S.E q ·) c = ev s * u + w * emb K F a
  have k {ε} (p : 0 < ε) : ∀ᶠ l in atTop, ∀ᶠ q in tripleUltrafilter, ∃ c, Close q (rep (y l) q) c ε := (h ε p).mono fun l k => by
    simp only [Rk_span, iInf_lt_iff, ENNReal.ofReal_lt_ofReal_iff p, rkOf_field] at k
    obtain ⟨a, m, lt⟩ := k
    obtain ⟨b, r⟩ := OpField.regular a
    obtain ⟨_, ⟨c, has, rfl⟩, e⟩ := Submodule.smul_mem _ (op b) m
    obtain ⟨t, et⟩ := mk₃_surjective (a * b)
    rw [← mul_smul, ← op_mul, ← et, op_vec, DistribSMul.toLinearMap_apply, ← mk_rep (y l), out_apply, smul_vec] at e
    obtain ⟨s, d, null, one, dvd⟩ := mem_nulls.1 (vec_eq_zero.1 ((map_sub ..).trans (sub_eq_zero.2 e.symm)))
    filter_upwards [null_iff.1 null ε p, (tendsto_mk₃ (1 - t * d)).eventually_le_const (u := ε) (by
      rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_one, one, mul_one, et, rank_one_sub (by rw [← mul_assoc, r])]
      linarith [(congrArg norm r).ge.trans (Laurent.rank_mul_le_left (a * b) a)])] with q i j
    obtain ⟨u, e⟩ := dvd q
    exact ⟨_, has.smul d q, _, _, u, z q, i, j, by rw [← e, LinearMap.map_smul]; simp [-comb_apply, mul_sub, sub_mul, mul_assoc]⟩
  filter_upwards [eventually_countable_forall.2 fun n : ℕ => eventually_slow (k (Nat.one_div_pos_of_nat (n := n)))] with ℓ h
  obtain ⟨c, close, lim⟩ := exists_slow' (fun q (c : _ × ℝ) => Close q (rep (y (ℓ q)) q) c.1 c.2) (fun _ c => c.2)
    (fun q => ⟨(0, 1), Submodule.zero_mem _, 1, 0, z q, 0, by simp⟩) fun ε p => let ⟨n, l⟩ := exists_nat_one_div_lt p; (h n).mono fun _ ⟨c, k⟩ => ⟨(c, _), k, l.le⟩
  exact ⟨_, ⟨(c · |>.1), (close · |>.1), rfl⟩, (smul_vec ..).trans (vec_eq_vec (vec_small fun ε p => (lim ε p).mono fun q l =>
    let ⟨s, a, u, w, i, j, e⟩ := (close q).2; ⟨s, a, u, w, i.trans l, j.trans l, e⟩)).symm⟩

theorem saturated (v) : Saturated (S.upTo v) := fun X z x m => by
  obtain ⟨ℓ, y, m, e⟩ := (S.eventually_along (v := v) (x := x) (y := fun _ => 1) fun ε p => .of_forall fun _ =>
    (Rk.mono (Y' := S.upTo v) ((Submodule.span_singleton_le_iff_mem ..).2 m) fun y m => by exact ⟨y, m, one_smul (Up F) y⟩).trans_lt (z.trans_lt (ENNReal.ofReal_pos.2 p))).exists
  rwa [← e, DistribSMul.toLinearMap_apply, show along ℓ (fun _ => (1 : Up F)) = 1 from mk_rep _, one_smul]

theorem Rk_sub {X Y : Submodule (Up K)ᵐᵒᵖ (AmbientSpace K F)} (l : Y ≤ X) (a : Rk X ⊥ ≤ .ofReal (area w)) {r} (p : 0 ≤ r) (b : .ofReal r ≤ Rk Y ⊥) : Rk X Y ≤ .ofReal (area w - r) := by
  rw [ENNReal.ofReal_sub _ p]; exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ((add_le_add le_rfl b).trans ((Rk.add_of_le l bot_le).trans_le a))

theorem dense (v) : Rk (S.upTo v) (S.O v) = 0 := by simpa using Rk_sub (S.O_le v) (S.Rk_upTo v).le (area_nonneg v) (S.Rk_O v).ge

include S in
theorem saturated_bot : Saturated (⊥ : Submodule (Up K)ᵐᵒᵖ (AmbientSpace K F)) := fun X z x m => by
  obtain ⟨ℓ, y, -, e⟩ := (S.eventually_along (v := 0) (x := x) (y := fun _ => 0) fun ε p => .of_forall fun _ =>
    (Rk.mono ((Submodule.span_singleton_le_iff_mem ..).2 m) bot_le).trans_lt (z.trans_lt (ENNReal.ofReal_pos.2 p))).exists
  rw [← e, DistribSMul.toLinearMap_apply, show along ℓ (fun _ => (0 : Up F)) = 0 from mk_rep _, zero_smul]; rfl

variable {S}

theorem mem_upTo (h : ∀ δ > 0, x ∈ S.upTo (v + (δ, δ))) : x ∈ S.upTo v := by
  refine S.saturated v (Rk_eq_zero fun ε p => ?_) (Submodule.mem_span_singleton_self x)
  obtain ⟨δ, z, l⟩ := (eventually_mem_nhdsWithin.and ((tendsto_area v 1).eventually_le_const (lt_add_of_pos_left _ p))).exists
  exact (Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 (h δ z))).trans <| (Rk_sub (S.upTo_mono (le_add_of_nonneg_right (Prod.mk_le_mk.2 ⟨z.le, z.le⟩)))
    (S.Rk_upTo _).le (area_nonneg v) (S.Rk_upTo v).ge).trans (ENNReal.ofReal_le_ofReal (by simpa using l))

theorem isPoly_of {z : Up F} (h : ∀ w, ∀ x ∈ S.O w, z • x ∈ S.upTo (v + w)) : S.IsPoly v z := fun w _ m =>
  (S.saturated _).comap (times K z) (bot_unique ((Rk.anti_right (h w)).trans (S.dense w).le)) m

end FormsAsCovers.Summit.Prime.Yoneda.Pads
