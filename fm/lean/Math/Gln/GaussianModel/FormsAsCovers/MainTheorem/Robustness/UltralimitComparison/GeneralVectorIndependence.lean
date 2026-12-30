import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.WongSequence
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.InvertibleConstants

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule MulOpposite Grand Grand.Variety FormsAsCovers.Blur.True
open scoped ENNReal Pointwise
variable (K F : Type) [OpField K] [OpField F] [Consts K F]

variable {K} in
theorem exists_units_off (μ : Type) [Fintype μ] [DecidableEq μ] [Nonempty μ] {T : Set Site} (h : T.Countable) : ∃ E : μ → μ → K, Hall.IsUnits E ∧ ∀ a b, Lies Tᶜ (E a b) := by
  obtain ⟨E, _, u, -, d, l⟩ := Hall.exists_units (R := K) (ι := μ) h
  exact ⟨E, u, fun a b => (l a b).mono d.subset_compl_left⟩

structure Bimodule where
  (k Φ U : Type)
  [ground : OpField k]
  [field : OpField Φ]
  [group : AddCommGroup U]
  [module : Module Φᵐᵒᵖ U]
  x : F →+* Module.End Φᵐᵒᵖ U
  j : K →+* Φ
  small : k →ₒ K
  hull : ℝ → Set F → ℝ
  L : AddSubgroup U
  even {u} (c : K) : u ∈ L → x (emb K F (ev c)) u = op (j (ev c)) • u
  odd {u} : u ∈ L → ∃ T : Set Site, T.Countable ∧ ∀ c : K, Lies Tᶜ c → x (emb K F (od c)) u = op (j (od c)) • u
  smul_mem {u} (c : k) : u ∈ L → op (j (od (small c))) • u ∈ L

attribute [instance] Bimodule.ground Bimodule.field Bimodule.group Bimodule.module

namespace Bimodule
variable {K F} (B : Bimodule K F) {u : B.U} {A : Set F} {e z : K} {r δ : ℝ}

theorem x_x (a b : F) (u) : B.x a (B.x b u) = B.x (a * b) u := by rw [map_mul]; rfl
theorem smul_smul (a b : K) (u : B.U) : op (B.j b) • op (B.j a) • u = op (B.j (a * b)) • u := by rw [map_mul, op_mul, mul_smul]

def span (A : Set F) (u : B.U) : Submodule B.Φᵐᵒᵖ B.U := .span _ ((B.x · u) '' (ev '' A))

def comb (A : Set F) [Fintype A] : B.U →+ (A → B.Φ) →ₗ[B.Φᵐᵒᵖ] B.U :=
  .mk' (fun u => ⟨⟨fun φ => ∑ a, op (φ a) • B.x (ev a.1) u, by simp [add_smul, Finset.sum_add_distrib]⟩, by simp [Finset.smul_sum, mul_smul]⟩)
    fun _ _ => LinearMap.ext (by simp [Finset.sum_add_distrib])

theorem comb_apply [Fintype A] (u φ) : B.comb A u φ = ∑ a, op (φ a) • B.x (ev a.1) u := rfl
theorem comb_smul [Fintype A] (c : B.Φ) (u φ) : B.comb A (op c • u) φ = B.comb A u (c • φ) := by simp [comb_apply, mul_smul]

theorem x_comb [Fintype A] {s : F} (h : ∀ a, Commute s (ev a)) (u φ) : B.x s (B.comb A u φ) = B.comb A (B.x s u) φ := by
  simp only [comb_apply, map_sum, map_smul, x_x, (h _).eq]

theorem range_comb [Fintype A] (u) : (B.comb A u).range = B.span A u := by
  ext v; rw [span, Set.image_image, Set.image_eq_range, mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨_, e⟩ => ⟨_, e⟩, fun ⟨φ, e⟩ => ⟨(φ · |>.unop), e⟩⟩

theorem Rk_span_le (h : ∀ c, B.x (emb K F (ev c)) u = op (B.j (ev c)) • u) (fix : op (B.j (od e)) • u = u) (A A' : Set F) (y : F) :
    Rk (B.span A u) (B.span A' u ⊔ (B.x (ev y)).range) ≤ .ofReal ‖e‖ * Rk (.span Kᵐᵒᵖ A) (.span Kᵐᵒᵖ A' ⊔ ideal K y) := by
  let f : F →+ B.U := .mk' (fun a => B.x (ev a) u) (by simp)
  have lin (c : K) (a) : f (op c • a) = op (B.j.comp ev c) • f a := by
    change B.x (ev (a * emb K F c)) u = _
    rw [map_mul, ← x_x, ← map_ev, h, map_smul]; rfl
  have eq (A : Set F) : B.span A u = .span _ (f '' A) := by rw [span, Set.image_image]; rfl
  rw [eq A, Set.image_eq_range, span_range_eq_iSup, ← one_mul (Rk _ _), ← Subtype.range_coe (s := A), span_range_eq_iSup, Subtype.range_coe]
  refine gauge_compare fun a t => ?_
  rw [one_mul, Rk_span (a : F), iInf_subtype']
  have : Nonempty {c : K // op c • a.1 ∈ (t.sup fun a => Kᵐᵒᵖ ∙ a.1) ⊔ (.span Kᵐᵒᵖ A' ⊔ ideal K y)} := ⟨0, by simp⟩
  rw [ENNReal.mul_iInf (by simp)]
  refine le_iInf fun ⟨c, m⟩ => ?_
  obtain ⟨c', i⟩ := OpField.regular c
  have idem : c * c' * (c * c') = c * c' := by rw [← mul_assoc, i]
  have rank : ‖1 - c * c'‖ ≤ 1 - ‖c‖ := by rw [rank_one_sub idem]; linarith [rank_mul_le_left (c * c') c, congrArg norm i]
  have mem : f (op (c * c') • a.1) ∈ (t.sup fun a => B.Φᵐᵒᵖ ∙ f a.1) ⊔ (B.span A' u ⊔ (B.x (ev y)).range) := by
    let g : F →ₛₗ[(B.j.comp ev).op] B.U := ⟨f.toAddHom, fun c => lin c.unop⟩
    rw [op_mul, mul_smul]
    refine (mem_comap (f := g)).1 (SetLike.le_def.1 (sup_le (Finset.sup_le fun b m => ?_) (sup_le (span_le.2 fun b m => ?_) ?_)) (Submodule.smul_mem _ (op c') m))
    · exact (span_singleton_le_iff_mem _ _).2 (mem_sup_left (Finset.le_sup (f := fun a : A => B.Φᵐᵒᵖ ∙ f a.1) m (mem_span_singleton_self _)))
    · exact mem_sup_right (mem_sup_left (subset_span ⟨_, ⟨b, m, rfl⟩, rfl⟩))
    · rintro _ ⟨b, rfl⟩; exact mem_sup_right (mem_sup_right ⟨f b, (B.x_x ..).trans (congrArg (B.x · u) (map_mul ev y b).symm)⟩)
  refine le_trans (b := Rk (B.Φᵐᵒᵖ ∙ op (B.j (ev (1 - c * c') * od e)) • f a) _) ((Rk.mono_left ((span_singleton_le_iff_mem _ _).2 ?_)).trans (Rk.sup_self ..).le)
    ((Rk_smul_le ..).trans ?_)
  · refine Submodule.mem_sup.2 ⟨_, mem_span_singleton_self _, _, mem, ?_⟩
    rw [(evenEmbedding_apart_oddEmbedding ..).commute.eq, ← smul_smul, show op (B.j (od e)) • f a = f a from ((B.x (ev a.1)).map_smul ..).symm.trans (congrArg (B.x _) fix), lin, ← add_smul]; simp
  · rw [norm_hom, Blur.ModuleRanks.Models.norm_even_mul_odd, mul_comm, ← ENNReal.ofReal_mul (norm_nonneg _)]; gcongr; exact rank

theorem of_close {A'} (h : Close K δ r A A') (m : u ∈ B.L) (fix : op (B.j (od e)) • u = u) :
    ∃ y : F, ‖y‖ ≤ δ ∧ Rk (B.span A u) (B.span A' u ⊔ (B.x (ev y)).range) ≤ .ofReal (‖e‖ * r) :=
  h.2.imp fun y => .imp_right fun l => (B.Rk_span_le (B.even · m) fix ..).trans (by rw [ENNReal.ofReal_mul (norm_nonneg _)]; gcongr)

def Low (Y : Set F) (r : ℝ) : Prop := ∃ k, ∀ (A : Set F) [Fintype A] (Z : Submodule B.Φᵐᵒᵖ (A → B.Φ)) ⦃Λ ρ : ℝ⦄, 0 < Λ → Rk ⊤ Z < .ofReal (Λ * ρ) →
  ∃ u : Fin k → B.L, .ofReal ((B.hull Λ A - ρ) * r) ≤ Rk (⨆ c ∈ Y, ⨆ i, (Z.map (B.comb A (u i))).map (B.x (ev c))) ⊥

def source (e : K) : AddSubgroup B.U := B.L ⊓ AddMonoidHom.eqLocus (DistribSMul.toAddMonoidHom _ (op (B.j (od e)))) (.id _)

theorem exists_flat {ι : Type} (A : ι → Set F) [∀ t, Fintype (A t)] (e : K) (μ : Type) [Fintype μ] [Nonempty μ] (X : μ → μ → B.source e) :
    letI f t := (B.comb (A t)).comp (B.source e).subtype; ∃ M, ∀ t, Fintype.card μ * Rk (f t M).ker ⊥ ≤ Rk (kernel f X t) ⊥ := by
  classical
  choose T count good using fun a b => B.odd (X a b).2.1
  obtain ⟨T₀, -, c₀, lies⟩ := (OpField.lies e).exists_countable
  obtain ⟨E, units, off, keep⟩ : ∃ E : μ → μ → K, Hall.IsUnits E ∧ (∀ a b, Lies (T₀ ∪ ⋃ (a) (b), T a b)ᶜ (E a b)) ∧ ∀ a b, ∀ u ∈ B.L, op (B.j (od (E a b))) • u ∈ B.L :=
    let ⟨_, u, l⟩ := exists_units_off (K := B.k) μ (c₀.union (Set.countable_iUnion fun a => Set.countable_iUnion (count a)))
    ⟨_, u.map B.small.toRingHom, fun a b => (B.small.lies_iff).2 (l a b), fun _ _ _ => B.smul_mem _⟩
  refine ⟨∑ a, ∑ b, ⟨op (B.j (od (E a b))) • (X a b).1, keep _ _ _ (X a b).2.1, ?_⟩, fun t => ?_⟩
  · change op (B.j (od e)) • _ = op (B.j (od (E a b))) • (X a b).1
    rw [smul_smul, ← map_mul, ((off a b).apart lies (Set.disjoint_compl_left_iff_subset.2 Set.subset_union_left)).commute.eq, map_mul, ← smul_smul]
    exact congrArg _ (X a b).2.2
  let g : (μ → A t → B.Φ) →ₗ[B.Φᵐᵒᵖ] μ → A t → B.Φ := .pi fun b => ∑ c, B.j (od (E c b)) • LinearMap.proj c
  have val (φ b) : g φ b = ∑ c, B.j (od (E c b)) • φ c := by simp [g]
  have inv : Function.Involutive g := fun φ => funext fun c => by
    simp only [val, Finset.smul_sum, _root_.smul_smul, ← map_mul, units.mul, apply_ite od, apply_ite B.j, map_zero, ite_smul, zero_smul]
    simp [← Finset.sum_smul, ← map_sum, units.sum]
  refine le_trans (b := Rk ((Submodule.pi .univ fun _ : μ => (_ : (A t → B.Φ) →ₗ[B.Φᵐᵒᵖ] B.U).ker).map g) ⊥)
    (by rw [← Submodule.map_bot g, Rk.map_eq inv.injective, ← Submodule.pi_univ_bot (ι := μ), Rk.pi, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]) (Rk.mono_left ?_)
  rintro _ ⟨φ, m, rfl⟩
  refine (mem_iInf _).2 fun a => ?_
  simp only [LinearMap.mem_ker, rowMap_apply, val, map_sum]
  refine Finset.sum_comm.trans (Finset.sum_eq_zero fun c _ => .trans ?_ ((congrArg (B.x (emb K F (od (E c a)))) (m c trivial)).trans (map_zero _)))
  have key (a' b) : B.x (emb K F (od (E c a))) (B.comb (A t) (op (B.j (od (E a' b))) • (X a' b).1) (φ c)) = B.comb (A t) (X a' b) (B.j (od (E c a * E a' b)) • φ c) := by
    rw [B.x_comb fun _ => by simpa using (evenEmbedding_apart_oddEmbedding ..).commute.symm, map_smul,
      good a' b _ ((off c a).mono (Set.compl_subset_compl.2 fun s m => .inr (Set.mem_iUnion₂_of_mem (i := a') b m))), smul_smul, comb_smul, ← map_mul]
  simp only [map_sum, LinearMap.sum_apply, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply, key, units.mul]
  rw [Finset.sum_eq_single_of_mem (f := fun a' => ∑ b, B.comb (A t) (X a' b) _) a (Finset.mem_univ _) fun _ _ ne => by simp [ne.symm]]; simp

def Fills {N} (P : Mx.Packing e (Fin N)) : Prop := P.Full ∧ ∀ i, ∀ u ∈ B.L, op (B.j (od (P.inj i))) • u ∈ B.L ∧ op (B.j (od (P.proj i))) • u ∈ B.L

variable {B} in
theorem Low.corner {Y N} (h : B.Low Y r) (P : Mx.Packing e (Fin N)) (full : B.Fills P) (pN : 0 < N) : ∀ᶠ k in Filter.atTop, ∀ (A : Set F) [Fintype A]
    (Z : Submodule B.Φᵐᵒᵖ (A → B.Φ)) ⦃Λ ρ : ℝ⦄, 0 < Λ → Rk ⊤ Z < .ofReal (Λ * ρ) → ∃ u : Fin k → B.source e,
      .ofReal ((B.hull (N * Λ) A - ρ) * r) ≤ Rk (⨆ c ∈ Y, ⨆ i, (Z.map (B.comb A (u i))).map (B.x (ev c))) ⊥ := by
  obtain ⟨k, h⟩ := h
  refine (Filter.eventually_ge_atTop (k * N)).mono fun k' le A _ Z Λ ρ p l => ?_
  let π (a) : Module.End B.Φᵐᵒᵖ (A → B.Φ) := DistribSMul.toLinearMap _ _ (B.j (od (P.proj a)))
  obtain ⟨u, big⟩ := h A (⨅ a, Z.comap (π a)) (Λ := N * Λ) (ρ := ρ) (by positivity) <| by
    have this (a) : Rk ⊤ (Z.comap (π a)) ≤ Rk ⊤ Z := by simpa using Rk.comap_le (π a) ⊤ Z
    refine ((Rk.iInf_le_sum ⊤ fun a => Z.comap (π a)).trans (Finset.sum_le_sum fun a _ => this a)).trans_lt ?_
    rw [Fin.sum_const, nsmul_eq_mul, mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact ENNReal.mul_lt_mul_right (by positivity) (by simp) l
  obtain ⟨φ⟩ : Nonempty (Fin k × Fin N ↪ Fin k') := Function.Embedding.nonempty_of_card_le (by simpa)
  let v (p : Fin k × Fin N) : B.source e := ⟨op (B.j (od (P.inj p.2))) • (u p.1).1, (full.2 _ _ (u _).2).1, (B.smul_smul ..).trans (by rw [← map_mul, P.inj_mul]; rfl)⟩
  refine ⟨Function.extend φ v 0, big.trans (Rk.mono_left (iSup₂_mono fun c _ => ?_))⟩
  simp only [← Submodule.map_iSup]
  refine map_mono (iSup_le fun a => map_le_iff_le_comap.2 fun w m => ?_)
  have : B.comb A (u a) w = ∑ b, B.comb A (v (a, b)) (B.j (od (P.proj b)) • w) := by
    simp only [v, comb_smul, _root_.smul_smul, ← map_mul, ← map_sum, ← Finset.sum_smul]; rw [full.1]; simp
  rw [mem_comap, this]
  exact sum_mem fun b _ => mem_iSup_of_mem (φ (a, b)) ⟨π b w, (mem_iInf _).1 m b, by rw [φ.injective.extend_apply]; rfl⟩

theorem exists_independent {ι : Type} [Fintype ι] {n N : ℕ} (P : Mx.Packing e (Fin N)) (full : B.Fills P) {A Y : ι → ℕ → Set F} (fin : ∀ t i, (A t i).Finite)
    {Λ : ι → ℕ → ℝ} {θ η ε : ℝ} (pN : 0 < N) (pos : ∀ t i, 0 < Λ t i) (pε : 0 < ε) (one : 1 ≤ θ) (gap : (2 * θ + 4) * ε ≤ (θ - 1) * η) (long : 1 < η + n * ε)
    (h : ∀ t, ∀ i ≤ n, (∀ c ∈ Y t i, IsScalar c) ∧ Y t i * A t i ⊆ A t (i + 1) ∧ 1 - ε ≤ B.hull (N * Λ t i) (A t i) ∧ B.Low (Y t i) (θ * Λ t (i + 1)) ∧
      ∀ u ∈ B.source e, Rk (B.span (A t i) u) ⊥ ≤ .ofReal ((1 + ε) * Λ t i)) :
    ∃ u ∈ B.source e, ∀ t, .ofReal ((1 - η) * Λ t 0) ≤ Rk (B.span (A t 0) u) ⊥ := by
  have _ (t i) := (fin t i).fintype
  choose scalar sub long' low upper using h
  obtain ⟨k, low⟩ := ((Set.finite_Iic n).eventually_all.2 fun i l => Filter.eventually_all.2 fun t => (low t i l).corner P full pN).exists
  obtain ⟨δ, pδ, small⟩ := ((Set.finite_Iic n).eventually_all.2 fun i _ => Filter.eventually_all.2 fun t => eventually_le_nhds (mul_pos pε (pos t i))).exists_gt
  obtain ⟨M, C, inside, tight⟩ := exists_tight (G := Rk) (f := fun p : ι × Fin (n + 1) => (B.comb (A p.1 p.2)).comp (B.source e).subtype) (fun _ => Rk.ne_top _ _)
    (B.exists_flat (fun p : ι × Fin (n + 1) => A p.1 p.2) e) k (ENNReal.ofReal_pos.2 pδ)
  simp only [Prod.forall, Fin.forall_iff, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply] at inside tight
  refine ⟨M, M.2, fun t => ?_⟩
  obtain ⟨y, le, codim⟩ : ∃ y : ∀ i < n + 1, ℝ, (∀ i l, y i l ≤ 1) ∧ ∀ i l, Rk ⊤ ((C (t, ⟨i, l⟩)).comap (B.comb (A t i) M)) = .ofReal (Λ t i * (1 - y i l)) :=
    ⟨fun i l => 1 - Rk.real ⊤ ((C (t, ⟨i, l⟩)).comap (B.comb (A t i) M)) / Λ t i, fun i l => sub_le_self _ (div_nonneg (Rk.real_nonneg ..) (pos ..).le),
      fun i l => by rw [sub_sub_cancel, mul_div_cancel₀ _ (pos ..).ne', Rk.ofReal_real]⟩
  have step (i a b) : θ * (y i a - 2 * ε) ≤ y (i + 1) b + 3 * ε := by
    have p := pos t i; have p' := pos t (i + 1); have l := le i a
    obtain ⟨u, big⟩ := low i (Nat.le_of_lt_succ a) t (A t i) _ (ρ := 1 - y i a + ε) p
      ((codim i a).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos p (by linarith))).2 (by gcongr; linarith)))
    have near := tight u t i a t (i + 1) b ((B.x <| ev ·) '' Y t i) <| Set.forall_mem_image.2 fun c m => by
      classical
      refine ⟨fun w => ∑ s : A t i, Pi.single ⟨c * s, sub t i (by omega) (Set.mul_mem_mul m s.2)⟩ (w s), fun h w => ?_⟩
      rw [map_sum, comb_apply, map_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [comb_apply, Fintype.sum_eq_single _ fun _ ne => by rw [Pi.single_eq_of_ne ne, op_zero, zero_smul], Pi.single_eq_same, map_smul, x_x, map_mul ev]
    rw [iSup_image] at near
    replace big := big.trans ((Rk.triangle _ (C (t, ⟨i + 1, b⟩)) ⊥).trans (add_le_add near le_rfl))
    have := (Rk.swap (X := (B.comb (A t (i + 1)) M).range) (Y := C (t, ⟨i + 1, b⟩)) bot_le bot_le).trans_le
      (add_le_add (inside t _ b) ((congrArg (Rk · ⊥) (B.range_comb M.1)).trans_le (upper t (i + 1) (by omega) M M.2)))
    rw [Rk.range_left, codim] at this
    replace this := ENNReal.ofReal_add_le.trans ((add_le_add le_rfl big).trans ((add_left_comm ..).trans_le (add_le_add le_rfl this)))
    rw [← ENNReal.ofReal_add pδ.le (by positivity), ← ENNReal.ofReal_add pδ.le (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    grw [← long' t i (by omega)] at this
    exact le_of_mul_le_mul_right (by linarith [small (i + 1) (Nat.le_of_lt_succ b) t]) p'
  have key : y 0 n.succ_pos ≤ η := by
    by_contra! z
    have this (i : ℕ) (l) : η + i * ε ≤ y i l := by
      induction i with
      | zero => simpa using z.le
      | succ i k =>
        have a : i < n + 1 := by omega
        push_cast; linarith [step i a l, k a, mul_nonneg (sub_nonneg.2 one) (show 0 ≤ y i a - η by linarith [k a, show 0 ≤ i * ε by positivity])]
    exact long.not_ge ((this n n.lt_succ_self).trans (le ..))
  rw [← range_comb, Rk.range_left]
  exact le_trans (by have := pos t 0; rw [mul_comm]; gcongr) ((codim 0 n.succ_pos).ge.trans (Rk.anti_right (comap_mono bot_le)))
end Bimodule
end FormsAsCovers.Summit.Robustness.Bridge
