import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.Parabolic

open GaussianFoundations in
theorem RankTwoForms.ValuedField.vol_sup_sup {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] (M N A : K.Mod ι) :
    ValuedField.vol (M ⊔ A) (N ⊔ A) = len M (N ⊔ A) - len N (M ⊔ A) := by
  rw [ValuedField.vol, len_sup_of_le (le_sup_right (a := N)), len_sup_of_le (le_sup_right (a := M))]

namespace SteinbergRankThree.Frobenius.Unif
open Topology

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p}

theorem iwasawa (g : ϖ.group) : ∃ s : ϖ.group, s.1 0 1 = 0 ∧ s.1 0 2 = 0 ∧ ∃ k ∈ ϖ.K, g = s * k := by
  obtain ⟨k, m, c, e⟩ : ∃ k ∈ ϖ.K, ∃ c, ∀ j, g.1.1 0 j = c * k.1.1 0 j := by
    by_cases n : InBall g
    · have o := (norm_nonneg _).trans_lt n.1
      exact ⟨ϖ.point (g.1.1 0 1 / g.1.1 0 0) (g.1.1 0 2 / g.1.1 0 0), by simp [point, special_mem, Fin.forall_fin_succ, div_le_one o, n.1.le, n.2.le],
        g.1.1 0 0, by simp [point, Fin.forall_fin_succ, mul_div_cancel₀ _ (norm_pos_iff.1 o)]⟩
    obtain ⟨o, a, b⟩ | ⟨o, a, b⟩ := of_not_inBall n
    on_goal 1 => refine ⟨ϖ.special !![g.1.1 0 0 / g.1.1 0 1, 1, g.1.1 0 2 / g.1.1 0 1; -1, 0, 0; 0, 0, 1], ?_, g.1.1 0 1, ?_⟩
    on_goal 3 => refine ⟨ϖ.special !![g.1.1 0 0 / g.1.1 0 2, g.1.1 0 1 / g.1.1 0 2, 1; 1, 0, 0; 0, 1, 0], ?_, g.1.1 0 2, ?_⟩
    all_goals simp [special_mem, Fin.forall_fin_succ, div_le_one (norm_pos_iff.2 o), a, b, mul_div_cancel₀ _ o]
  have r j : (g * k⁻¹).1.1 0 j = c * (1 : Matrix (Fin 3) (Fin 3) ℚ_[p]) 0 j := by
    rw [← k.1.mul_inv]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Matrix.mul_apply, e, Finset.mul_sum, mul_assoc]
  exact ⟨g * k⁻¹, (r 1).trans (by simp), (r 2).trans (by simp), k, m, by simp⟩

theorem exists_cosets {O : Subgroup ϖ.group} (o : IsOpen (O : Set ϖ.group)) :
    ∃ R : Finset ϖ.group, (∀ k ∈ R, k ∈ ϖ.K) ∧ ∀ g ∈ ϖ.K, ∃ k ∈ R, ∃ u ∈ O, g = k * u := by
  obtain ⟨R, r, c⟩ := (isCompact_K (ϖ := ϖ)).elim_nhds_subcover (fun k => (k⁻¹ * ·) ⁻¹' O) fun k _ => (o.preimage (continuous_const_mul k⁻¹)).mem_nhds (by simp)
  refine ⟨R, r, fun g m => ?_⟩
  obtain ⟨k, i, u⟩ := Set.mem_iUnion₂.1 (c m)
  exact ⟨k, i, _, u, by simp⟩

theorem IsWeight.sub {v w : ϖ.group → ℝ} (a : IsWeight v) (b : IsWeight w) : IsWeight fun g => v g - w g := by
  obtain ⟨O, o, f⟩ := a.smooth
  obtain ⟨O', o', f'⟩ := b.smooth
  exact ⟨fun s g i j => by rw [a.left s g i j, b.left s g i j, mul_sub], O ⊓ O', o.inter o', fun g k m => by simp only [f g k m.1, f' g k m.2]⟩

end SteinbergRankThree.Frobenius.Unif

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  (η : Valuation 𝒞 x)

theorem modAt_comp {ι : Type} [Finite ι] (g h) (Y : η.L.Mod ι) : η.modAt (g * h) Y = η.modAt g (η.conj h Y) := by simp only [modAt_apply, conj_mul]

theorem embAt_comp {ι : Type} [Finite ι] (g h) (A : 𝓕.Fn.Sub ι) : η.embAt (g * h) A = η.embAt g (𝓕.act (x.pair h)⁻¹ A) := by
  simp only [embAt_apply, map_mul, mul_inv_rev, Action.mul_apply]

variable (x) in
theorem _root_.SteinbergRankThree.Frobenius.Prime.exists_open {n : ℕ} (n0 : n ≠ 0) :
    ∃ O : Subgroup x.unif.group, IsOpen (O : Set x.unif.group) ∧ ∀ g ∈ O, g ∈ x.unif.K ∧ ∃ u ∈ G.level n, (x.pair g)⁻¹ = ofG W u :=
  ⟨x.unif.K ⊓ (level n).comap (x.s.gl.comp x.unif.group.subtype),
    Subgroup.isOpen_of_mem_nhds _ (inter_mem (Unif.isOpen_K.mem_nhds (one_mem _)) (x.eventually_level n0)), fun g ⟨k, l⟩ =>
    ⟨k, _, inv_mem (show x.toG k ∈ G.level n from show (x.toG k).1 ∈ level n by rwa [x.val_toG]), by rw [x.pair_of_mem k, map_inv]⟩⟩

theorem exists_points {n : ℕ} (n0 : n ≠ 0) : ∃ R : Finset x.unif.group, (∀ k ∈ R, k ∈ x.unif.K) ∧ ∀ g, ∃ k ∈ R, ∀ A : 𝓕.Fn.Sub Unit,
    (∀ u ∈ G.level n, 𝓕.act (ofG W u) A = A) → ∀ Y Y',
      gens (η.modAt g Y) (η.modAt g Y' ⊔ sub (η.embAt g A)) = gens (η.modAt k Y) (η.modAt k Y' ⊔ sub (η.embAt k A)) := by
  obtain ⟨O, o, f⟩ := x.exists_open n0
  obtain ⟨R, r, c⟩ := Unif.exists_cosets o
  refine ⟨R, r, fun g => ?_⟩
  obtain ⟨s, a, b, g, m, rfl⟩ := Unif.iwasawa g
  obtain ⟨k, i, u, j, rfl⟩ := c g m
  obtain ⟨m, v, l, e⟩ := f u j
  refine ⟨k, i, fun A h Y Y' => ?_⟩
  simp only [modAt_comp, embAt_comp, ← mul_assoc, η.conj_of_mem m, e, h v l]
  exact η.gens_parabolic a b ..

namespace Metric
variable {η} {X Y : η.Metric} {N : K.Sub Unit} {A : 𝓕.Fn.Sub Unit} {Λ Λ' : η.L.Mod Unit}

theorem isOpen_stabilizer (X : η.Metric) : IsOpen (MulAction.stabilizer x.unif.group X : Set x.unif.group) := by
  obtain ⟨N, A, Λ, h⟩ := X.exists_is
  obtain ⟨n, n0, l⟩ := h.good.level
  obtain ⟨π, -, a⟩ := Sys.exists_perm (𝓕.const N) A
  replace h := h.copy π
  obtain ⟨O, o, f⟩ := x.exists_open n0
  refine Subgroup.isOpen_mono (fun g m => ?_) o
  obtain ⟨k, u, i, e⟩ := f g m
  exact (h.smul_of_mem k).unique (by rwa [e, ← a, l u i _ rfl, a])

theorem IsRepresentedBy₃.comm_mod (h : X.IsRepresentedBy₃ N A Λ) : η.scales.mod Λ ≋ lat (η.incl (η.old N)) := by
  simpa only [Comm, ← η.scales.mod_lat, IsScalingEmbedding.mod_within_iff] using h.comm

theorem IsRepresentedBy₃.freeRk_target (h : X.IsRepresentedBy₃ N A Λ) : freeRk (η.scales.mod Λ ⊔ sub (η.emb A)) = X.rank := by
  rw [freeRk_sup_sub _ _ (by within [h.comm_mod]), IsScalingEmbedding.span_mod, h.span_eq, ← η.emb_const, h.rank_eq, Emb.excess_hom_eq]

theorem IsRepresentedBy₃.weight_eq_vol (h : X.IsRepresentedBy₃ N A Λ) :
    X.weight = ValuedField.vol (lat (η.incl (η.old N)) ⊔ sub (η.emb A)) (η.scales.mod Λ ⊔ sub (η.emb A)) / X.rank := by
  rw [h.weight_eq, expMean, lat_sup_sub, ← η.emb_const, h.rank_eq, Emb.excess_hom_eq]

theorem IsRepresentedBy₃.weight_sub (h : X.IsRepresentedBy₃ N A Λ) (k : Y.IsRepresentedBy₃ N A Λ') :
    Y.weight - X.weight = ValuedField.vol (η.scales.mod Λ ⊔ sub (η.emb A)) (η.scales.mod Λ' ⊔ sub (η.emb A)) / X.rank := by
  have := h.comm_mod; have := k.comm_mod
  rw [h.weight_eq_vol, k.weight_eq_vol, h.rank_eq, k.rank_eq, ← vol_add_vol (lat _ ⊔ _) (η.scales.mod Λ ⊔ sub (η.emb A)) (η.scales.mod Λ' ⊔ _)]; ring

theorem weight_plain (V) : (η.plain V).weight = 0 := by
  obtain ⟨N, A, e⟩ := V.good.exists_rep
  simp [(η.is_plain e).weight_eq_vol]

theorem weight_mul (X Y : η.Metric) : (X * Y).weight = X.weight + Y.weight := by
  have key (X Y : η.Metric) : (X * Y).weight - (X * η.plain Y.base).weight = Y.weight := by
    obtain ⟨N, A, Λ, N', A', Λ', S, -, _, a, l, n', a', l', h, k⟩ := exists_pair X Y
    have n := η.old.on n'
    rw [(h.mul (η.is_plain k.base_eq) S).weight_sub (h.mul k S), k.weight_eq_vol, rank_mul, show (η.plain Y.base).rank = Y.rank by simp [rank]]
    have := η.incl.on n; have := η.emb.on a; have := η.emb.on a'; have := η.scales.lies_mod.2 l; have := η.scales.lies_mod.2 l'; have := k.comm_mod
    simp only [vol_sup_sup, IsScalingEmbedding.mod_mul, IsScalingEmbedding.mod_lat, Hom.map_sup η.emb.toHom]
    rw [len_mul_target _ _ _ _ _, len_mul_target _ _ _ _ _, ← mul_sub, h.freeRk_target, mul_div_mul_left _ _ X.rank_pos.ne']
  have := key (η.plain Y.base) X
  rw [← map_mul, weight_plain, mul_comm] at this
  linarith [key X Y]

theorem weight_one : (1 : η.Metric).weight = 0 := by rw [← η.plain.map_one, weight_plain]

theorem weight_pow (X : η.Metric) (m : ℕ) : (X ^ m).weight = m * X.weight := by
  induction m <;> simp [weight_one, pow_succ, weight_mul, add_mul, *]

theorem isWeight (X : η.Metric) : Unif.IsWeight fun g : x.unif.group => (g • X).weight := by
  refine ⟨fun s g a b => ?_, _, X.isOpen_stabilizer, fun g k (m : k • X = X) => by simp only [mul_smul, m]⟩
  obtain ⟨N, A, Λ, h⟩ := (g • X).exists_is
  rw [mul_smul, (h.smul s).weight_eq_vol, h.weight_eq_vol, rank_smul, ← mul_div_assoc]
  simp only [vol_sup_sup, ← η.scales.mod_lat, ← conj_lat, ← modAt_apply, ← embAt_apply]
  rw [η.len_parabolic a b A h.comm.1 (by simp), η.len_parabolic a b A h.comm.2 (by within [h.comm]), mul_sub]

end Metric

end
end SteinbergRankThree.Frobenius.Valuation
