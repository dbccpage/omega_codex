import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Flanders
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.ApproximateSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.SectionRanks

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Submodule RamanujanBound
open scoped ENNReal

namespace Free
variable {K F ι : Type} [OpField K] [OpField F] [Consts K F] [Fintype ι]

theorem saturated_ideal (y : F) : Saturated (ideal K y) := fun Z e z m => by
  obtain ⟨w, reg⟩ := OpField.regular y
  refine ⟨w * z, sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_gt fun ε p => ?_))⟩
  obtain ⟨a, l, x, k⟩ := exists_of_Rk_lt (((Rk.mono_left ((span_singleton_le_iff_mem ..).2 m)).trans e.le).trans_lt (ENNReal.ofReal_pos.2 p))
  have : (1 - y * w) * (z - z * emb K F a) = 0 := (congrArg _ k).trans (by rw [← mul_assoc, one_sub_mul, reg, sub_self, zero_mul])
  rw [mul_sub, sub_eq_zero] at this
  grw [← mul_assoc, ← one_sub_mul, this, rank_mul_le_right, rank_mul_le_right, OpHom.rank_map]; exact l

theorem mem_span_ev {s : ι → F} {y : F} {x : ι → K} (h : ev y ∣ comb (ev <| s ·) x) : x ∈ span Kᵐᵒᵖ ((fun c j => ev (c j)) '' {c : ι → K | y ∣ comb s c}) := by
  obtain ⟨t, e⟩ := saturated_iff_fg.1 ((saturated_ideal (K := K) y).comap (comb s))
  obtain ⟨T, c, l⟩ := exists_lies (s, y, fun c : t => c.1)
  obtain ⟨g, k⟩ := Site.exists_extend c TestsBoundedBy.even.injective.injOn
  simp only [lies_prod] at l
  have a (j) : ev (s j) = g • s j := move_eq _ (l.1.apply j) k
  have b : ev y = g • y := move_eq _ l.2.1 k
  have m : g⁻¹ • x ∈ span Kᵐᵒᵖ (t : Set (ι → K)) := e.ge (by simpa [a, b, Finset.smul_sum] using map_dvd (MulSemiringAction.toRingHom 𝔖 F g⁻¹) h)
  refine smul_inv_smul g x ▸ span_mono ?_ (map_mem_span (MulSemiringAction.toRingHom 𝔖 K g) (DistribSMul.toAddMonoidHom (ι → K) g) (fun _ _ => funext fun _ => smul_mul' ..) m)
  rintro _ ⟨c, m, rfl⟩
  exact ⟨c, e.le (subset_span m), funext fun j => move_eq _ ((l.2.2.apply ⟨c, m⟩).apply j) k⟩

theorem Rk_iSup_le {α M : Type} [AddCommGroup M] [Module Kᵐᵒᵖ M] {V : α → Submodule Kᵐᵒᵖ M} {r} (h : ∀ t : Finset α, Rk (⨆ a : t, V a) ⊥ ≤ r) : Rk (⨆ a, V a) ⊥ ≤ r := by
  rw [iSup_eq_iSup_finset, Rk.iSup_left (X := fun t : Finset α => ⨆ a ∈ t, V a) (Monotone.directed_le fun _ _ l => biSup_mono fun _ m => Finset.mem_of_subset l m)]
  exact iSup_le fun t => by rw [iSup_subtype']; exact h t

end Free

namespace Model.Over
variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} (M : Y.Mod H) {a b h : Deg H} {s t : Y.Ring} {ε : ℝ}

structure IsSteady (h : Deg H) : Prop where
  plain : IsPlain M
  kernels (a : Deg H) : ∀ ε > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, Kernels M a (δ • (convex P).polar H) ε
  dim : Tendsto (fun δ : ℝ => dim M (h + δ • (convex P).polar H)) (𝓝[>] 0) (𝓝 (dim M h))

def shared (h b : Deg H) (y : Y.Fn) : Submodule Y.Cᵐᵒᵖ (M.obj b) := ⨆ s : {s // s ∈ Y.all.sec ↑(b - h) ∧ y ∣ Y.fn s}, (mul M h b s).hom.range

def IsOdd (ξ : M.obj h) : Prop := ∀ c, mul M h h (Y.const c) ξ = MulOpposite.op (ev (UltraPower.mk late c)) • ξ

def graph (ξ : M.obj h) (b : Deg H) : Submodule Y.Cᵐᵒᵖ (Y.Fn × M.obj b) := span _ (.range fun s : Y.all.sec ↑(b - h) => (ev (Y.fn s), mul M h b s ξ))

variable {M}

theorem mul_add_hom (m : s ∈ Y.all.sec ↑(b - a)) (n : t ∈ Y.all.sec ↑(b - a)) : (mul M a b (s + t)).hom = (mul M a b s).hom + (mul M a b t).hom := by
  rw [mul, Tests.Filtration.of_add m n, map_add]; rfl

theorem exists_commuting {ι : Type} [Finite ι] (τ : Y.Ring) (s : ι → Y.Ring) : ∃ θ : (ℕ → UltraPower Y.K late)ˣ, ∀ j, Commute (Y.const θ * τ * Y.const ↑θ⁻¹) (s j) := by
  obtain ⟨g, ap⟩ := exists_apart_copy τ s
  choose θ u _ e using fun n => Serves.out (K := UltraPower Y.K late) g ∅ (fun _ => τ n) Set.countable_empty nofun
  obtain ⟨θ, rfl⟩ := Pi.isUnit_iff.2 u
  refine ⟨θ, fun j => ?_⟩
  rw [show Y.const θ * τ = g • τ * Y.const θ from funext (e · 0), mul_assoc, ← map_mul, θ.mul_inv, map_one, mul_one]
  exact funext fun n => (((ap.symm.apply j).apply n).symm.apply n).commute

theorem range_le_ker {c : Deg H} (m : s ∈ Y.all.sec ↑(b - a)) (n : t ∈ Y.all.sec ↑(c - b)) (e : t * s = 0) : (mul M a b s).hom.range ≤ (mul M b c t).hom.ker := by
  rintro _ ⟨v, rfl⟩
  have := mul_add_hom (M := M) (a := a) (b := c) (zero_mem _) (zero_mem _)
  rw [add_zero, left_eq_add, ← e] at this
  exact (mul_mul m n v).trans congr($this v)

theorem mem_step {u : Deg H} (m : s ∈ Y.all.sec u) (a : Deg H) : s ∈ Y.all.sec ↑(a + u - a) := by rwa [add_sub_cancel_left]

theorem mem_shift (m : s ∈ Y.all.sec ↑(b - h)) (u : Deg H) : s ∈ Y.all.sec ↑(b + u - (h + u)) := by rwa [add_sub_add_right_eq_sub]

theorem exists_generic {ι : Type} [Fintype ι] {s : ι → Y.Ring} {y} (m : ∀ j, s j ∈ Y.all.sec ↑(b - h) ∧ y ∣ Y.fn (s j)) {u : Deg H} (fin : elen (M.obj (h + u)) ≠ ∞) (p : 0 < ε) :
    ∃ β ∈ Y.all.sec ↑(b - h), y ∣ Y.fn β ∧ ∀ τ ∈ Y.all.sec u, β * τ = 0 → ∃ σ ∈ Y.all.sec u, ‖Y.fn σ‖ = ‖Y.fn τ‖ ∧
      Rk ((⨆ j, (mul M h b (s j)).hom.range).map (mul M b (b + u) σ).hom) (mul M (h + u) (b + u) β).hom.range ≤ .ofReal ε := by
  let G := Y.all.sec ↑(b - h) ⊓ (ideal Y.C y).toAddSubgroup.comap (Y.fn : Y.Ring →+ Y.Fn)
  obtain ⟨ρ, q, few⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := Fintype.card ι) (by simp) (ENNReal.ofReal_pos.2 p).ne'
  obtain ⟨β, best⟩ := Free.exists_greatest (C := Y.C) (G := G) fin
    (.mk' (fun s : G => (mul M (h + u) (b + u) s.1).hom) fun s t => mul_add_hom (mem_shift s.2.1 u) (mem_shift t.2.1 u)) (ε := ρ) (mod_cast q.ne')
  simp only [AddMonoidHom.mk'_apply] at best
  refine ⟨β, β.2.1, β.2.2, fun τ mτ zero => ?_⟩
  obtain ⟨θ, comm⟩ := exists_commuting τ s
  have m₁ : τ * Y.const ↑θ⁻¹ ∈ Y.all.sec u := by simpa only [add_zero] using Y.all.mul mτ (Y.const_mem_sec ↑θ⁻¹)
  have m₂ : Y.const θ * τ * Y.const ↑θ⁻¹ ∈ Y.all.sec u := by simpa only [zero_add, mul_assoc] using Y.all.mul (Y.const_mem_sec θ) m₁
  refine ⟨_, m₂, by rw [map_mul, map_mul, rank_mul_unit ((θ⁻¹.isUnit.map Y.const).map Y.fn), rank_unit_mul ((θ.isUnit.map Y.const).map Y.fn)], ?_⟩
  rw [Submodule.map_iSup]
  refine (Rk.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ≥0∞) fun j _ => ?_).trans ((nsmul_eq_mul' ..).trans_le few.le))
  have m₃ : s j * Y.const θ ∈ Y.all.sec ↑(b - h) := Y.all.mul_mem_sub (const_mem_sub _ h) (m j).1
  refine (Rk.mono_left ?_).trans (best ⟨_, m₃, (m j).2.trans (map_dvd Y.fn (dvd_mul_right (s j) (Y.const θ)))⟩)
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  refine ⟨_, range_le_ker (mem_step m₁ h) (mem_shift β.2.1 u) (by rw [← mul_assoc, zero, zero_mul]) ⟨v, rfl⟩,
    (mul_mul (mem_step m₁ h) (mem_shift m₃ u) v).trans (.trans ?_ (mul_mul (m j).1 (mem_step m₂ b) v).symm)⟩
  rw [(comm j).eq]; simp only [mul_assoc]

theorem Rk_shared_le {ι : Type} [Fintype ι] {s : ι → Y.Ring} {y} (m : ∀ j, s j ∈ Y.all.sec ↑(b - h) ∧ y ∣ Y.fn (s j)) {u : Deg H} (k : IsPlain M) (c : IsConvex u.1)
    (p : 0 < ε) (kh : Kernels M h u ε) (kb : Kernels M b u ε) (ann : ∀ β ∈ Y.all.sec ↑(b - h), ‖Y.fn β‖ ≤ ‖y‖ → ∃ τ ∈ Y.all.sec u, 1 - ε ≤ ‖Y.fn τ‖ ∧ β * τ = 0) :
    (Rk (⨆ j, (mul M h b (s j)).hom.range) ⊥).toReal ≤ Model.dim M (h + u) - Model.dim M h + (Model.dim M h + Model.dim M b + 3) * ε := by
  have fin a := (k.isOver a).finite
  have := k.space
  obtain ⟨β, mβ, ⟨_, dvd⟩, best⟩ := exists_generic m (fin (h + u)) p
  obtain ⟨τ, mτ, large, zero⟩ := ann β mβ (by rw [dvd]; exact rank_mul_le_left ..)
  obtain ⟨σ, mσ, same, few⟩ := best τ mτ zero
  generalize ⨆ j, (mul M h b (s j)).hom.range = Z at few ⊢
  have e₁ := Rk.real_map_add_ker (mul M b (b + u) σ).hom Z (Rk.ne_top _ _)
  have e₂ := Rk.real_triangle (Z.map (mul M b (b + u) σ).hom) (mul M (h + u) (b + u) β).hom.range ⊥ (Rk.ne_top _ _) (Rk.ne_top _ _)
  have e₃ := Rk.real_mono' (inf_le_right (a := Z) (b := (mul M b (b + u) σ).hom.ker)) (le_refl ⊥)
  have e₄ := Rk.real_mono' (le_refl ⊤) (range_le_ker (M := M) (mem_step mτ h) (mem_shift mβ u) zero)
  have e₅ := kb.le (k.isOver b) c mσ
  simp only [Gauge.real] at e₁ e₂ e₃ e₄
  rw [ker_eq (fin _)] at e₃
  rw [coker_eq (fin _), ← Rk.map_bot, Submodule.map_top] at e₄
  rw [same] at e₅
  linarith [kh.le (k.isOver h) c mτ, ENNReal.toReal_le_of_le_ofReal p.le few, mul_le_mul_of_nonneg_left large (dim_nonneg (M := M) (a := h)),
    mul_le_mul_of_nonneg_left large (dim_nonneg (M := M) (a := b))]

theorem IsSteady.exists_shared (k : IsSteady M h) (big : X.IsBig H) (b) (p : 0 < ε) : ∃ η > 0, ∀ y, ‖y‖ ≤ η → Rk (shared M h b y) ⊥ ≤ .ofReal ε := by
  classical
  obtain ⟨e, z, small⟩ := exists_pos_mul_lt p (Model.dim M h + Model.dim M b + 4)
  obtain ⟨δ, kh, kb, grow, pos : 0 < δ⟩ := ((k.kernels h e z).and ((k.kernels b e z).and ((k.dim.eventually_le_const (lt_add_of_pos_right _ z)).and eventually_mem_nhdsWithin))).exists
  obtain ⟨D, c, le⟩ := exists_convex_ge (b - h)
  obtain ⟨η, q, ann⟩ := exists_annihilator (Y := Y) c (big.smul pos).convex (big.smul pos).pos z
  have := k.plain.space b
  refine ⟨η, q, fun y l => ?_⟩
  refine Free.Rk_iSup_le fun t => ?_
  rw [ENNReal.le_ofReal_iff_toReal_le (Rk.ne_top _ _) p.le]
  have := Rk_shared_le (s := fun s : t => s.1.1) (y := y) (u := δ • (convex P).polar H) (·.1.2) k.plain (big.smul pos).convex z kh kb fun β m k => ann β (Y.sec_le le m) (k.trans l)
  linarith

theorem IsOdd.exists_comb {ι : Type} [Fintype ι] {s : ι → Y.Ring} (m : ∀ j, s j ∈ Y.all.sec ↑(b - h)) (c : ι → Y.C) : ∃ t ∈ Y.all.sec ↑(b - h),
    Y.fn t = Free.comb (Y.fn <| s ·) c ∧ ∀ ξ, IsOdd M ξ → mul M h b t ξ = Free.comb (fun j => mul M h b (s j) ξ) (ev <| c ·) := by
  obtain ⟨a, rfl⟩ := (UltraPower.mk_surjective late).comp_left c
  have k j := Y.all.mul_mem_sub (const_mem_sub (a j) h) (m j)
  refine ⟨∑ j, s j * Y.const (a j), sum_mem fun j _ => k j, by simp only [map_sum, map_mul, fn_const]; rfl, fun ξ o => ?_⟩
  rw [mul, Tests.Filtration.of_sum fun j _ => k j, map_sum]
  change ModuleCat.Hom.hom _ ξ = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => (mul_mul (const_mem_sub ..) (m j) ξ).symm.trans ((congrArg _ (o _)).trans (map_smul ..))

theorem IsOdd.mem_shared {ξ : M.obj h} (o : IsOdd M ξ) {x y} (m : x ∈ graph M ξ b) (e : ev y ∣ x.1) : x.2 ∈ shared M h b y := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 m
  rw [Finsupp.sum, ← Finset.sum_coe_sort] at e ⊢
  rw [Prod.fst_sum] at e
  rw [Prod.snd_sum]
  refine (span_le (p := (shared M h b y).comap (Free.comb fun s : c.support => mul M h b s.1 ξ))).2 ?_ (Free.mem_span_ev (s := fun s : c.support => Y.fn s.1) (x := fun s => (c s).unop) e)
  rintro _ ⟨a, k, rfl⟩
  obtain ⟨t, m, e, f⟩ := IsOdd.exists_comb (M := M) (fun s : c.support => s.1.2) a
  exact mem_iSup_of_mem ⟨t, m, e ▸ k⟩ ⟨ξ, f ξ o⟩

theorem IsPlain.exists_odd (k : IsPlain M) (h) : ∃ (n : ℕ) (g : Fin n → M.obj h), (∀ j, IsOdd M (g j)) ∧ span Y.Cᵐᵒᵖ (.range g) = ⊤ := by
  have := k.space h
  obtain ⟨n, f, o⟩ := k.isOver h
  obtain ⟨E, lies, shows⟩ := IsEven.exists_odd (ρ := fun c v => mul M h h (Y.const c) v) o (UltraPower.mk_surjective late)
  have inj := LinearMap.ker_eq_bot.1 (le_bot_iff.1 (QuaternionForms.saturated_bot o.1))
  have this (j) : (E · j) ∈ f.range := saturated_iff_fg.2 (fg_range f) shows.dense ⟨Pi.single j 1, by simp; rfl⟩
  choose g e using this
  refine ⟨n, g, fun j c => inj ?_, top_unique fun v _ => (Free.range_comb g).le ⟨f v, inj (.trans ?_ (shows.fix v))⟩⟩
  · rw [o.2, map_smul, e]; exact funext fun i => ((lies_ev _).apart ((lies.apply i).apply j) disjoint_halves).commute
  · ext; simp [e, Matrix.mulVec, dotProduct]

theorem IsPlain.exists_generator (k : IsPlain M) {v : Deg H} (c : IsConvex v.1) {ι : Type} [Fintype ι] {s : ι → Y.Ring} (m : ∀ j, s j ∈ Y.all.sec v) {n : ℕ} (z : 0 < n)
    {ω ρ Λ : ℝ} (thin : Kernels M h v ω) (pos : 0 < Λ) (l : n * Model.dim M (h + v) < Λ * ρ) (p : 0 < ε) :
    ∃ ξ : M.obj h, IsOdd M ξ ∧ MulOpposite.op (od (corner Y.C n)) • ξ = ξ ∧
      Model.dim M h * (excess Y.C Λ (.range (Y.fn <| s ·)) ∅ - ρ) ≤ (Rk (span Y.Cᵐᵒᵖ (.range fun j => mul M h (h + v) (s j) ξ)) ⊥).toReal + ω + ε := by
  obtain ⟨N, g, odd, gen⟩ := k.exists_odd h
  obtain ⟨_, f, null, -⟩ := k.isOver (h + v)
  have same {α : Type} (w : α → M.obj (h + v)) : Rk (span Y.Cᵐᵒᵖ (.range (f <| w ·))) ⊥ = Rk (span Y.Cᵐᵒᵖ (.range w)) ⊥ := by
    rw [Set.range_comp', span_image, Rk.map_bot, le_bot_iff.1 (have := k.space (h + v); QuaternionForms.saturated_bot null)]
  have lin {α : Type} [Fintype α] (w : α → M.obj (h + v)) (x : α → Y.C) : Free.comb (f <| w ·) x = f (Free.comb w x) := by simp
  replace m j : s j ∈ Y.all.sec ↑(h + v - h) := by rw [add_sub_cancel_left]; exact m j
  have fin := Rk_row_ne_top (k.isOver (h + v)).finite
  obtain ⟨y, x, rank, le⟩ := Free.exists_generator (Y.fn <| s ·) (fun a j => f (mul M h (h + v) (s a) (g j))) z (r := ρ) pos (ENNReal.ofReal_pos.2 p).ne' (V := f.range)
    (fun _ _ => ⟨_, rfl⟩) <| by
      grw [Rk.range_left, Rk.anti_right bot_le, ← ENNReal.ofReal_toReal (fin ⊤ ⊥), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 l
  obtain ⟨t, mt, e, act⟩ := IsOdd.exists_comb (M := M) m x
  refine ⟨Free.comb g fun j => od (y j * corner Y.C n), fun c => ?_, ?_, ?_⟩
  · simp only [Free.comb_apply, map_sum, map_smul, odd _ c, Finset.smul_sum, smul_smul, (commute_evenEmbedding_oddEmbedding ..).op.eq]
  · simp only [Free.comb_apply, Finset.smul_sum, smul_smul, ← MulOpposite.op_mul, ← map_mul, mul_assoc, corner_spec.1]
  simp only [lin, same, ← act _ (odd _)] at le
  rw [Set.range_comp' (mul M h (h + v) t).hom, span_image, gen, Submodule.map_top] at le
  replace le := ENNReal.toReal_le_add le (fin _ _) (by simp)
  have := thin.le (k.isOver h) c (add_sub_cancel_left h v ▸ mt)
  rw [ENNReal.toReal_ofReal p.le] at le
  grw [rank, add_sub_cancel_left ρ, ← e, this, reach, le, add_right_comm]
  exacts [by simp only [Free.comb_apply, map_sum, map_smul, le_rfl], dim_nonneg]

end Model.Over
end FormsAsCovers.Summit
