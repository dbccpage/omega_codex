import Gln.GaussianModel.QuaternionForms.Disc.Comparison.Charts
import Gln.GaussianModel.QuaternionForms.Length.Matrix.Law.Basic

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function Filter MulOpposite
open PowerSeries (X C coeff)
open scoped PowerSeries Pointwise ENNReal

variable {F F' E ι κ : Type} [VField F] [VField F'] [VField E] {φ : ℕ → 𝒪 F} {j : (ℕ → 𝒪 F) →ₗ[(𝒪 F)ᵐᵒᵖ] ι → 𝒪 F}

def Open (N : Submodule (𝒪 F)ᵐᵒᵖ (ℕ → 𝒪 F)) : Prop := ∀ s, ∃ n, tail n ≤ N ⊔ mulϖ s ⊤

theorem Open.le_v (h : Open j.ker) (s : ℝ) : ∀ᶠ n in atTop, ∀ φ ∈ tail n, ∀ i, s ≤ v (j φ i : F) := by
  obtain ⟨n, l⟩ := h s
  refine (eventually_ge_atTop n).mono fun _ p φ t i => ?_
  refine (sup_le (c := (high s).comap (.proj i ∘ₗ j)) (fun _ m => by simp [LinearMap.mem_ker.1 m]) (Submodule.span_le.2 ?_)) (l (tail_anti p t))
  rintro _ ⟨a, m, ψ, -, rfl⟩
  simpa using mul_mem_high (j ψ i) (b := a) (s := s) m

theorem Open.sends (h : Open j.ker) (φ) : Sends (fun n => j (unit n)) φ (j φ) := fun i => tendstoM_of_v fun s => (h.le_v s).mono fun N l => by
  rw [← v_neg, neg_sub]; simpa [← 𝒪.incl_apply] using l _ (sub_mem_tail φ N) i

theorem Sends.unique {row : ℕ → ι → 𝒪 F} {r r'} (h : Sends row φ r) (k : Sends row φ r') : r = r' := funext fun i => 𝒪.ext ((h i).unique (k i))

theorem Sends.factor [Fintype ι] (x : 𝒪 F →ᵣ 𝒪 E) (L : (ι → 𝒪 F) →ₗ[(𝒪 F)ᵐᵒᵖ] κ → 𝒪 F) {row : ℕ → ι → 𝒪 F} {row' : ℕ → κ → 𝒪 F}
    (e : ∀ n, L (row n) = row' n) {φ}
    (h : Sends (fun n i => x (row n i)) φ 0) : Sends (fun n i => x (row' n i)) φ 0 := fun k => by
  obtain ⟨a, rfl⟩ := Mx.exists_lin L
  convert TendstoM.sum (S := .univ) fun i _ => (tendstoM_const (a := (x (a k i) : E))).mul (h i) using 2
  · simp [← e, Matrix.mulVec, dotProduct, ← 𝒪.incl_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc, Finset.sum_comm (s := Finset.univ)]
  · simp

theorem Split.open_pull {m} (S : Split (𝒪 F) m) {I : RIdeal (𝒪 F)⟦X⟧} (h : C S.e ∈ RIdeal.stab I) (k : ∀ s, ∃ n, X ^ n ∈ I ⊔ deep s) :
    Open (S.pull I) := fun s => by
  obtain ⟨n, m⟩ := k (s + 1)
  refine (eventually_all.2 fun i => (S.β i).eventually n).exists.imp fun N l φ t => S.sum_apply φ ▸ sum_mem fun i _ => ?_
  obtain ⟨a, p, b, q, e⟩ := Submodule.mem_sup.1 (RIdeal.mem_of_dvd m (mem_tail_iff_dvd.1 (l i φ t)))
  rw [← ser.symm_apply_eq.2 e, map_add, map_add]
  refine Submodule.add_mem_sup (S.α_mem h (by simpa) i) ?_
  obtain ⟨w, r, -, ψ, -, e⟩ := mem_mulϖ.1 (mem_mulϖ_top_pi_of_lt (x := ser.symm b) (fun _ => mem_deep.1 q _) (lt_add_one s))
  rw [← e, map_smul]; exact smul_mem_mulϖ r trivial

namespace Jets

variable {U : Space F} (J : Jets U)

theorem j_unit (n) : J.j (unit n) = J.row n := (J.sends _).unique fun _ => tendstoM_const.congr <| (eventually_gt_atTop n).mono fun N l => by
  simp [unit_apply, apply_ite 𝒪.val, l]

theorem exists_section : ∃ s : (Fin J.size → 𝒪 F) →ₗ[(𝒪 F)ᵐᵒᵖ] ℕ → 𝒪 F, ∀ φ, J.j (s (J.j φ)) = J.j φ := by
  choose b e using fun i => (Set.ext_iff.1 J.onto (Pi.single i (𝒪.ofConst F (J.proj i)))).2 fun l => by
    obtain rfl | n := eq_or_ne l i; simp [← map_mul, J.idem]; simp [n]
  refine ⟨Mx.lin (.of fun n i => b i n), fun φ => funext fun i => ?_⟩
  rw [Mx.lin_eq_sum]; simpa [e, Pi.single_apply] using J.onto.le (mem_range_self φ) i

theorem eq_zero (h : ∀ N, ∃ ψ ∈ tail N, J.j ψ = J.j φ) : J.j φ = 0 := funext fun i => 𝒪.ext <|
  (tendstoM_const (l := (atTop : Filter ℕ))).unique fun s => tendsto_const_nhds_iff.2 <| by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_) (rks_nonneg ..)
    obtain ⟨m, l⟩ := (J.small s ε p).exists
    obtain ⟨ψ, t, e⟩ := h m
    rw [← e, Pi.zero_apply, 𝒪.coe_zero, sub_zero]
    refine le_of_tendsto' (((J.sends ψ i).comp (tendsto_add_atTop_nat 1)).rks s) fun n => le_trans ?_ (l n).le
    refine le_trans ?_ (sub_zero s ▸ Mx.rks_mul_le_of_right (r := 0) (b := .of fun (l : Finset.Icc m n) (_ : Unit) => (ψ l : F)) (by simp) s _)
    refine le_trans (congrArg _ ?_).le (Mx.rks_entry_le s _ i ())
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_coe_sort _ fun l => (J.row l i * ψ l : F)]
    exact (Finset.sum_subset (by grind) fun l a b => by simp [mem_tail.1 t l (by grind)]).symm

end Jets

theorem exists_jets {U : Space F} {N : Submodule (𝒪 F)ᵐᵒᵖ (ℕ → 𝒪 F)} [IsLat (𝒪 F) ((ℕ → 𝒪 F) ⧸ N)] (o : Open N)
    (h : ∀ g : 𝔖, g • U.sites = U.sites → ∀ φ ∈ N, g • φ ∈ N) (k : ∀ a, a ⫫ U.sites → ∀ φ ∈ N, U.on a φ ∈ N) : ∃ J : Jets U, J.ker = N := by
  set r := Rk (⊤ : Submodule (𝒪 F)ᵐᵒᵖ ((ℕ → 𝒪 F) ⧸ N)) ⊥
  obtain ⟨n, l⟩ := exists_nat_gt r.toReal
  have z := r.toReal_nonneg.trans_lt l
  obtain ⟨p, i, e⟩ := exists_idempotent (R := Const F) (r := r.toReal / n) (by positivity) ((div_le_one z).2 l.le)
  let M : Submodule (𝒪 F)ᵐᵒᵖ (Fin n → 𝒪 F) := .pi univ fun _ => img (𝒪.ofConst F p)
  have : IsLat (𝒪 F) M := .of_fg (Submodule.fg_pi fun _ => Submodule.fg_span_singleton _)
  obtain ⟨f⟩ := IsLat.nonempty_equiv (A := 𝒪 F) (M := (ℕ → 𝒪 F) ⧸ N) (N := M) <| by
    rw [Gauge.top_bot_subtype, ← Submodule.pi_univ_bot, Gauge.pi]
    trans .ofReal (n * ‖p‖)
    · rw [e, mul_div_cancel₀ _ z.ne', ENNReal.ofReal_toReal (Rk_ne_top Module.Finite.fg_top _)]
    · simp
  let j := M.subtype ∘ₗ f.toLinearMap ∘ₗ N.mkQ
  have K : j.ker = N := by ext; simp [j]
  rw [← K] at o h k
  refine ⟨⟨n, fun _ => p, fun _ => i, fun n => j (unit n), fun s ε p => (o.le_v (s + 1)).mono fun m h n => ?_, j, o.sends, ?_, h _, k _⟩, congr($K)⟩
  · exact (Mx.rks_eq_zero (lt_of_lt_of_le (mod_cast lt_add_one s) (Mx.le_v.2 fun i l => h _ (unit_mem (Finset.mem_Icc.1 l.2).1) i))).trans_lt p
  · rw [← LinearMap.coe_range, show j.range = M by simp [j, LinearMap.range_comp]]
    ext; simp [M, mem_img_idem (a := 𝒪.ofConst F p) (by rw [← map_mul, i])]

namespace Split

variable {R : Type} [Ring R] [Fintype κ] {m : ℕ} (S : Split R m) {I : RIdeal R⟦X⟧} {p : κ → R} {b : κ → R⟦X⟧} (B : IsBasisMod C I p b)

def rem : (ℕ → R) →ₗ[Rᵐᵒᵖ] Fin m × κ → R :=
  ⟨⟨fun φ i => B.rem (ser (S.β i.1 φ)) i.2, fun _ _ => funext fun i => by rw [map_add, map_add, map_add]; rfl⟩,
    fun _ _ => funext fun i => by dsimp only; rw [map_smul, ser_smul, B.rem_mul]; rfl⟩

theorem ker_rem : (S.rem B).ker = S.pull I := by
  ext; simp only [mem_pull, ← B.rem_eq_zero, LinearMap.mem_ker, funext_iff, Prod.forall]; rfl

theorem exists_section (h : C S.e ∈ RIdeal.stab I) : ∃ s : (Fin m × κ → R) →ₗ[Rᵐᵒᵖ] ℕ → R, ∀ φ, φ - s (S.rem B φ) ∈ S.pull I := by
  refine ⟨Mx.lin (.of fun n i => S.α i.1 (ser.symm (b i.2)) n), fun φ => ?_⟩
  rw [Mx.lin_eq_sum, Fintype.sum_prod_type]
  simpa [S.sum_apply] using sum_mem (t := .univ) fun i _ =>
    S.α_mem (φ := S.β i φ - ∑ l, op (S.rem B φ (i, l)) • ser.symm (b l)) h (by simpa [rem] using B.sub_rem (ser (S.β i φ))) i

end Split

section
variable {R : Type} [NRing R] [HasRank R] [Bezout R] [Fintype κ] {I : RIdeal R⟦X⟧} {p : κ → R} {b : κ → R⟦X⟧}

theorem Split.isLat {m} (S : Split R m) (B : IsBasisMod C I p b) (h : C S.e ∈ RIdeal.stab I) : IsLat R ((ℕ → R) ⧸ S.pull I) := by
  obtain ⟨s, e⟩ := S.exists_section B h
  have := Module.Finite.of_surjective ((S.pull I).mkQ ∘ₗ s)
    ((Submodule.mkQ_surjective _).forall.2 fun φ => ⟨_, ((Submodule.Quotient.eq _).2 (e φ)).symm⟩)
  exact Saturated.isLat (S.ker_rem B ▸ saturated_bot_pi.comap _)

theorem isLat_vecs (B : IsBasisMod C I p b) : IsLat R ((ℕ → R) ⧸ vecs I) := by
  have := Split.isLat (m := 1) ⟨1, 1, 1, by simp, by simp⟩ B (by simp)
  rwa [show Split.pull _ I = vecs I by ext; simp [Split.mem_pull]] at this

end

variable [VComplete F] [VComplete F'] [VComplete E] {T : SeriesSpace F} {U : Space F'} {c : Const F →ᵣ 𝒪 F'} {y : Point c} {K : RIdeal (𝒪 F)⟦X⟧}
  {e : Const F →ᵣ 𝒪 E} {x : Point e}

omit [VComplete E] in
theorem Split.open_at {m} (S : Split (Const F) m) (a : S.e ⫫ T.frame) (h : T.IsKernel K) (k : ∀ s, ∃ n, X ^ n ∈ K ⊔ deep s) (d : x.depth ≠ 0) :
    Open ((S.map e.toRingHom).pull (K.push x.hom.series)) := open_pull _ (C_mem_stab h _ (e.apart a)) fun s => by
  obtain ⟨t, -, p, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 d)
  rw [ENNReal.ofReal_pos] at p
  obtain ⟨n, m⟩ := k (s / t)
  obtain ⟨a, q, b, r, f⟩ := Submodule.mem_sup.1 m
  refine ⟨n, Submodule.mem_sup.2 ⟨_, RIdeal.mem_push _ q, x.hom.series b, mem_deep.2 fun i => ?_, by simp [← map_add, f]⟩⟩
  exact mul_div_cancel₀ s p.ne' ▸ x.hom.le_v_depth l.le p.le (mem_deep.1 r i)

theorem Chart.kerAt_eq (Γ : Chart T U y) (d : y.depth ≠ 0) (h : T.IsKernel K) (k : ∀ s, ∃ n, X ^ n ∈ K ⊔ deep s) {J : Jets U} (j : J.ker = Γ.ker K)
    {e' : Const F' →ᵣ 𝒪 E} {x' : Point e'} (f : ∀ a, x' (y a) = x a) (d' : x.depth ≠ 0) :
    J.kerAt x' = (Γ.S.map e.toRingHom).pull (K.push x.hom.series) := by
  obtain ⟨g, m, p, b, -, rfl, -, D⟩ := h.exists_division
  have B := RIdeal.push_img y.hom.series (a := g) ▸ (D _ _ y d).1
  have B' := RIdeal.push_img x.hom.series (a := g) ▸ (D _ _ x d').1
  have fc a : x' (c a) = e a := by simpa using f (𝒪.ofConst F a)
  have o := (Split.ker_rem _ B' ▸ Γ.S.open_at Γ.apart h k d').sends
  have r n : (Γ.S.map e.toRingHom).rem B' (unit n) = fun i => x' ((Γ.S.map c.toRingHom).rem B (unit n) i) := funext fun i => by
    refine Eq.trans (congrFun (congrArg B'.rem ?_) _) (B.rem_map B' x'.hom.toRingHom x'.hom.series.toRingHom (by simp) (fun a m => ?_) (by simp [fc]) ?_ _ _)
    · ext n : 1; simp [Row.map_unit, fc]
    · rw [RIdeal.push_img, mem_img] at m ⊢
      convert map_dvd x'.hom.series m; ext n : 1; simp [f]
    · intro i; ext n : 1; simp [fc]
  replace j φ : J.j φ = 0 ↔ (Γ.S.map c.toRingHom).rem B φ = 0 := (Set.ext_iff.1 j φ).trans (SetLike.ext_iff.1 (Split.ker_rem _ B) φ).symm
  ext φ
  rw [← Split.ker_rem _ B']
  simp only [r] at o
  refine ⟨fun m => (o φ).unique ?_, fun m => ?_⟩
  · obtain ⟨s, t⟩ := J.exists_section
    refine Sends.factor x'.hom ((Γ.S.map c.toRingHom).rem B ∘ₗ s) (fun n => ?_) m
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, ← j, ← J.j_unit, map_sub, t, sub_self]
  · obtain ⟨s, t⟩ := Split.exists_section (Γ.S.map c.toRingHom) B (C_mem_stab h _ (c.apart Γ.apart))
    refine Sends.factor x'.hom (J.j ∘ₗ s) (fun n => ?_) (LinearMap.mem_ker.1 m ▸ o φ)
    rw [LinearMap.comp_apply, ← J.j_unit, eq_comm, ← sub_eq_zero, ← map_sub, j, ← LinearMap.mem_ker, Split.ker_rem]; exact t _

end QuaternionForms.DiscComparison
