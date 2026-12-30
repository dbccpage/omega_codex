import Gln.GaussianModel.SteinbergForms.Local.ChartExhaustion

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Matrix
open Kummer (box IsChart)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf hiding Tame
open SteinbergForms.Leaf.Roots
open scoped NNReal
variable [SteinbergRankThree.Datum] {n : ℕ} {S ι : Type} {𝒰 : Ultrafilter S}

theorem finite_null {R : Type} [CommRing R] [Algebra ℚ_[ℓ] R] {v : S → Valuation R ℝ≥0} (b : ∀ c : ℚ_[ℓ], ∃ B, ∀ᶠ s in 𝒰, v s (algebraMap _ _ c) ≤ B)
    {M : S → Matrix (Fin n) (Fin n) R} {i k} (z : ¬Null 𝒰 fun s => v s (M s i k)) (B : ∃ B, ∀ᶠ s in 𝒰, v s (M s i k) ≤ B)
    (h : ∀ j : ℕ, ∀ᶠ s in 𝒰, v s (form (M s) j) * v s (M s i k) = v s (∑ a, M s i a * j ^ a.1) * v s (∑ a, M s a k * j ^ a.1)) :
    {j | Null 𝒰 fun s => v s (form (M s) j)}.Finite := by
  have P (w : S → Fin n → R) (i) (z : ¬Null 𝒰 fun s => v s (w s i)) : {j : ℕ | Null 𝒰 fun s => v s (∑ a, w s a * j ^ a.1)}.Finite := by_contra fun (I : Set.Infinite _) => by
    let f := (Fin.valEmbedding (n := n)).trans I.natEmbedding
    let V := vandermonde fun a => ((f a).1 : ℚ_[ℓ])
    have E := V.nonsing_inv_mul (det_vandermonde_ne_zero_iff.2 (Nat.cast_injective.comp (Subtype.val_injective.comp f.injective))).isUnit
    refine z ((Null.sum (v := v) (t := .univ) (f := fun j s => (∑ a, w s a * (f j).1 ^ a.1) * algebraMap _ _ (V⁻¹ i j))
      fun j => by simpa only [map_mul] using Null.mul (f j).2 (b _)).mono fun s => (congrArg _ ?_).le)
    have := congr(((algebraMap ℚ_[ℓ] R).mapMatrix $E *ᵥ w s) i)
    rw [map_one, one_mulVec, map_mul, ← mulVec_mulVec] at this
    rw [← this]; simp [mulVec, dotProduct, V, mul_comm]
  exact ((P (M · i) k z).union (P (M · · k) i z)).subset fun j (N : Null _ _) => or_iff_not_imp_left.2 (Null.cancel ((N.mul B).mono' ((h j).mono fun _ => ge_of_eq)))

variable [NeZero n] {Y : Set (Shtuka Cl n)} {𝒰 : Ultrafilter (Shtuka Cl n)}

namespace Tame
variable (h : Tame Y)
include h

theorem exists_box : ∃ a, Y ⊆ box n a := by
  obtain ⟨R, l, b⟩ := h.bdd
  obtain ⟨δ, p, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((tendsto_value Cl 1).eventually_le_const (pow_pos inv_p_pos 2))
  exact (eventually_smul_le Cl l p).exists.imp fun a k z m i j => by simpa using H (mem_closedBall_zero_iff.2 (k _ ((entry_le z i j).trans (b z m))))

theorem base_off : Off Y (·.base) :=
  let ⟨a, l⟩ := h.exists_box; ⟨(Shtuka.family_base (IsChart.base (n := n) (a := a)).family).bdd.imp fun _ => .imp_right fun k z m => k z (l m), h.off⟩

theorem exists_adjugate : ∃ ε > (0 : ℝ), ∀ z ∈ Y, ∃ i k, ε ≤ z.base.leg (z.mat.adjugate i k) := by
  have u := norm_pos_iff.2 (unity_ne_zero (K := Cl))
  obtain ⟨⟨δ, p, A⟩, c, q, B, L⟩ := And.intro h.base_off.apart h.base_off.leg_unity
  obtain ⟨e, e0, N⟩ := Shtuka.norm_base_sub_le Cl n (unity : Roots Cl).norm_lt_one
  obtain ⟨ε, o, I⟩ := h.isolated (unity : Roots ℂ_[ℓ]).norm_lt_one (lt_min u (Real.rpow_pos_of_pos p e⁻¹))
  refine ⟨ε / max B 1, by positivity, fun z m => ?_⟩
  by_contra! H
  choose v V using fun k => I z m (Pi.single k unity) (Pi.norm_single ..).le ⟨by simp [wedge, Pi.single_apply, apply_ite log, o.le], fun j => by
    rw [show cofactorNumerator z (Pi.single k unity) j = z.mat.adjugate j k * fn (unity : Roots ℂ_[ℓ]) by simp [cofactorNumerator, mulVec, dotProduct, Pi.single_apply, apply_ite fn]]
    grw [map_mul, NNReal.coe_mul, (H j k).le, (L z m).2.trans (le_max_left B 1), div_mul_cancel₀ _ (by positivity)]⟩
  have T : ‖(Shtuka.torsion Cl (n := n) 1).entry‖ ≤ ‖(unity : Roots Cl)‖ := by
    simp only [pi_norm_le_iff_of_nonempty]; exact fun i j => smul_le (by rw [one_apply]; split <;> simp) _
  have D : ‖(Shtuka.torsion Cl 1).entry - (z.translate (.of fun j k => v k j)).entry‖ ≤ min ‖(unity : Roots Cl)‖ (δ ^ e⁻¹) := by
    simp only [pi_norm_le_iff_of_nonempty]; intro i k
    rw [← norm_up]; refine le_of_eq_of_le (congrArg _ ?_) ((norm_le_pi_norm _ i).trans (V k))
    by_cases e : i = k <;> simp [Shtuka.torsion, Shtuka.entry_translate, columnCombination_apply, e]
  have := N _ _ T (by simpa only [sub_sub_cancel] using sub_le T (D.trans (min_le_left ..)))
  grw [D, min_le_right, Real.rpow_inv_rpow p.le e0.ne', Shtuka.base_torsion, det_one, one_smul, Shtuka.base_translate] at this
  exact A z m _ this

theorem finite_margin (m : Y ∈ 𝒰) : ∀ᶠ j in atTop, ∀ᶠ c in 𝓝[>] 0, ∀ᶠ z : Shtuka Cl n in 𝒰, c ≤ margin j z := by
  have ev {P : _ → Prop} (H : ∀ z ∈ Y, P z) : ∀ᶠ z in 𝒰, P z := mem_of_superset m H
  obtain ⟨⟨R, R1, b⟩, c, p, off⟩ := And.intro h.bdd h.off
  have pick {f : Shtuka Cl n → Fin n → Fin n → ℝ≥0} {ε : ℝ} (p : 0 < ε) (H : ∀ z ∈ Y, ∃ i k, ε ≤ f z i k) : ∃ i k, ¬Null 𝒰 (f · i k) := by
    have := ev H; simp only [Ultrafilter.eventually_exists_iff] at this; exact this.imp fun _ => .imp fun _ e => not_null.2 ⟨⟨ε, p.le⟩, p, e⟩
  have one : {j | Null 𝒰 fun z => ‖form (.of z.log) j‖₊}.Finite := by
    obtain ⟨⟨C, L⟩, B, q, lg⟩ := And.intro (Shtuka.norm_log_base_le Cl n R1) (exists_log_le Cl R1)
    obtain ⟨i, k, N⟩ := pick (f := fun z i k => ‖z.log i k‖₊) (ε := c / max C 1) (by positivity) fun z m => by
      have : c / max C 1 ≤ ‖z.log‖ := by grw [div_le_iff₀' (by positivity), off z m, L z (b z m), ← le_max_left]
      contrapose! this; simpa only [pi_norm_lt_iff (show 0 < c / max C 1 by positivity), coe_nnnorm] using this
    refine finite_null (v := fun _ => NormedField.valuation (K := Cl)) (M := fun z : Shtuka Cl n => .of z.log) (fun c => ⟨_, .of_forall fun _ => le_rfl⟩) N
      ⟨⟨B, q.le⟩, ev fun z m => lg _ ((entry_le ..).trans (b z m))⟩ fun j => .of_forall fun z => ?_
    rw [← map_mul, ← map_mul]; congr 1; simpa [mul_comm] using RankOne.form_mul (M := .of z.log) z.minor j (Pi.single k 1) i
  have two : {j | Null 𝒰 fun z => z.base.leg (form z.mat.adjugate j)}.Finite := by
    obtain ⟨ε, q, H⟩ := h.exists_adjugate
    obtain ⟨i, k, N⟩ := pick q H
    obtain ⟨a, l⟩ := h.exists_box
    obtain ⟨U, _, ch, X, -⟩ := exists_charts (n := n) a Empty.elim
    obtain ⟨s, t, X⟩ := X 0 c p
    obtain ⟨G, -, M, -⟩ := ch 0 s t
    obtain ⟨B, q, L⟩ := ((M.saturated.abs_leg (n := n) (Shtuka.family_base M.family) M.le_base).1 _ (adjugate_mem_families M.family i k)).bdd
    refine finite_null (fun c => let ⟨B, p, l⟩ := h.scalar_le c; ⟨⟨B, p.le⟩, ev fun z m => (leg_algebraMap (h.base_ne m) c).trans_le (l z m)⟩) N
      ⟨⟨B, q.le⟩, ev fun z m => L z (X z (l m) (off z m) nofun)⟩ fun j => ev fun z m => ?_
    simpa [mul_comm] using leg_form_mul (h.base_ne m) j (Pi.single k 1) i
  have three : {j | Null 𝒰 fun z => (third j).leg (fn z.base)}.Subsingleton := fun i a j b => by_contra fun ne => by
    obtain ⟨L, -, A⟩ := (Fintype.linearCombination ℚ_[ℓ] ![log (third i), log (third j)]).injective_iff_antilipschitz.1 <| LinearIndependent.fintypeLinearCombination_injective <|
      linearIndependent_fin2.2 ⟨log_third j, fun d e => ne (third_inj ((one_smul ..).trans e.symm) one_ne_zero)⟩
    obtain ⟨η, sm, e⟩ := ((((by fun_prop : Continuous fun η : ℝ => η + L * η * ‖log (third i)‖).tendsto' 0 0 (by simp)).eventually_lt_const p).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
    obtain ⟨δ, d, lg⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((tendsto_log_zero ℂ_[ℓ]).eventually_le_const e)
    have H {j} (N : Null 𝒰 fun z => (third j).leg (fn z.base)) : ∀ᶠ z : Shtuka Cl n in 𝒰, ∃ c : ℚ_[ℓ], ‖log z.base - c • log (third j)‖ ≤ η := by
      obtain ⟨ε, p, k⟩ := Off.leg_dist (Y := (univ : Set Unit)) (d := fun _ => third j) ⟨⟨_, norm_lt_one _, fun _ _ => le_rfl⟩, _, norm_pos_iff.2 (log_third j), fun _ _ => le_rfl⟩ d
      exact (null_iff.1 N ⟨ε, p.le⟩ p).mono fun z l => (k () trivial _ l.le).imp fun c o => by simpa using lg (mem_closedBall_zero_iff.2 o)
    obtain ⟨z, ⟨s, a⟩, ⟨t, b⟩, o⟩ := ((H a).and ((H b).and (ev off))).exists
    have : ‖s‖ ≤ L * η := (norm_le_pi_norm ![s, -t] 0).trans ((A.le_mul_norm (map_zero _) _).trans (by
      gcongr; simpa [Fintype.linearCombination_apply, ← sub_eq_add_neg] using sub_le b a))
    exact sm.not_ge (by grw [o, norm_le_norm_sub_add _ (s • log (third i)), a, _root_.norm_smul, this])
  have four : {j | (third j).leg (fn (unity : Roots ℂ_[ℓ])) = 0} = ∅ := eq_empty_of_forall_notMem fun j e => by
    obtain ⟨c, e⟩ := (leg_eq_zero (third_ne j)).1 e
    exact unity_ne_zero (e.trans (by simpa [log_third, third_ne] using congr(log $e.symm)))
  filter_upwards [((one.union two).union three.finite).eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge] with j N
  simp only [mem_union, not_or, mem_ofPred, not_null] at N
  obtain ⟨⟨⟨a, _, A⟩, b, _, B⟩, d, _, D⟩ := N
  have e : (third j).leg (fn (unity : Roots ℂ_[ℓ])) ≠ 0 := fun e => four.le e
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < a * (b * ((third j).leg (fn (unity : Roots ℂ_[ℓ])) ^ (n - 1) * d : ℝ≥0)) by positivity)] with c l
  filter_upwards [A, B, D] with z A B D
  grw [l.2, margin, z.det_mat, map_mul, map_pow, A, B, D, coe_nnnorm]

theorem exists_chart [Finite ι] (b : ι → GL (Fin n) ℚ_[ℓ]) (m : Y ∈ 𝒰) : ∃ U ∈ 𝒰, ∃ a G ω, IsChart a U G ω ∧ Suits U G b := by
  obtain ⟨j, H⟩ := (eventually_all.2 fun i => (h.translate (b i).det_ne_zero).finite_margin (𝒰 := 𝒰.map _) (image_mem_map m)).exists
  obtain ⟨⟨a, l⟩, d, q, off⟩ := And.intro h.exists_box h.off
  obtain ⟨c, H, p, o⟩ := ((eventually_all.2 H).and (Ioo_mem_nhdsGT q)).exists
  obtain ⟨U, ω, ch, X, -⟩ := exists_charts a b
  obtain ⟨s, t, X⟩ := X j c p
  refine ⟨U j s t, ?_, a, (ch j s t).imp fun _ k => ⟨_, k⟩⟩
  simp only [Ultrafilter.coe_map, eventually_map] at H
  filter_upwards [m, eventually_all.2 H] with z m k using X z (l m) (o.le.trans (off z m)) k

theorem exists_atlas [Finite ι] (b : ι → GL (Fin n) ℚ_[ℓ]) : ∃ 𝒜 : Set (Set (Shtuka Cl n)), 𝒜.Finite ∧ (∀ U ∈ 𝒜, ∃ a G ω, IsChart a U G ω ∧ Suits U G b) ∧ Y ⊆ ⋃₀ 𝒜 := by
  have : Yᶜ ∈ ⨅ (U) (_ : ∃ a G ω, IsChart a U G ω ∧ Suits U G b), 𝓟 Uᶜ := mem_iff_ultrafilter.2 fun 𝒰 l => 𝒰.compl_mem_iff_notMem.2 fun m =>
    let ⟨U, i, k⟩ := h.exists_chart b m; 𝒰.compl_notMem_iff.2 i (le_principal_iff.1 (l.trans (iInf₂_le U k)))
  exact (mem_biInf_principal.1 this).imp fun _ => .imp_right (.imp_right fun l z m => by_contra fun o => l (by simpa using o) m)

end Tame
end SteinbergForms.Local
