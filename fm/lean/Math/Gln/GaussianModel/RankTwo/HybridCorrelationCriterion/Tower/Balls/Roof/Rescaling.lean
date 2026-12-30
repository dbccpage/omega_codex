import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.DiskantInequality

noncomputable section
namespace RankTwoForms.Hybrid.NS
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {α : Type*}

open Classical in
@[irreducible] def rescale (𝓖 : Varieties Ω ι) (k : I → ℕ) : NS 𝓕 →ₗ[ℝ] NS 𝓖 := if h : 𝓕.scale k = 𝓖 then
  h ▸ mk ∘ₗ 𝓕.up k ∘ₗ ((mk (𝓕 := 𝓕)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 mk_surjective)).choose else 0

variable [∀ n, Complete (Ω n)] [Nonempty ι] {ξ η : NS 𝓕} {X : ∀ n, Sys (Ω n)}

theorem tendsto_of_vol_nat {l : Filter α} {x : α → NS 𝓕} (n : ∀ᶠ a in l, (x a).Nef) (y : η.Nef) (p : 0 < η.vol)
    (h : ∀ s : ℕ, Tendsto (fun a => (x a + (s : ℝ) • η).vol) l (𝓝 (η + (s : ℝ) • η).vol)) : Tendsto x l (𝓝 η) := tendsto_of_mixed n y p fun i le => by
  obtain ⟨w, e⟩ := DiskantInequality.exists_weights le
  simp only [e, map_sum, map_smul]
  exact tendsto_finsetSum _ fun k _ => .const_smul (by simpa [vol, Nat.factorial_ne_zero] using (h (k + 1)).mul_const ((Fintype.card ι).factorial : ℝ)) _

theorem vol_mk_up (ξ : 𝓕.Cl) : ∀ᶠ k in 𝓕.slow, (mk (𝓕.up k ξ)).vol = (mk ξ).vol :=
  (Varieties.inter_up ((ξ : 𝓕.Chow) ^ Fintype.card ι)).mono fun k e => by simp [Varieties.vol, ← e]

theorem tendsto_mk_up {x : ℕ → 𝓕.Cl} {ξ} (n : ∀ m, Varieties.Nef (x m)) (t : Tendsto (fun m => mk (x m)) atTop (𝓝 (mk ξ))) :
    ∀ᶠ k in 𝓕.slow, Tendsto (fun m => mk (𝓕.up k (x m))) atTop (𝓝 (mk (𝓕.up k ξ))) := by
  obtain ⟨a, b, p, q, big, rfl⟩ : ∃ a b, Varieties.Nef a ∧ Varieties.Nef b ∧ 𝓕.rulings ≤ a ∧ ξ = a - b :=
    let ⟨a, b, p, q, e⟩ := ξ.exists_sub; ⟨_, _, p.add 𝓕.nef_rulings, q.add 𝓕.nef_rulings, le_add_of_nonneg_left p.nonneg, by simpa⟩
  filter_upwards [p.up, vol_mk_up a, eventually_countable_forall.2 fun m => ((n m).add q).up, eventually_countable_forall.2 fun s : ℕ =>
    (vol_mk_up (a + (s : ℝ) • a)).and (eventually_countable_forall.2 fun m => vol_mk_up (x m + b + (s : ℝ) • a))] with k p' v n' e
  suffices Tendsto (fun i => mk (𝓕.up k (x i + b))) atTop (𝓝 (mk (𝓕.up k a))) by simpa using this.sub_const (mk (𝓕.up k b))
  refine tendsto_of_vol_nat (.of_forall fun m => nef_mk (n' m)) (nef_mk p') ?_ fun s => ?_
  · rw [v]; exact lt_of_lt_of_le (by rw [vol_H]; exact one_pos) (nef_H.vol_mono (nef_mk p) (mk_mono big))
  simp only [← map_smul, ← map_add, e]
  simpa using tendsto_vol (.of_forall fun m => ((nef_mk (n m)).add (nef_mk q)).add ((nef_mk p).smul s.cast_nonneg)) ((t.add_const _).add_const _)

theorem rescale_mk (ξ : 𝓕.Cl) : ∀ᶠ k in 𝓕.slow, rescale (𝓕.scale k) k (mk ξ) = mk (𝓕.up k ξ) := by
  simp only [rescale, ↓reduceDIte, LinearMap.comp_apply]
  have h := (mk (𝓕 := 𝓕)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 mk_surjective)
  obtain ⟨a, b, p, -, e⟩ := (h.choose (mk ξ) - ξ).exists_sub
  have : mk a = mk b := by rw [← sub_eq_zero, ← map_sub, ← e, map_sub, sub_eq_zero]; exact congr($h.choose_spec (mk ξ))
  filter_upwards [tendsto_mk_up (ξ := b) (fun _ => p) (tendsto_const_nhds_iff.2 this)] with k t
  rw [← sub_eq_zero, ← map_sub, ← map_sub, e, map_sub, map_sub, tendsto_const_nhds_iff.1 t, sub_self]

theorem rescale_cls (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow,
    ((𝓕.scale k).Rational fun n => X n ^ k n) ∧ (cls (𝓕.scale k) fun n => X n ^ k n) = rescale (𝓕.scale k) k (cls 𝓕 X) := by
  filter_upwards [Roofs.lifts x, rescale_mk (𝓕.cls X)] with k l e using ⟨l.rational, by rw [e, ← l.cls]; rfl⟩

variable (𝓕) in
theorem rescale_ruling : ∀ᶠ k in 𝓕.slow, ∀ i, rescale (𝓕.scale k) k (ruling 𝓕 i) = ruling (𝓕.scale k) i := eventually_all.2 fun i => by
  filter_upwards [𝓕.up_ruling i, rescale_mk (𝓕.ruling i)] with k l e using by rw [e, l]

variable (𝓕) in
theorem rescale_H : ∀ᶠ k in 𝓕.slow, rescale (𝓕.scale k) k (H 𝓕) = H (𝓕.scale k) := (rescale_ruling 𝓕).mono fun k e => by
  rw [H_eq, H_eq, map_sum]; simp only [e]

theorem vol_rescale (ξ : NS 𝓕) : ∀ᶠ k in 𝓕.slow, (rescale (𝓕.scale k) k ξ).vol = ξ.vol := by
  obtain ⟨ξ, rfl⟩ := mk_surjective ξ
  filter_upwards [vol_mk_up ξ, rescale_mk ξ] with k v e using e ▸ v

theorem vol_rescale_add (S : Finset (NS 𝓕)) (ξ : NS 𝓕) : ∀ᶠ k in 𝓕.slow, ∀ η ∈ Submodule.span ℝ (S : Set (NS 𝓕)),
    (rescale (𝓕.scale k) k (ξ + η)).vol = (ξ + η).vol := by
  classical
  induction S using Finset.induction generalizing ξ with
  | empty => simpa using vol_rescale ξ
  | insert ρ S _ ih =>
    filter_upwards [eventually_countable_forall.2 fun t : ℚ => ih (ξ + (t : ℝ) • ρ)] with k h _ m
    obtain ⟨t, η, m', rfl⟩ := Submodule.mem_span_insert.1 (by rwa [Finset.coe_insert] at m)
    refine Rat.denseRange_cast.induction_on t (isClosed_eq ?_ ?_) fun t => by simpa only [add_assoc] using h t η m'
    all_goals simp only [add_comm _ η, ← add_assoc, map_add, map_smul]; exact continuous_vol_line ..

theorem degree_rescale (ξ : NS 𝓕) : ∀ᶠ k in 𝓕.slow, ∀ i, degree i (rescale (𝓕.scale k) k ξ) = degree i ξ := eventually_all.2 fun i => by
  classical
  obtain ⟨ξ, rfl⟩ := mk_surjective ξ
  filter_upwards [rescale_mk ξ, eventually_all.2 𝓕.up_ruling, Varieties.inter_up ((ξ : 𝓕.Chow) * ∏ j ∈ {i}ᶜ, (𝓕.ruling j : 𝓕.Chow))] with k e r h
  simpa [e, Varieties.degree_apply, r] using h

theorem deg_rescale (ξ η ρ : NS 𝓕) (m : ℕ) : ∀ᶠ k in 𝓕.slow, letI f := rescale (𝓕 := 𝓕) (𝓕.scale k) k
    Cyc.deg (𝓕.scale k) ((f ξ).cyc * (f η).cyc * (f ρ).cyc ^ m) = Cyc.deg 𝓕 (ξ * η * ρ ^ m) := by
  obtain ⟨⟨ξ, rfl⟩, ⟨η, rfl⟩, ρ, rfl⟩ := And.intro (mk_surjective ξ) (And.intro (mk_surjective η) (mk_surjective ρ))
  filter_upwards [Varieties.inter_up (ξ * η * ρ ^ m : 𝓕.Chow), rescale_mk ξ, rescale_mk η, rescale_mk ρ] with k e a b c
  simp only [a, b, c, coe_mk, ← map_pow, ← map_mul, Cyc.deg_mk]
  simpa using e

theorem Nef.rescale (x : ξ.Nef) : ∀ᶠ k in 𝓕.slow, (rescale (𝓕.scale k) k ξ).Nef := by
  obtain ⟨ξ, rfl⟩ := mk_surjective ξ
  obtain ⟨x, n, t⟩ := x.exists_tendsto
  filter_upwards [tendsto_mk_up n t, rescale_mk ξ, eventually_countable_forall.2 fun m => (n m).up] with k t e n
  exact e ▸ .of_tendsto t (.of_forall fun m => nef_mk (n m))

theorem tendsto_rescale {x : ℕ → 𝓕.Cl} (n : ∀ m, Varieties.Nef (x m)) (t : Tendsto (fun m => mk (x m)) atTop (𝓝 ξ)) :
    ∀ᶠ k in 𝓕.slow, Tendsto (fun m => rescale (𝓕.scale k) k (mk (x m))) atTop (𝓝 (rescale (𝓕.scale k) k ξ)) := by
  obtain ⟨ξ, rfl⟩ := mk_surjective ξ
  filter_upwards [tendsto_mk_up n t, rescale_mk ξ, eventually_countable_forall.2 fun m => rescale_mk (x m)] with k t e f
  simpa only [e, f]

end RankTwoForms.Hybrid.NS
