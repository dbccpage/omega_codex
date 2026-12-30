import Mathlib

open Complex Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory.Local.Parameters.Order

variable {f g : ℂ → ℂ} {z : ℂ} {m n : ℤ}

def HasOrder (f : ℂ → ℂ) (z : ℂ) (n : ℤ) : Prop := ∃ c ≠ 0, Tendsto (fun s => ‖f s‖ / ‖s - z‖ ^ n) (𝓝[≠] z) (𝓝 c)

theorem eventually_norm_ne (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, ‖s - z‖ ≠ 0 :=
  eventually_nhdsWithin_of_forall fun _ h => norm_ne_zero_iff.2 (sub_ne_zero.2 h)

theorem hasOrder_zero (h : ContinuousAt f z) (ne : f z ≠ 0) : HasOrder f z 0 :=
  ⟨_, norm_ne_zero_iff.2 ne, by simpa using h.norm.tendsto.mono_left nhdsWithin_le_nhds⟩

open Classical in
theorem hasOrder_of_hasDerivAt {d : ℂ} (h : HasDerivAt f d z) (ne : f z = 0 → d ≠ 0) : HasOrder f z (if f z = 0 then 1 else 0) := by
  split_ifs with e
  · exact ⟨_, norm_ne_zero_iff.2 (ne e), by simpa [slope_def_field, e] using h.tendsto_slope.norm⟩
  · exact hasOrder_zero h.continuousAt e

theorem tendsto_isometry {e : ℂ → ℂ} (h : ∀ s, ‖e s - e z‖ = ‖s - z‖) : Tendsto e (𝓝[≠] z) (𝓝[≠] e z) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [h] using (tendsto_norm_sub_self z).mono_left nhdsWithin_le_nhds),
    (eventually_norm_ne z).mono fun s ne (k : _ = _) => ne (by simp [← h, k])⟩

theorem norm_mirror (z s : ℂ) : ‖(1 - conj s) - (1 - conj z)‖ = ‖s - z‖ := by
  rw [sub_sub_sub_cancel_left, ← map_sub, norm_conj, norm_sub_rev]

namespace HasOrder

theorem mul : HasOrder f z m → HasOrder g z n → HasOrder (fun s => f s * g s) z (m + n)
  | ⟨_, a, h⟩, ⟨_, b, k⟩ => ⟨_, mul_ne_zero a b, (h.mul k).congr' <| (eventually_norm_ne z).mono fun s ne => by
      simp only [norm_mul, zpow_add₀ ne, mul_div_mul_comm]⟩

theorem congr (h : HasOrder f z n) (e : ∀ᶠ s in 𝓝[≠] z, ‖f s‖ = ‖g s‖) : HasOrder g z n :=
  h.imp fun _ k => ⟨k.1, k.2.congr' (e.mono fun s e => by simp only [e])⟩

theorem comp (e : ℂ → ℂ) (iso : ∀ s, ‖e s - e z‖ = ‖s - z‖) (h : HasOrder f (e z) n) : HasOrder (fun s => f (e s)) z n :=
  h.imp fun _ k => ⟨k.1, by simpa only [Function.comp_def, iso] using k.2.comp (tendsto_isometry iso)⟩

theorem le : HasOrder f z m → HasOrder f z n → m ≤ n := by
  rintro ⟨_, -, h⟩ ⟨c, ne, k⟩
  by_contra! lt
  obtain ⟨d, rfl⟩ := Int.lt.dest lt
  refine ne ((tendsto_nhds_unique k ((h.mul (((tendsto_norm_sub_self z).mono_left nhdsWithin_le_nhds).pow d.succ)).congr' ?_)).trans (by simp))
  filter_upwards [eventually_norm_ne z] with s ne
  rw [zpow_add₀ ne, zpow_natCast]; field_simp

theorem unique (h : HasOrder f z m) (k : HasOrder f z n) : m = n := (h.le k).antisymm (k.le h)

theorem eventually_ne : HasOrder f z n → ∀ᶠ s in 𝓝[≠] z, f s ≠ 0
  | ⟨_, ne, h⟩ => (h.eventually_ne ne).mono fun s k e => k (by simp [e])

theorem prod {ι : Type*} {f : ι → ℂ → ℂ} {n : ι → ℤ} (h : ∀ i, HasOrder (f i) z (n i)) (Z : Multiset ι) :
    HasOrder (fun s => (Z.map (f · s)).prod) z (Z.map n).sum := by
  induction Z using Multiset.induction with
  | empty => exact hasOrder_zero continuousAt_const one_ne_zero
  | cons i Z ih => simpa using (h i).mul ih

end HasOrder

theorem differentiable_prod {ι : Type*} {f : ι → ℂ → ℂ} (h : ∀ i, Differentiable ℂ (f i)) (Z : Multiset ι) :
    Differentiable ℂ fun s => (Z.map (f · s)).prod := by
  induction Z using Multiset.induction with
  | empty => exact differentiable_const 1
  | cons i Z ih => simpa using (h i).fun_mul ih

abbrev right : Filter ℂ := comap re atTop

theorem eventually_right {A : ℂ → Prop} : (∀ᶠ s in right, A s) ↔ ∃ c, ∀ s : ℂ, c < s.re → A s := by
  simp [(atTop_basis_Ioi.comap re).eventually_iff]

theorem eventually_gt (c : ℝ) : ∀ᶠ s in right, c < s.re := eventually_right.2 ⟨c, fun _ => id⟩

instance : right.NeBot := atTop_neBot.comap_of_surj re_surjective

theorem eventually_near {A : ℂ → Prop} (h : ∀ᶠ s in right, A s) : ∀ᶠ z in right, ∀ᶠ s in 𝓝 z, A s :=
  have ⟨c, h⟩ := eventually_right.1 h
  (eventually_gt c).mono fun z lt => ((continuous_re.tendsto z).eventually_const_lt lt).mono h

theorem of_codiscrete {A : ℂ → Prop} (h : ∀ᶠ s in codiscrete ℂ, A s) (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, A s := by
  have := disjoint_principal_right.1 (mem_codiscrete.1 h z)
  rwa [compl_compl] at this

theorem eventually_zero (h : Meromorphic f) (zero : ∀ᶠ s in 𝓝[≠] z, f s = 0) (y : ℂ) : ∀ᶠ s in 𝓝[≠] y, f s = 0 := by
  rw [← meromorphicOrderAt_eq_top_iff] at zero ⊢
  by_contra ne
  exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (fun x _ => h x) isPreconnected_univ trivial trivial ne zero

theorem eventually_eq (hf : Meromorphic f) (hg : Meromorphic g) (h : f =ᶠ[right] g) (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, f s = g s :=
  have ⟨_, e⟩ := (eventually_near h).exists
  (eventually_zero (hf.sub hg) (nhdsWithin_le_nhds (e.mono fun _ => sub_eq_zero.2)) z).mono fun _ => sub_eq_zero.1

theorem exists_hasOrder (h : Meromorphic f) (ne : ∀ᶠ s in right, f s ≠ 0) (z : ℂ) : ∃ n, HasOrder f z n := by
  obtain ⟨y, ne⟩ := (eventually_near ne).exists
  obtain ⟨n, e⟩ := WithTop.ne_top_iff_exists.1 fun top : meromorphicOrderAt f z = ⊤ =>
    ((eventually_zero h (meromorphicOrderAt_eq_top_iff.1 top) y).and (nhdsWithin_le_nhds ne)).exists.elim fun _ k => k.2 k.1
  obtain ⟨g, an, ne, eq⟩ := (meromorphicOrderAt_eq_int_iff (h z)).1 e.symm
  refine ⟨n, _, norm_ne_zero_iff.2 ne, (an.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [eq, eventually_norm_ne z] with s e ne
  rw [e, norm_smul, norm_zpow, mul_div_cancel_left₀ _ (zpow_ne_zero _ ne)]

theorem exists_gammaPole (z : ℂ) : ∃ n, HasOrder (fun s => (Gammaℝ s)⁻¹) z n :=
  exists_hasOrder (fun z => (differentiable_Gammaℝ_inv.analyticAt z).meromorphicAt)
    ((eventually_gt 0).mono fun _ h => inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h)) z

noncomputable def gammaPole (z : ℂ) : ℤ := (exists_gammaPole z).choose

theorem hasOrder_gamma (z μ : ℂ) : HasOrder (fun s => (Gammaℝ (s + μ))⁻¹) z (gammaPole (z + μ)) :=
  HasOrder.comp (f := fun s => (Gammaℝ s)⁻¹) (z := z) (fun s => s + μ) (fun s => by rw [add_sub_add_right_eq_sub]) (exists_gammaPole (z + μ)).choose_spec

theorem gammaPole_eq_zero (h : Gammaℝ z ≠ 0) : gammaPole z = 0 :=
  (exists_gammaPole z).choose_spec.unique (hasOrder_zero (differentiable_Gammaℝ_inv z).continuousAt (inv_ne_zero h))

open Classical in
theorem gammaPole_eq (z : ℂ) : gammaPole z = gammaPole (z + 2) + if z = 0 then 1 else 0 := by
  have : HasOrder (fun s => s / (2 * Real.pi)) z (if z = 0 then 1 else 0) := by
    simpa using hasOrder_of_hasDerivAt ((hasDerivAt_id' z).div_const (2 * Real.pi : ℂ)) (by simp)
  refine (exists_gammaPole z).choose_spec.unique (((hasOrder_gamma z 2).mul this).congr ?_)
  filter_upwards [this.eventually_ne] with s ne
  have ne : s ≠ 0 := fun e => ne (by simp [e])
  rw [Gammaℝ_add_two ne]; congr 1; field_simp

end FontaineMazurTheory.Local.Parameters.Order
