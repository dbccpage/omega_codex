import Gln.GaussianModel.MaassForms.Variety.SlowSequences

namespace Maass
open GaussianFoundations Filter

variable {I α : Type*} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)]

theorem slow_exists_le {p : ℕ → ℕ → I → Prop} (h : ∀ᶠ k in slow (𝒰 : Filter I), ∃ j, ∀ᶠ n in 𝒰, p j (k n) n) :
    ∃ J, ∀ᶠ k in slow (𝒰 : Filter I), ∃ j ≤ J, ∀ᶠ n in 𝒰, p j (k n) n := by
  obtain ⟨f, top, h⟩ := eventually_slow.1 h
  by_contra no
  choose k bad pos lim le using fun J => ((not_eventually.1 (not_exists.1 no J)).and_eventually (slow_pos.and (slow_tendsto.and (slow_le top)))).exists
  have := fun J => ((eventually_all_finset (.Iic J)).2 fun j m => Ultrafilter.eventually_not.2 fun h => bad J ⟨j, Finset.mem_Iic.1 m, h⟩).and
    (((lim J).eventually_ge_atTop J).and (le J))
  obtain ⟨g, top, all⟩ := (slow_tendsto.and (slow_of_eventually (.of_forall this))).exists
  obtain ⟨j, h⟩ := h (fun n => k (g n) n) (fun _ => pos ..) (tendsto_atTop_mono' _ (all.mono fun _ h => h.2.1) top) (all.mono fun _ h => h.2.2)
  obtain ⟨n, h, a, l⟩ := (h.and (all.and (top.eventually_ge_atTop j))).exists
  exact a.1 j (Finset.mem_Iic.2 l) h

theorem exists_of_frequently_slow [Countable α] {p : α → ℕ → I → Prop} (h : ∃ᶠ k in slow (𝒰 : Filter I), ∃ a, ∀ᶠ n in 𝒰, p a (k n) n) :
    ∃ a, ∃ m > 0, ∀ᶠ n in 𝒰, p a m n := by
  by_contra no
  obtain ⟨k, ⟨a, h⟩, h'⟩ := (h.and_eventually (eventually_countable_forall.2 fun a => slow_of_eventually (l := (𝒰 : Filter I))
    ((eventually_gt_atTop 0).mono fun m z => Ultrafilter.eventually_not.2 fun h => no ⟨a, m, z, h⟩))).exists
  obtain ⟨n, h, h'⟩ := (h.and (h' a)).exists
  exact h' h

theorem exists_bounded_exponent [Countable α] {p : α → ℕ → ℕ → Prop} (h : ∀ t : ℕ → ℕ, (∀ n, 0 < t n) → Tendsto t (hyperfilter ℕ) atTop →
    ∃ᶠ k in slow (hyperfilter ℕ : Filter ℕ), ∃ a, ∀ᶠ n in hyperfilter ℕ, p a (k n) (t n)) : ∃ s : Finset (α × ℕ), ∀ u : ℕ → ℕ, (∀ n, 0 < u n) →
      ∃ᶠ k in slow (hyperfilter ℕ : Filter ℕ), ∃ a ∈ s, ∃ t : ℕ → ℕ, (∀ n, t n * a.2 = u n * k n) ∧ ∀ᶠ n in hyperfilter ℕ, p a.1 a.2 (t n) := by
  classical
  obtain ⟨s, good⟩ : ∃ s : Finset (α × ℕ), ∀ᶠ t in atTop, ∃ a ∈ s, 0 < a.2 ∧ p a.1 a.2 t := by
    by_contra no
    obtain ⟨s, top⟩ := exists_seq_tendsto (atTop : Filter (Finset (α × ℕ)))
    choose t bad lt using fun n => ((not_eventually.1 (not_exists.1 no (s n))).and_eventually (eventually_gt_atTop n)).exists
    obtain ⟨a, m, z, h⟩ := exists_of_frequently_slow (p := fun a m n => p a m (t n))
      (h t (fun n => (lt n).pos) ((tendsto_atTop_mono (fun n => (lt n).le) tendsto_id).mono_left Nat.hyperfilter_le_atTop))
    obtain ⟨n, h, l⟩ := (h.and ((top.mono_left Nat.hyperfilter_le_atTop).eventually_ge_atTop {(a, m)})).exists
    exact bad n ⟨(a, m), l (by simp), z, h⟩
  refine ⟨s, fun u u0 => frequently_iff.2 fun {U} mem => ?_⟩
  have (m : ℕ) : ∀ᶠ k in slow (hyperfilter ℕ : Filter ℕ), 0 < m → (fun n => k n * m) ∈ U := eventually_imp_distrib_left.2 fun z =>
    tendsto_comp_slow (φ := (· * m)) (fun _ _ => by positivity) (tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ z) tendsto_id) mem
  obtain ⟨k, top, mem⟩ := (slow_tendsto.and (eventually_countable_forall.2 this)).exists
  obtain ⟨a, m, h⟩ := (Ultrafilter.eventually_exists_mem_iff s.finite_toSet).1 ((tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (u0 n)) top).eventually good)
  exact ⟨_, mem a.2 h.exists.choose_spec.1, a, m, fun n => u n * k n, fun _ => mul_assoc .., h.mono fun _ h => h.2⟩

end Maass
