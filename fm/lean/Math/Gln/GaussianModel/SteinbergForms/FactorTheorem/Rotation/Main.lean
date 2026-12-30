import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.ParameterChoice

namespace SteinbergForms.Lam.Turn
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Rotation Filter Topology Function
open SteinbergRankThree (AdicField)

variable [Datum]

theorem _root_.SteinbergForms.Cell.HasBox.scale {G : DimGroup} {ψ φ : Cell G} {t r : Width} (h : ψ.HasBox φ t) (p : r.Pos) : (r • ψ).HasBox (r • φ) (r * t) :=
  fun u k => (Cell.mul_mem_scale p).2 (h u (Cell.supp_scale_subset _ _ k))

theorem _root_.SteinbergForms.Rotation.exists_turns : ∃ W : Set LeafGroup, IsOpen W ∧ IsCompact (closure W) ∧ W.Nonempty ∧ ∃ V ∈ 𝓝 (1 : 𝔾), ∃ C : ℝ,
    ∀ {i} {s t : ℝ} {τ : Width}, τ.Pos → 0 < s → s < t → t ≤ τ i → ∃ c > 0,
    ∀ {β β₁ : Cell 𝔾} {ε : ℝ} (w : Width), β ≠ 0 → β₁.HasBox β → β₁.supp ⊆ V → β₁.peak ≤ τ → 0 < ε →
    ∃ S : Finset 𝔾, ↑S ⊆ Set.range (α := 𝔾) LeafGroup.toTranslationGroup ∧ ∃ V' ∈ 𝓝 (1 : 𝔾),
    ∀ {E E₁ E' α φ : Cell 𝔾}, E ≠ 0 → E₁.HasBox E → E₁.supp ⊆ V' → E₁.peak ≤ τ → E'.HasBox E (update E.peak i t) → α.supp ⊆ V → α.peak ≤ τ →
      φ.supp ⊆ β.supp → φ.peak ≤ update β.peak i s →
    ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (T : DisjointFramings K (Fin 4)) {r : Width}, r.Pos →
      (∀ a, W ⊆ (T a).label.window ∧ C • (r * τ) ≤ (T a).frame.width) → (T 1).frame.width ≤ r * w → (T 2).frame.width ≤ r * w →
    ∀ x, Turns (fun a => (T a).frame) x S (r • E) (r • E₁) (r • E') (r • α) (r • β) (r • β₁) (r • φ) (c / β.peak i ^ m) ε := by
  classical
  obtain ⟨A, cA, n⟩ := exists_compact_mem_nhds (1 : LeafGroup)
  obtain ⟨R, reduce⟩ := IsLamination.cocompact (P := Hs₂) (Γ := Γ) isOpen_interior ⟨1, mem_interior_iff_mem_nhds.2 n⟩
  obtain ⟨W, o, c, ne, V, v, C, roomy⟩ := exists_roomy cA (nonempty_of_mem n)
  refine ⟨W, o, c, ne, V, v, C * 2, fun {i s t τ} pτ ps lt le => ?_⟩
  have pi := pτ i
  obtain ⟨n, big⟩ := exists_nat_gt ((m + 1) * (2 * τ i) / (t - s))
  have pn : 0 < n := Nat.cast_pos.1 (big.trans' (div_pos (by positivity) (sub_pos.2 lt)))
  refine ⟨n ^ m * ((2 * m + 3) * τ i) ^ m, by positivity, fun {β β₁ ε} w nβ bβ sβ lβ pε => ?_⟩
  have inside {ψ φ : Cell 𝔾} (n : φ ≠ 0) (h : ψ.HasBox φ) : φ.peak ≤ ψ.peak ∧ φ.supp ⊆ ψ.supp :=
    let ⟨u, _, k⟩ := Cell.ne_zero.1 n; ⟨Cell.le_peak (h u (Cell.mem_supp k)), fun u k => Cell.mem_supp (h u k)⟩
  replace lβ := (inside nβ bβ).1.trans lβ
  have pβ := Cell.peak_pos.2 nβ i
  obtain ⟨S, V', v', best⟩ := exists_best cA (Nat.le_add_left 1 R) w τ nβ bβ lβ pε
  refine ⟨S.image LeafGroup.toTranslationGroup, Finset.coe_image.trans_subset (Set.image_subset_range ..), _, inter_mem v v', ?_⟩
  intro E E₁ E' α φ nE bE sE lE bE' sα lα sφ lφ σ K _ _ _ T r pr wide w₁ w₂ x U Z oU oZ lZ
  obtain ⟨g, a, z, reg, rfl⟩ : ∃ g ∈ A, ∃ z ∈ region Hs₂ (R + 1), place g z = x := by
    obtain ⟨g, z, rfl⟩ := exists_place x
    obtain ⟨γ, a, b⟩ := reduce g z
    exact ⟨_, interior_subset a, _, region_mono R.le_succ b, place_smul ..⟩
  obtain ⟨Ψ, mem, roomy⟩ := roomy _ ((pr.mul pτ).smul two_pos)
  have two : r * τ ≤ (2 : ℝ) • (r * τ) := le_smul_of_one_le_left (pr.mul pτ).le one_le_two
  have peak {ψ : Cell 𝔾} {τ} (l : ψ.peak ≤ τ) : (r • ψ).peak ≤ r * τ := (Cell.peak_scale pr ψ).trans_le (mul_le_mul_of_nonneg_left l pr.le)
  have upd (ψ : Cell 𝔾) (x) : update (r • ψ).peak i (r i * x) = r * update ψ.peak i x := by rw [Cell.peak_scale pr, update_mul, update_eq_self]
  have cell {ψ : Cell 𝔾} (n : ψ ≠ 0) (l : ψ.peak ≤ τ) (s : ψ.supp ⊆ V) : r • ψ ≠ 0 ∧ (r • ψ).peak ≤ (2 : ℝ) • (r * τ) ∧ Ψ.HasBox (r • ψ) ((2 : ℝ) • (r * τ)) :=
    ⟨Cell.peak_pos.1 (Cell.peak_scale pr ψ ▸ pr.mul (Cell.peak_pos.2 n)), (peak l).trans two, fun u k => mem u (s (Cell.supp_scale_subset _ _ k))⟩
  replace lE := (inside nE bE).1.trans lE
  replace sE := Set.subset_inter_iff.1 ((inside nE bE).2.trans sE)
  have ri := pr i
  have pn' : 0 < ⌈(m + 1) * (2 * τ i) / β.peak i⌉₊ := by positivity
  obtain ⟨ξ, ζ, low⟩ := (roomy T (fun a => by rw [smul_smul]; exact wide a) g a z).exists_tilt (α := r • α) (i := i) (s := r i * s) (t := r i * t) (τ := (2 : ℝ) • (r * τ))
    (E := r • E) (E' := r • E') (β := r • β) (φ := r • φ) oU oZ lZ
    (fun ⟨u, x⟩ k => Cell.mem_of_le (mem u (sα (Cell.supp_scale_subset _ _ (Cell.mem_supp k)))) (Cell.pos k) ((Cell.le_peak k).trans ((peak lα).trans two)))
    (by positivity) (by gcongr) ((mul_le_mul_of_nonneg_left le ri.le).trans (two i)) pn pn'
    (by have := mul_lt_mul_of_pos_left ((div_lt_iff₀ (sub_pos.2 lt)).1 big) ri; dsimp; linarith)
    (by have := mul_le_mul_of_nonneg_left ((div_le_iff₀ pβ).1 (Nat.le_ceil ((m + 1) * (2 * τ i) / β.peak i))) ri.le; rw [Cell.peak_scale pr]; dsimp; linarith)
    (fun | 0 => cell nE lE sE.1 | 1 | 2 => cell nβ lβ ((inside nβ bβ).2.trans sβ)) (upd E t ▸ bE'.scale pr) (by simpa only [Cell.supp_scale pr]) (upd β s ▸ peak lφ)
  have top : T.source.space ≤ (first T front).source.space := (le_iInf fun _ => T.space_le _).trans (first T front).space_eq.ge
  obtain ⟨u, k, high⟩ := best (first T front) (E₁ := r • E₁) (X := T.source.space ⊓ U ⊔ (T.source.space ⊓ Z ⊔ T.source.space ⊓ (T 0).frame.D (T 3).frame (r • α))) i ξ ζ pr w₁ w₂
    (cell nE lE sE.1).1 (by rw [Cell.peak_scale pr]; exact bE.scale pr) ((Cell.supp_scale_subset _ _).trans sE.2) (peak lE) (le_trans (by simp) top) g a z reg
  refine ⟨_, S.mem_image_of_mem _ k, ?_⟩
  rw [show ⨅ a, (T a).frame.space = T.source.space from T.space_eq.symm]
  refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left (exc_nonneg ..) (by positivity) ?_))
    (low.trans (high.trans (mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl (sup_le (sup_le ?_ ?_) ?_)) (by positivity))))
  · rw [mul_div_assoc (_ ^ m), ← div_pow]; gcongr
    grw [Nat.ceil_lt_add_one (by positivity), div_add_one pβ.ne']; gcongr; linarith [lβ i]
  · exact le_iSup_of_le 0 ((inf_le_inf_right _ top).trans ((first T front).sub_ker_cell (g, z) 0 _).ge)
  · exact le_iSup_of_le 1 ((inf_le_inf_right _ top).trans ((first T front).sub_ker_cell (g, z) 1 _).ge)
  · exact le_iSup_of_le 2 ((inf_le_inf_right _ top).trans ((first T front).sub_ker_graph (u := 0) (v := 2) (by decide) _).ge)

end SteinbergForms.Lam.Turn
