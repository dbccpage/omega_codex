import Gln.Reciprocity.FontaineMazur.DeRham.Loss.JetLatticeWithSections

noncomputable section

open Filter Topology Polynomial NumberField IsDedekindDomain MetricLattice FontaineMazurTheory.Format
open RealFiltration (const)
open scoped BigOperators

namespace FontaineMazurTheory.DeRham.Jet

variable {α β Γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype Γ] [Nonempty Γ] {Λ : DepthSpace}
  {G : Ground Λ} {F : Type} [Field F] [NumberField F] {P : PrimeDepths Λ} {V : FieldDepths P F} (Φ : Formats G V)
  {𝔭 : HeightOneSpectrum (𝓞 F)}

theorem colen_copies {Y : ℕ → Submodule (𝓞 F) (α → (𝓞 F)[X])} {c : ℕ} (bounded : ∀ n, 𝔭.asIdeal ^ (c * n) • ⊤ ≤ Y n)
    {R : ℝ} (pos : 0 < R) (y : β × α → RealFiltration G.Sub) :
    colen Φ 𝔭 R (fun n => copies β (Y n)) y = 𝔼 b, colen Φ 𝔭 R Y fun a => y (b, a) := by
  classical
  obtain ⟨d, hd, hL⟩ : ∃ d : ℝ, 0 < d • V 𝔭 ∧ Within (α := Slots α R) 𝔭 d fun h => (Y (order R h)).comap ofCoeffs := by
    refine ⟨c * R + 1, depth_pos_iff.2 (by positivity), (eventually_ge_atTop (c : ℝ)).mono fun h le =>
      Above.mono ((Submodule.smul_top_le_comap_smul_top _ _).trans (Submodule.comap_mono (bounded _))) (Nat.le_floor ?_)⟩
    have := c.cast_nonneg.trans le
    grw [Nat.cast_mul, Nat.cast_add_one, Nat.floor_le (by positivity)]
    linarith
  obtain ⟨L, eq⟩ : ∃ L : ∀ h, Submodule (𝓞 F) (Slots α R h → 𝓞 F), (fun h => (Y (order R h)).comap ofCoeffs) = L := ⟨_, rfl⟩
  rw [eq] at hL
  let τ (b : β) (h) : (Slots (β × α) R h → 𝓞 F) →ₗ[𝓞 F] Slots α R h → 𝓞 F := .funLeft _ _ fun i => ((b, i.1), i.2)
  let D (b h) := (L h).comap (τ b h)
  have hD (b) : Within 𝔭 d (D b) := Eventually.mono hL fun _ h => (Submodule.smul_top_le_comap_smul_top _ _).trans (Submodule.comap_mono h)
  have holds (i : β × α) (b) (ne : i.1 ≠ b) : Filled.Holds i (D b) := fun h x zero =>
    LinearMap.ker_le_comap _ (funext fun j => zero _ (ne_of_apply_ne Prod.fst ne.symm))
  obtain ⟨within, -, sum⟩ := Filled.filled_iInf Φ hd y Prod.fst hD holds
  have split : (fun h => (copies β (Y (order R h))).comap ofCoeffs) = ⨅ b, D b := funext fun h => by
    simp only [iInf_apply, copies, Submodule.comap_iInf, D, ← eq, ← Submodule.comap_comp]
    exact iInf_congr fun b => congrArg (Submodule.comap · _) (LinearMap.ext fun x => funext fun a => by simp [ofCoeffs, τ])
  have each (b) : val (Filled.filled Φ hd y (D b)).lat = (Fintype.card β : ℝ)⁻¹ * val (Filled.filled Φ hd (fun a => y (b, a)) L).lat := by
    have onto : (fun h => LinearMap.range (τ b h) ⊔ L h) = ⊤ := funext fun h =>
      Submodule.eq_top_iff'.2 fun x => Submodule.mem_sup_left ⟨fun i => x (i.1.2, i.2), rfl⟩
    have cell (a t) : (fun h => ((Filled.cell 𝔭 R d {a} t ⊔ L) h).comap (τ b h)) = Filled.cell 𝔭 R d {(b, a)} t ⊔ D b := funext fun h => by
      refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => Submodule.mem_sup_left
        (Filled.mem_cell.2 fun i c => Filled.mem_cell.1 hx _ (by simpa using c))) (Submodule.comap_mono le_sup_right))
      obtain ⟨u, hu, v, hv, eq⟩ := Submodule.mem_sup.1 hx
      refine Submodule.mem_sup.2 ⟨fun i => if i.1.1 = b then u (i.1.2, i.2) else 0, Filled.mem_cell.2 fun i c => ?_, _,
        Submodule.mem_comap.2 ?_, add_sub_cancel ..⟩
      · split_ifs with same
        exacts [Filled.mem_cell.1 hu _ (by simpa [Prod.ext_iff, same] using c), zero_mem _]
      · rwa [map_sub, ← eq, show τ b h (fun i => if i.1.1 = b then u (i.1.2, i.2) else 0) = u from funext fun _ => if_pos rfl, add_sub_cancel_left]
    rw [Filled.filled_eq Φ hd y (hD b) (Prod.mk b) fun i new => holds i b fun same => new ⟨i.2, same ▸ rfl⟩,
      Filled.filled_eq Φ hd _ hL id (by simp)]
    simpa only [iInf_const, cell, onto, Φ.lat_top, Bundle.val_o, sub_zero, id] using
      Φ.val_stairs_comap (θ := (Fintype.card β : ℝ)⁻¹) (fun _ => default) (fun _ => default) hd hd (τ b) hL (hD b) (by positivity)
        (tendsto_const_nhds.congr fun h => by simp only [Fintype.card_prod, Nat.cast_mul]; field_simp) (fun (_ : Unit) a => y (b, a))
        (fun _ a s => Filled.cell 𝔭 R d {a} (-s) ⊔ L) fun _ _ _ => ⟨le_sup_right, le_top.trans onto.ge⟩
  simp only [colen, lat, split, eq, Filled.coker_eq Φ hd _ hL, Filled.coker_eq Φ hd _ within, sum, each, Fintype.expect_eq_sum_div_card,
    ← Finset.mul_sum, Finset.sum_neg_distrib]
  ring

end FontaineMazurTheory.DeRham.Jet
