import Gln.GaussianModel.SteinbergRankThree.Labels.SlowlyVaryingFunctions
import Gln.GaussianModel.SteinbergRankThree.Labels.Jets.CauchyBounds

noncomputable section

namespace SteinbergRankThree
open Half Filter Topology
open scoped NNReal

variable [Datum] {P Q : Type} [Leaf P] [Leaf Q] {𝕜 : Coef} {φ : P → Q} {z : P} {ρ : ℕ} {r : ℝ≥0}

theorem Jet.disc_le {y : P} {r'} (m : y ∈ disc z r) (l : r' ≤ r) : disc y r' ⊆ disc z r := fun x h i => by
  rw [← sub_add_sub_cancel _ (coord y i)]; exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le ((h i).trans l) (m i))

theorem Jet.mem_disc : z ∈ disc z r := fun _ => by simp

theorem mem_generic {s : Set P} :
    s ∈ generic P ↔ ∀ (𝕜 : Coef) (z : P), 𝕜.Has z → ∀ r > 0, ∃ y ∈ disc z r, 𝕜.Has y ∧ ∃ r' > 0, disc y r' ⊆ s := by
  refine ⟨fun h => ?_, fun h => mem_iInf_of_mem s (mem_iInf_of_mem h (mem_principal_self s))⟩
  replace h := (generate_eq_biInf {s : Set P | _}).le h
  induction h with
  | basic h => exact h
  | univ => exact fun _ z h r p => ⟨z, Jet.mem_disc, h, r, p, by simp⟩
  | superset _ l a => exact fun 𝕜 z h r p => let ⟨y, m, h, r, p, k⟩ := a 𝕜 z h r p; ⟨y, m, h, r, p, k.trans l⟩
  | inter _ _ a b =>
    intro 𝕜 z h r p
    obtain ⟨y, m, h, r₁, p₁, a⟩ := a 𝕜 z h r p
    obtain ⟨x, n, h, r₂, p₂, b⟩ := b 𝕜 y h _ (lt_min p p₁)
    exact ⟨x, Jet.disc_le m inf_le_left n, h, _, lt_min p₁ p₂, Set.subset_inter
      ((Jet.disc_le (Jet.disc_le Jet.mem_disc inf_le_right n) inf_le_left).trans a) ((Jet.disc_le Jet.mem_disc inf_le_right).trans b)⟩

theorem frequently_mem_disc (z : P) (p : 0 < r) : ∃ᶠ y in generic P, y ∈ disc z r := fun h =>
  let ⟨𝕜, k⟩ := Jet.exists_has z
  let ⟨_, m, _, _, _, l⟩ := mem_generic.1 h 𝕜 z k r p
  l Jet.mem_disc m

theorem frequently_mem_region (m : z ∈ region P ρ) : ∃ᶠ y in generic P, y ∈ region P ρ :=
  (frequently_mem_disc z (inv_pos.2 (pow_pos ell_pos _))).mono fun _ h => disc_subset_of_region m h

variable (P) in
theorem exists_frequently_mem_region : ∃ ρ, ∃ᶠ y in generic P, y ∈ region P ρ :=
  let ⟨z⟩ := (denseRange_coord (P := P)).nonempty
  (exists_region z).imp fun _ => frequently_mem_region

instance : (generic P).NeBot := let ⟨_, h⟩ := exists_frequently_mem_region P; frequently_true_iff_neBot _ |>.1 (h.mono fun _ _ => trivial)

theorem exists_mapsTo_disc (h : IsFn 𝕜 φ) (z : P) (p : 0 < r) : ∃ r' > 0, ∀ y ∈ disc z r', φ y ∈ disc (φ z) r := by
  let _ : TopologicalSpace P := .induced coord inferInstance
  have co (i) : Continuous fun y : P => coord y i := (continuous_apply i).comp continuous_induced_dom
  have c {f : P → Cl} (h : IsFn 𝕜 f) : Continuous f := by
    refine h.induction (p := fun f _ => Continuous f) (fun _ _ => continuous_const) co (fun a m => .inv₀ ?_ (wall_ne_zero m))
      (fun _ _ _ _ => .add) fun _ _ _ _ => .mul
    obtain ⟨c, -, e⟩ := Leaf.isWall a m
    simp only [e, Algebra.smul_def]; fun_prop
  have t := (continuous_pi fun i => c ((isFn_coord i).comp h)).tendsto z (Metric.closedBall_mem_nhds _ (ε := r) p)
  obtain ⟨s, q, l⟩ := (Metric.nhds_basis_closedBall.comap coord).mem_iff.1 ((nhds_induced coord z).ge (mem_map.1 t))
  refine ⟨⟨s, q.le⟩, q, fun y m i => ?_⟩
  have := (dist_pi_le_iff r.2).1 (@l y ((dist_pi_le_iff q.le).2 fun i => by rw [dist_eq_norm]; exact m i)) i
  rwa [dist_eq_norm] at this

theorem tendsto_generic_of_sections (h : IsFn ⊥ φ) (k : ∀ (𝕜 : Coef) z, 𝕜.Has z → ∃ ψ : Q → P, IsFn 𝕜 ψ ∧ ψ (φ z) = z ∧ ∀ y, φ (ψ y) = y) :
    Tendsto φ (generic P) (generic Q) := fun s m => mem_generic.2 fun 𝕜 z a r p => by
  obtain ⟨ψ, k, e, e'⟩ := k 𝕜 z a
  obtain ⟨r₁, p₁, l₁⟩ := exists_mapsTo_disc k (φ z) p
  obtain ⟨y, n, b, r₂, p₂, l₂⟩ := mem_generic.1 m 𝕜 _ ((h.mono bot_le).has a) r₁ p₁
  obtain ⟨r₃, p₃, l₃⟩ := exists_mapsTo_disc h (ψ y) p₂
  exact ⟨ψ y, e ▸ l₁ y n, k.has b, r₃, p₃, fun x m => l₂ (e' y ▸ l₃ x m)⟩

theorem tendsto_generic {ψ : Q → P} (h : IsFn ⊥ φ) (k : IsFn ⊥ ψ) (l : ∀ z, ψ (φ z) = z) (r : ∀ y, φ (ψ y) = y) :
    Tendsto φ (generic P) (generic Q) := tendsto_generic_of_sections h fun _ z _ => ⟨ψ, k.mono bot_le, l z, r⟩

theorem tendsto_generic_smul {Γ : Type} [Group Γ] [MulAction Γ P] (h : ∀ γ : Γ, IsFn ⊥ fun z : P => γ • z) (γ : Γ) :
    Tendsto (γ • ·) (generic P) (generic P) := tendsto_generic (h γ) (h γ⁻¹) (by simp) (by simp)

theorem tendsto_generic_fst : Tendsto Prod.fst (generic (P × Q)) (generic P) :=
  tendsto_generic_of_sections isFn_fst fun _ z h => ⟨(·, z.2), isFn_id.prodMk (isFn_point (isFn_snd.has h)), rfl, fun _ => rfl⟩

theorem tendsto_generic_snd : Tendsto Prod.snd (generic (P × Q)) (generic Q) :=
  tendsto_generic_of_sections isFn_snd fun _ z h => ⟨(z.1, ·), (isFn_point (isFn_fst.has h)).prodMk isFn_id, rfl, fun _ => rfl⟩

end SteinbergRankThree
