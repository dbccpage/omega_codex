import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.SystemCopies
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.SummandBound

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights Points Set ValuedField Fixed MeasureTheory
open Heights.Cuts (small)

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {V : Set Lattices.Lat} {𝒜 : Finset (Fin 2 → ℝ)}

theorem eventually_lifted (h : HasFixed 𝓛) (meas : MeasurableSet V) (vol : volume.real V ∈ Ioo 0 1) (a0 : ∀ a ∈ 𝒜, ∀ k, 0 < a k) {β : Type} [Finite β]
    {b : β → Fin 2 → ℝ} (b0 : ∀ k, 0 ≤ b k) : ∀ᶠ π in params, ∃ δ > 0, ∀ (Z : β → Form 𝓛) (U : Set Site), U.Countable → used ⊆ U →
      (∀ k, (Z k).sites ⊆ U ∧ ∃ D s, Degrees S j (fun _ => δ) D ∧ Plain δ δ (b k) s ∧ (Z k).Is D s) →
      ∃ (T : Form 𝓛) (κ : ℝ) (R : β → E.Sub Unit) (C : ℕ), Disjoint U T.sites ∧ 1 ≤ π.ε * κ ∧ π.IsBase κ T ∧
        (∀ k, On (T * Z k).sites (R k) ∧ exc (Fun.const E (R k)) (T * Z k).A ≤ π.ε * (T * Z k).rank) ∧
        ∀ᶠ Θ : ℝ in atTop, ∃ Y ≤ T.N, On Uᶜ Y ∧ 𝓛.BothSizesLeCost (Θ ^ C) Y ∧ |rk Y - 2 * (κ * T.rank)| ≤ π.ε * (κ * T.rank) ∧
          ∃ x, ∃ y > 0, legCube x y ⊆ legBox 0 π.u₀ ∧ 1 ≤ y * Θ ^ C ∧ ∃ G, volume.real (legCube x y \ G) ≤ π.ε * third y ∧ ∀ u ∈ legCube x y, u ∈ G →
            π.Lifted V 𝒜 κ T u (𝓛.emb u Y) ∧ ∀ k, excMod Θ (𝓛.emb u (Y ⊓ (Z k).N)) (𝓛.emb u (R k)) ≤
              κ * T.rank * (Z k).rank * (∑ i, mult (b k) i * (page 𝓛 V i).mass + π.ε) := by
  classical
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (𝒜 ⊕ β)
  let a' : 𝒜 ⊕ β → Fin 2 → ℝ := Sum.elim (↑) 1
  let b' : 𝒜 ⊕ β → Fin 2 → ℝ := Sum.elim 0 b
  have a1 (k i) : 0 < a' k i := by rcases k with k | k; exacts [a0 _ k.2 i, one_pos]
  obtain ⟨B, B0, bound⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun k => eventually_all.2 fun i =>
    ((tendsto_inv_atTop_zero.eventually_le_const (a1 k i)).and (eventually_ge_atTop (a' k i))).and (eventually_ge_atTop (b' k i)))).exists
  refine eventually_params.2 (eventually_nhdsWithin_of_forall fun ε (ε0 : 0 < ε) => ?_)
  filter_upwards [h V meas vol n B B0 ε ε0, self_mem_nhdsWithin] with θ h (θ0 : 0 < θ)
  refine eventually_nhdsWithin_of_forall fun u₀ u0 => .of_forall fun t => ?_
  obtain ⟨δ, h, δ0, δ1⟩ := ((h u₀ u0).and (small ε0)).exists
  obtain ⟨L, L1, plain⟩ := exists_plain (div_pos δ0 B0)
  choose s plain _ using fun k => plain B B0 δ δ0 (a' k) fun i => ⟨(a1 k i).le, (bound k i).1.2⟩
  replace plain (k) : Plain δ δ (a' k) (s k) := (plain k).mono (by rw [div_mul_cancel₀ _ B0.ne']; exact div_le_self δ0.le L1)
  refine ⟨δ, δ0, fun Z U cU sub' hZ => ?_⟩
  obtain ⟨T, κ, R, C, off, large, ⟨D, v, ⟨t', list, late⟩, pv, is⟩, rel, h⟩ := h (a' ∘ f.symm) (b' ∘ f.symm) (s ∘ f.symm)
    (Sum.elim (fun _ => .const 𝓛 ∅ ⊤) Z ∘ f.symm) t U cU (fun k => ⟨fun i => (bound _ i).1, plain _⟩) fun k => by
      simp only [Function.comp_apply]
      obtain k | k := f.symm k
      · exact ⟨fun _ => ⟨le_rfl, B0.le⟩, empty_subset _, 1, 0, Degrees.one.mono fun _ => δ0.le, Plain.zero.mono δ0.le,
          .const countable_empty (Class.top _) (Class.top _) (by simp), by simp; rfl, fun u => ⟨1, .one, by simp [Space.toSample₂]; rfl⟩⟩
      · exact ⟨fun i => ⟨b0 k i, (bound (.inr k) i).2⟩, hZ k⟩
  have copy (u) : Copy 𝓛 u T.N T.A (T.space u) := ⟨is.valid.space u, rfl, is.valid.values u⟩
  refine ⟨T, κ, fun k => R (f (.inr k)), C, off, large, ⟨copy, is.valid, off.mono_left sub', D, _, t', late, list, .of_plain pv, is.eq.symm⟩,
    fun k => by simpa using rel (f (.inr k)), h.mono fun Θ ⟨Q, W, Y, x, y, offQ, lift, x0, y0, long, G, most, h⟩ => ?_⟩
  obtain ⟨Y', le, oY, cost, rank, cancel⟩ := exists_cancels lift is.valid cU offQ off
  have w0 := lift.pos; have := late.pos; have := is.valid.rank_pos
  refine ⟨Y', le, oY, cost, ?_, x, y, x0, y0, long, G, most, fun u m g => ?_⟩
  · rw [rank, div_sub' w0.ne', abs_div, abs_of_pos w0, div_le_iff₀ w0]; convert lift.rank using 1 <;> ring_nf
  obtain ⟨O, valid, rfl, leW, bal, hull, later, few⟩ := h u g
  have n := (copy u).valid.mul valid lift.disjoint
  have leY : 𝓛.emb u Y ≤ 𝓛.emb u T.N ⊓ 𝓛.emb u W := by simpa using lift.le
  refine ⟨⟨y0 m, (𝓛.emb u).mono le, bal, O, _, _, offQ.mono_left sub', ⟨(copy u).valid, valid, lift.disjoint, leY, leW,
    (𝓛.emb u).on lift.on_sites, (𝓛.emb u).on lift.spectator_on, by simpa, fun I i w => ?_⟩, fun Γ J g o w => ?_, fun a m => ?_⟩, fun k => ?_⟩
  · have : lat (𝓛.emb u Y) ≤ (T.space u * O).lat := lat_mono (leY.trans (inf_le_inf_left _ leW))
    have k := hull.trans (Weight.lenHull_le _ _ _ i w (l := by have := valid.rank_pos; positivity))
    rw [n.lenShare_eq, Space.mul_rank] at k; rw [(𝓛.emb u).rk_eq]; simp only [Form.space_rank] at k ⊢
    linear_combination k + κ * T.rank * rk W * (θ * ε0 + 2 * (T.space u * O).share 𝓛.Q.w (fun _ => θ) I * div_self valid.rank_pos.ne')
  · simpa using cancel u (On.mono g (union_subset_union_left _ sub')) (Lies.mono o (union_subset_union_left _ sub')) w
  · obtain ⟨X, κ', M, R, d, ⟨t₁, l₁, o₁⟩, ⟨t₂, l₂, o₂⟩, k⟩ := later (f (.inl ⟨a, m⟩))
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at l₁ l₂ k
    have p : Precise S j ε a _ := .of_plain ((plain (.inl ⟨a, m⟩)).mono δ1 δ1)
    exact ⟨_, X, κ', M, R, d.mono_left sub', ⟨X, _, t₁, o₁, l₁, p, rfl⟩, ⟨X, Heights.prod S j (s (.inl ⟨a, m⟩)) * sys (Fun.const E T.N) T.A, t₂,
      o₂.mono le_rfl (by dsimp only; linarith),
      fun Z z => by rw [mul_assoc]; exact l₂ _ (Finset.mem_image_of_mem _ z), two_mul ε ▸ p.mul ⟨D, v, late.degrees, pv, is.eq.symm⟩, by ac_rfl⟩, k⟩
  · have h := few (f (.inr k)); have o := (rel (f (.inr k))).1
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Form.mul_sites] at h o
    obtain ⟨s, _, _, -, -, z⟩ := hZ k
    have eq (X : E.Sub Unit) : lat (𝓛.emb u (X ⊓ (Z k).N)) = lat (𝓛.emb u X) ⊓ sub (𝓛.emb u (Z k).N) := by simp only [lat, Hom.map_inf, inf_right_comm]
    rw [excMod, eq] at h ⊢
    rw [cancel u (by sites [z.valid.source_on]) (by sites) (by within), div_right_comm, div_le_iff₀ w0]
    exact h.trans_eq (by simp only [b', Sum.elim_inr]; ring)

end RankTwoForms.Lift.Near
