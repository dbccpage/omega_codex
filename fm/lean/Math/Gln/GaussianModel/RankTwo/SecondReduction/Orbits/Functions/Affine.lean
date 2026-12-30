import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Taylor
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Diagonal
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Frame

noncomputable section
namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Polys τ F} {ι κ α : Type} [Finite ι] [Finite κ] {Z : Cover 𝒜 Qbar} {A B : Pt → F.Sub ι} {b b' : ℝ}

open Angle MeasureTheory Classical in
theorem tendsto_broken {g : Angle → ℕ} (h : ∀ᵐ θ, ∀ᶠ φ in 𝓝 θ, g φ = g θ) (c : ℝ) :
    Tendsto (fun d => avg d fun θ => if ∀ φ ∈ tile d (index d θ), g φ = g θ then 0 else c) atTop (𝓝 0) := by
  let f (d r : ℕ) : ℝ := if ∀ φ ∈ tile d r, g φ = g (spot d r) then 0 else c
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop) (F := fun d θ => f d (index d θ)) (f := fun _ => 0) (fun _ => ‖c‖)
    (.of_forall fun d => ((measurable_from_nat (f := f d)).comp (measurable_index (d := d))).aestronglyMeasurable) (.of_forall fun _ => .of_forall fun _ => by dsimp only [f]; split <;> simp)
    (integrable_const _) <| h.mono fun θ h => tendsto_nhds_of_eventually_eq <| by
      obtain ⟨δ, p, h⟩ := Metric.eventually_nhds_iff.1 h
      filter_upwards [eventually_gt_atTop 0, tendsto_mesh.eventually_lt_const (half_pos p)] with d z l
      have k {φ} (e : index d φ = index d θ) : g φ = g θ := h <| (dist_triangle_right _ _ (spot d (index d θ))).trans_lt <| by
        simp only [dist_eq_norm]; linarith [e ▸ norm_sub_spot z φ, norm_sub_spot z θ]
      exact ite_eq_left fun φ m => (k m).trans (k (index_spot (index_lt z θ))).symm
  rw [integral_zero] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun d z => ?_)
  dsimp only; rw [integral_index z, smul_eq_mul, inv_mul_eq_div, avg]
  exact congrArg (· / _) (sum_congr rfl fun r m => by simp only [f, coe_node, index_spot (mem_range.1 m)])

theorem Sections.affine (s : Z.Standard) (h : Z.Sections b A) {k : FldInt} (w : Pt) (k0 : k ≠ 0) : Z.Sections b fun z => A (dilate k z + w) := by
  classical
  obtain ⟨φ, β⟩ := w
  have co : Tendsto (fun a : Qbar => intEmb k * a + β) cofinite cofinite := Function.Injective.tendsto_cofinite fun a b => by simp [k0, intEmb]
  have pt (θ a) : dilate k (θ, a) + (φ, β) = (k • θ + φ, intEmb k * a + β) := rfl
  refine .of_le (ρ := rankOf A) h.nonneg (fun _ => h.off _) (fun η p => ?_) (h.tendsto.comp (tendsto_comap_iff.2 ((co.comp tendsto_comap).congr (by simp)))) fun v v0 η p => ?_
  · obtain ⟨δ, n, δ0⟩ := ((h.steady η p).and self_mem_nhdsWithin).exists
    filter_upwards [eventually_small ‖(k : Adele)‖ δ0] with γ l
    filter_upwards [co.eventually n] with a n θ θ' m
    rw [pt, pt]; refine n _ _ ?_
    rw [dist_add_right, dist_eq_norm, ← smul_sub]; rw [dist_eq_norm] at m
    exact (Angle.norm_smul_le ..).trans (by nlinarith [l.2, norm_nonneg (k : Adele)])
  obtain ⟨η, rfl⟩ : ∃ γ, 3 * γ = η := ⟨η / 3, by ring⟩
  have p : 0 < η := by linarith
  obtain ⟨T, o, inj, t⟩ := s.affine v φ β k0
  obtain ⟨δ, near, δ0⟩ := ((h.steady η p).and self_mem_nhdsWithin).exists
  obtain ⟨e, out, e0, eδ⟩ := ((eventually_grid.1 (h.out v v0 η p)).and ((eventually_gt_atTop 0).and (Angle.tendsto_mesh.eventually_le_const δ0))).exists
  let n (θ : Angle) := Angle.index e (k • θ + φ)
  have rare := tendsto_broken (g := n) ((((MeasureTheory.measurePreserving_add_right _ φ).comp (Angle.preserving_smul k0)).quasiMeasurePreserving.ae
    (Angle.ae_index (d := e))).mono fun θ h => (Continuous.tendsto (f := fun θ : Angle => k • θ + φ) (by fun_prop) θ).eventually h) (Nat.card ι)
  filter_upwards [tendsto_order.eventually out, eventually_fine v0,
    tendsto_arcs.eventually (rare.eventually_le_const p)] with ⟨d, ε⟩ ⟨Γ, f, r⟩ ⟨d0, ε0, εv⟩ big
  dsimp only at *
  refine ⟨(T.left ι).image Γ, ?_, ?_⟩; swap
  · rw [Lin.Map.rk_image_eq _ _ (by rw [Lin.Map.injective_iff, Lin.Map.ker, ← left_bot, Lin.Map.preimage_left, ← Lin.Map.ker, T.injective_iff.1 inj])]; linarith
  filter_upwards [co.eventually f, co.eventually near] with a f near
  let X (θ : Adele) := if ∀ ψ ∈ Angle.tile d (Angle.index d θ), n ψ = n θ then A (Angle.node e (n θ), intEmb k * a + β) else ⊤
  have le : (T.left ι).image (Z.cond v (intEmb k * a + β) e ε fun θ => A (θ, intEmb k * a + β)) ≤ Z.cond v a d ε X := Finset.le_inf fun r m => by
    dsimp only [X]; split_ifs with c; swap; · simp
    rw [Angle.coe_node, Angle.index_spot (mem_range.1 m), ← Angle.coe_node] at c
    refine (Lin.Map.image_mono _ (Z.glue_le (r := n (Angle.node d r)) (Angle.index_lt e0 _))).trans ?_
    dsimp only; rw [Lin.Map.image_sup, Lin.Map.image_left]
    exact sup_le_sup (left_mono (t a (mem_range.1 m) (Angle.index_lt e0 _) ε0.le εv c))
      (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (left_mem_right (On.indep_compl o (h.off _)) m))
  have av : avg d (fun θ => exc (X θ) (A (dilate k (θ, a) + (φ, β)))) ≤ η + η := by
    refine (avg_mono fun θ _ => ?_).trans (avg_add.trans_le (add_le_add (avg_const d0).le big))
    dsimp only [X]; split_ifs with c
    · rw [add_zero, pt, Angle.coe_node]
      exact (excess_le_dist₂ ..).trans (near _ _ ((dist_eq_norm' ..).trans_le ((Angle.norm_sub_spot e0 _).trans eδ)))
    · exact (excess_le_rk₂ ..).trans (by rw [rk_top]; linarith)
  have := (Z.excess_cond_le_mul_avg (a := a) (X := X) (fun θ => by dsimp only [X]; split; exacts [h.off _, Class.top _]) (fun _ => h.off _) d0 ε0.le εv).trans
    (mul_le_mul_of_nonneg_left av ε0.le)
  exact (excess_triangle₄ ..).trans ((add_le_add ((excess_mono₃ le_rfl le).trans ((Lin.Map.excess_image_le₄ ..).trans f)) this).trans_eq (by ring))

theorem kernel_eq_ker (𝒜 : Polys τ F) (v : ℕ) (a ε) : 𝒜.kernel (Fin v) v a ε = (𝒜.jet (Fin v) a ε).ker := by
  rw [Acts.kernel, 𝒜.polys_eq_top (by simp), top_inf_eq]

theorem rk_kernel (𝒜 : Polys τ F) (v : ℕ) (a) {ε} (p : 0 ≤ ε) : rk (𝒜.kernel (Fin v) v a ε) = max (v - ε) 0 := by
  obtain l | l := le_total ε v
  · rw [𝒜.rk_kernel (.adm _) p l (by simp), max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith), rk_eq_zero, ← le_bot_iff, ← kernel_self 𝒜 v a, kernel_eq_ker, kernel_eq_ker]
    intro x; simp +contextual [← 𝒜.cut_jet (.adm a) l]

theorem exists_diagonal (𝒜 : Polys τ F) : ∃ g : Equiv.Perm Site, Disjoint 𝒜.sites (g '' 𝒜.sites) ∧ ∀ (v w : ℕ) (t : ℝ), ∀ a ≥ (0 : ℝ), ∀ b ≥ 0, a + b ≤ v → ∃ D,
    (𝒜.polys (Fin v) a).tens (perm g (𝒜.polys (Fin w) b)) ≤ (perm g (𝒜.polys (Fin w) t)).right _ ⊔ D ∧
    ∀ α, ∀ s ≥ 0, ∀ s' ≥ 0, s + s' ≤ t → D ≤ (𝒜.kernel (Fin v) v α s).left _ ⊔ (perm g (𝒜.kernel (Fin w) w α s')).right _ := by
  obtain ⟨g, ℬ, d, -, h⟩ := 𝒜.twice
  refine ⟨g, d, fun v w t a a0 b b0 l => ?_⟩
  obtain ⟨E, low, k⟩ := Diagonal.Factors.exists_reduce (Fin v) (Fin w) (𝒜 := 𝒜.toActs) (𝒜' := 𝒜.map (perm g).toHom) h t a0 b0 (by simpa)
  simp only [Acts.map_polys, Acts.map_jet] at low k
  refine ⟨(1 - E).image ((𝒜.polys _ a).tens (perm g (𝒜.polys _ b))), fun x m => Lin.Sub.mem_sup.2 ⟨_, low x, _, Lin.Map.mem_image.2 ⟨x, m, rfl⟩, by simp⟩,
    fun α s s0 s' s0' l => Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ?_⟩
  simpa [kernel_eq_ker] using Diagonal.mem_of_left_right (On.indep (kernel_eq_ker 𝒜 .. ▸ on_kernel 𝒜)
    (by rw [← Hom.map_graph]; exact On.image (on_oper 𝒜 (.jet (.adm α) _)) g) d) (k x m α s s0 s' s0' l)

theorem exists_sites (A : α → F.Sub ι) [h : HasLim A] {S} (o : ∀ z, On S (A z)) : ∃ T ⊆ S, T.Countable ∧ ∀ z, On T (A z) :=
  h.out.elim fun _ h => ⟨_, Set.inter_subset_left, h.1.mono Set.inter_subset_right, fun z => On.inter (o z) (h.2 z)⟩

theorem exists_fix {S : Set Site} (c : S.Countable) (A : α → F.Sub ι) [HasLim A] {g} (o : ∀ z, On Sᶜ (A z)) (o' : ∀ z, On Sᶜ (perm g (A z))) :
    ∃ u : Equiv.Perm Site, (∀ s ∈ S, u s = s) ∧ ∀ z, perm u (A z) = perm g (A z) := by
  obtain ⟨T, l, t, h⟩ := exists_sites A fun z => On.inter (o z) (on_perm.1 (o' z))
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ c t 1 g (Set.disjoint_right.2 fun _ m => (l m).1) (Set.disjoint_image_image fun _ n _ m e => (l m).2 (e ▸ n))
  exact ⟨u, p, fun z => On.congr (h z) q⟩

theorem exists_off {S : Set Site} (c : S.Countable) (A : α → F.Sub ι) (B : α → F.Sub κ) [a : HasLim A] [b : HasLim B] :
    ∃ g, (∀ z, On Sᶜ (perm g (A z))) ∧ ∀ z, On Sᶜ (perm g (B z)) := by
  obtain ⟨⟨T, t, a⟩, U, u, b⟩ := And.intro a.out b.out
  obtain ⟨g, d⟩ := Site.exists_disjoint (t.union u) c
  exact ⟨g, fun z => On.compl (On.image (On.inl (a z)) g) d, fun z => On.compl (On.image (On.inr (b z)) g) d⟩

variable (Z) in
def Size (b : ℝ) (A : Pt → F.Sub ι) : Prop := HasLim A ∧ ∃ g, Z.Sections b fun z => perm g (A z)

theorem Sections.size (h : Z.Sections b A) [l : HasLim A] : Z.Size b A := ⟨l, 1, by simpa⟩

theorem Taylor.size {J} (h : Z.Taylor b A J) : Z.Size b A := have := h.hasLim; h.sections.size

namespace Size

theorem copy (h : Z.Size b A) {g} (o : ∀ z, On 𝒜.sitesᶜ (perm g (A z))) : Z.Sections b fun z => perm g (A z) := by
  obtain ⟨_, k, _, _, h⟩ := h
  obtain ⟨u, f, e⟩ := exists_fix 𝒜.countable (fun z => perm k (A z)) (g := g * k⁻¹) h.off (by simpa only [← perm_mul, inv_mul_cancel_right])
  have := h.perm f
  simp only [e] at this; simp only [← perm_mul, inv_mul_cancel_right] at this; exact ⟨_, _, this⟩

theorem sections (h : Z.Size b A) (o : ∀ z, On 𝒜.sitesᶜ (A z)) : Z.Sections b A := by simpa using h.copy (g := 1) (by simpa only [perm_one])

theorem const (X : F.Sub ι) : Z.Size 0 fun _ => X := ⟨inferInstance, (exists_off 𝒜.countable (fun _ : Unit => X) fun _ => X).imp fun _ h => .const (h.1 ())⟩

theorem inf (h : Z.Size b A) (k : Z.Size b' B) : Z.Size (b + b') fun z => A z ⊓ B z :=
  have := h.1; have := k.1
  ⟨inferInstance, (exists_off 𝒜.countable A B).imp fun _ o => by simpa using (h.copy o.1).inf (k.copy o.2)⟩

theorem map (f : Mat ι κ) : Z.Size b A → Z.Size b fun z => (A z).map f | ⟨_, g, h⟩ => ⟨inferInstance, g, by simpa using h.map f⟩

theorem comap (f : Mat κ ι) : Z.Size b A → Z.Size b fun z => (A z).comap f | ⟨_, g, h⟩ => ⟨inferInstance, g, by simpa using h.comap f⟩

theorem perm (k) : Z.Size b A → Z.Size b fun z => perm k (A z) | ⟨_, g, h⟩ => ⟨inferInstance, g * k⁻¹, by simpa only [← perm_mul, inv_mul_cancel_right]⟩

theorem affine (s : Z.Standard) {k : FldInt} (w : Pt) (z : k ≠ 0) : Z.Size b A → Z.Size b fun z => A (dilate k z + w)
  | ⟨l, g, h⟩ => ⟨⟨l.out.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩, g, h.affine s w z⟩

theorem tendsto : Z.Size b A → Tendsto (fun z => rk (A z)) generic (𝓝 (Leaf.rank A))
  | ⟨_, _, h⟩ => tendsto_nhds_limUnder ⟨_, by simpa [generic] using h.tendsto⟩

theorem steady : Z.Size b A → Steady A | ⟨_, _, h⟩ => by simpa only [Steady, Emb.dist_eq] using h.steady

theorem poly (s : Z.Standard) (w : ℕ) {e : ℝ} (e0 : 0 ≤ e) : Z.Size (w ^ 2) fun z => 𝒜.kernel (Fin w) w z.2 e := by
  obtain ⟨g, d, h⟩ := exists_diagonal 𝒜
  refine ⟨.of_on 𝒜.countable fun _ => on_kernel 𝒜, g, .of_le (ρ := max (w - e) 0) (sq_nonneg _) (fun _ => On.compl (On.image (on_kernel 𝒜) g) d)
    (.of_snd fun a => GaussianFoundations.perm g (𝒜.kernel (Fin w) w a e)) (by simp [rk_kernel 𝒜 _ _ e0]) fun v v0 η p => ?_⟩
  filter_upwards [eventually_fine v0, tendsto_order.eventually (eventually_small v p)] with i ⟨_, ε0, εv⟩ ⟨_, small⟩
  have w0 := w.cast_nonneg (α := ℝ)
  by_cases! l : v * max (w - e) 0 ≤ w ^ 2
  · exact ⟨⊥, .of_forall fun _ => by rw [excess_eq_zero₂.2 bot_le]; positivity, by rw [rk_bot]; linarith⟩
  have m : max (w - e) 0 = w - e := max_eq_left (not_lt.1 fun k => by rw [max_eq_right k.le] at l; nlinarith)
  rw [m] at l ⊢
  have wv : 0 ≤ (v - w : ℝ) := by by_contra!; nlinarith [v.cast_nonneg (α := ℝ)]
  obtain ⟨D, a, k⟩ := h v w (i.2 + e) _ wv w w0 (by simp)
  refine ⟨D, .of_forall fun α => (excess_eq_zero₂.2 (Finset.le_inf fun r m => (k α _ ε0.le e e0 le_rfl).trans
    (sup_le_sup_right (left_mono (s.zeros_le α (mem_range.1 m) ε0.le εv)) _))).trans_le (by positivity), ?_⟩
  have := (rk_mono a).trans (rk_sup_le ..)
  rw [𝒜.polys_eq_top (κ := Fin w) (v := w) (by simp)] at this
  simp only [Lax.map_top, tens_top, rk_left, rk_right, Emb.rk_eq, Nat.card_fin, 𝒜.rk_polys (κ := Fin v) wv (by simp), 𝒜.rk_polys_eq_min (add_nonneg ε0.le e0)] at this
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left (i.2 + e) w) v.cast_nonneg]

end Size
end RankTwoForms.Integers.Orbits.Cover
