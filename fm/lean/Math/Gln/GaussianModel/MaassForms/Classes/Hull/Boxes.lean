import Gln.GaussianModel.MaassForms.Classes.Hull.ThinCellSlopes
import Gln.GaussianModel.MaassForms.Variety.Degree.Block

noncomputable section
namespace Maass.Product
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function
open Hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] {V : Product Ω ι} {X : Sys Ω} {a : ι → ℝ} {i : ι} {Λ ε : ℝ}

theorem Hull.exists_tendsto_hull_thin_cells {T : ∀ i, Frame Ω (V.curve i).G (V.curve i).P} {I : ∀ i, Profile (V.curve i).G → Ω.Sub Unit} (h : ∀ i, IsKernel V i (T i) (I i))
    (w : ∀ i, (T i).width = a i) (L : ∀ i, Filter (Profile (V.curve i).G)) [∀ i, (L i).NeBot] (le : ∀ i, L i ≤ thin _) :
    ∃ l : Filter (∀ i, Profile (V.curve i).G), l.NeBot ∧ (∀ i, Tendsto (· i) l (L i)) ∧ ∀ (X : Sys Ω) Λ, X.Over V.const V.field → 0 ≤ Λ →
      Tendsto (fun α => (∏ i, (α i).mass) * (X * ∏ i, sys ((T i).K 0) (I i (α i))).hull V.const (Λ / ∏ i, (α i).mass)) l (𝓝 (V.hull X a Λ)) ∧
      ∀ b : ι → ℝ, (∀ i, 0 < b i) → Tendsto (fun α => V.hull (X * ∏ i, sys ((T i).K 0) (I i (α i))) b Λ) l (𝓝 (V.hull X (b + a) Λ)) := by
  classical
  suffices ∀ s : Finset ι, ∃ l : Filter (∀ i, Profile (V.curve i).G), l.NeBot ∧ (∀ i, Tendsto (· i) l (L i)) ∧ ∀ (X : Sys Ω) Λ, X.Over V.const V.field → 0 ≤ Λ →
      Tendsto (fun α => (∏ i ∈ s, (α i).mass) * (X * ∏ i ∈ s, sys ((T i).K 0) (I i (α i))).hull V.const (Λ / ∏ i ∈ s, (α i).mass)) l (𝓝 (along V s X a Λ)) ∧
      ∀ b : ι → ℝ, (∀ i, 0 < b i) → Tendsto (fun α => V.hull (X * ∏ i ∈ s, sys ((T i).K 0) (I i (α i))) b Λ) l (𝓝 (V.hull X (b + ∑ i ∈ s, Pi.single i (a i)) Λ)) by
    obtain ⟨l, n, t, h⟩ := this .univ
    exact ⟨l, n, t, fun X Λ x p => by simpa only [along_univ x p, Finset.univ_sum_single] using h X Λ x p⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨Filter.pi L, inferInstance, tendsto_eval_pi L, fun X Λ x p => by simp [along_empty x p]⟩
  | insert i s k ih =>
    obtain ⟨l, n, t, ih⟩ := ih
    have key {f g} {r : ℝ} (t : Tendsto g (thin _) (𝓝 r)) (h : ∀ᶠ β in thin _, Tendsto (fun α => f (update α i β)) l (𝓝 (g β))) :
        Tendsto f ((L i).bind fun β => l.map (update · i β)) (𝓝 r) :=
      tendsto_nhds.2 fun _ o m => mem_bind'.2 (le i ((h.and (t.eventually (o.mem_nhds m))).mono fun _ h => h.1 (o.mem_nhds h.2)))
    have up (α : ∀ i, Profile (V.curve i).G) β j (m : j ∈ s) : update α i β j = α j := update_of_ne (ne_of_mem_of_not_mem m k) ..
    refine ⟨_, ?_, fun j => tendsto_iff_forall_eventually_mem.2 fun S m => eventually_bind.2 ?_, fun X Λ x p => ⟨key ((h i).tendsto_insert k (w i) x p) ?_, fun b q => ?_⟩⟩
    · exact ⟨fun e => by simpa [n.ne, NeBot.ne] using eventually_bind.1 (eventually_false_iff_eq_bot.2 e)⟩
    · obtain rfl | n := eq_or_ne j i
      · simpa
      · simpa [n] using (t j).eventually_mem m
    · filter_upwards [(h i).over, thin_mass_pos] with β y q
      simpa +contextual [Finset.prod_insert k, up, mul_assoc, div_div] using
        (ih _ (Λ / β.mass) (x.mul (y.mono le_rfl (V.fieldOn_le _))) (by positivity)).1.const_mul β.mass
    rw [Finset.sum_insert k, ← add_assoc, add_right_comm, ← w]
    refine key ((h i).tendsto_hull (by simpa [k] using q i) x p) ((h i).over.mono fun β y => ?_)
    simpa +contextual [Finset.prod_insert k, up, mul_assoc] using (ih _ Λ (x.mul (y.mono le_rfl (V.fieldOn_le _))) p).2 b q

theorem exists_cells {T : ∀ i, Frame Ω (V.curve i).G (V.curve i).P} (m : ∀ i, T i ∈ V.frames i) (w : ∀ i, 0 < (T i).width)
    {P : ∀ i, Profile (V.curve i).G → Prop} (h : ∀ i, ∃ᶠ α in thin _, P i α) (s : Finset (Sys Ω × ℝ)) (e : 0 < ε) :
    ∃ α : ∀ i, Profile (V.curve i).G, (∀ i, P i (α i)) ∧ ∀ p ∈ s, p.1.Over V.const V.field → 0 ≤ p.2 →
      |(∏ i, (α i).mass) * ((∏ i, V.cell i (T i) (α i)) * p.1).hull V.const (p.2 / ∏ i, (α i).mass) - V.hull p.1 (fun i => (T i).width) p.2| ≤ ε := by
  classical
  have := fun i => frequently_iff_neBot.1 (h i)
  obtain ⟨l, _, t, h⟩ := exists_tendsto_hull_thin_cells (fun i => isKernel (m i) (w i)) (fun _ => rfl) (fun i => thin _ ⊓ 𝓟 {α | P i α}) fun _ => inf_le_left
  refine Eventually.exists (f := l) ?_
  simp only [eventually_and, eventually_all_finset]; simp only [eventually_all]
  exact ⟨fun i => t i (mem_inf_of_right (mem_principal_self _)), fun p _ x q => by
    simpa only [mul_comm p.1, ← Real.dist_eq, Metric.mem_closedBall, cell] using (h _ _ x q).1.eventually_mem (Metric.closedBall_mem_nhds _ e)⟩

theorem IsCell.mono {w δ} (h : V.IsCell i X w δ) (l : δ ≤ ε) : V.IsCell i X w ε :=
  ⟨h.over, h.fixed, h.even.mono l l, h.degree.trans l, fun p q => h.linear p (by linarith)⟩

theorem isBox_of_isCell {E : ι → Sys Ω} (h : ∀ i, V.IsCell i (E i) (a i) ε) (e : 0 ≤ ε) : Height.IsBox V.height E a ε ε :=
  ⟨fun i => (h i).fixed.over, fun i => (h i).even, fun n => even_of_const ((h _).over.mono le_rfl (V.fieldOn_mono (by simpa))) e e⟩

theorem linear_of_isCell {E : ι → Sys Ω} (h : ∀ i, V.IsCell i (E i) (a i) ε) (p : 0 ≤ a) (e : 0 ≤ ε) : V.Linear (∏ i, E i) fun i => a i + ε := by
  classical
  rw [← Finset.univ_sum_single fun i => a i + ε]
  exact .prod fun i _ => (h i).linear (Pi.single_nonneg.2 (add_nonneg (p i) e)) (by simp)

variable (V) in
theorem exists_box (s : Finset (Sys Ω × ℝ)) (r : Finset (ι → ℝ)) (p : ∀ i, 0 < a i) (e : 0 < ε) :
    ∃ (E : ι → Sys Ω) (κ : ℝ), (∀ i, V.IsCell i (E i) (a i) ε) ∧ 0 < κ ∧ ∀ p ∈ s, p.1.Over V.const V.field → 0 ≤ p.2 →
      |((∏ i, E i) * p.1).hull V.const (p.2 * κ) / κ - V.hull p.1 a p.2| ≤ ε ∧
      ∀ b ∈ r, (∀ i, 0 < b i) → |V.hull (p.1 * ∏ i, E i) b p.2 - V.hull p.1 (b + a) p.2| ≤ ε := by
  choose I k c using fun i => exists_tidy (V.frame_mem i (a i)) (by simpa using p i) e
  obtain ⟨l, _, t, h⟩ := exists_tendsto_hull_thin_cells k (fun i => V.frame_width i (a i)) (fun _ => thin _) fun _ => le_rfl
  refine Exists.imp' (fun α : ∀ i, Profile (V.curve i).G => fun i => sys ((V.frame i (a i)).K 0) (I i (α i))) (fun α => Exists.intro (∏ i, (α i).mass)⁻¹) (Eventually.exists (f := l) ?_)
  simp only [eventually_and, eventually_all_finset]
  refine ⟨eventually_all.2 fun i => by simpa using (t i).eventually (c i),
    (eventually_all.2 fun i => (t i).eventually thin_mass_pos).mono fun _ h => inv_pos.2 (Finset.prod_pos fun i _ => h i), fun p _ => ?_⟩
  refine eventually_imp_distrib_left.2 fun x => eventually_imp_distrib_left.2 fun q => .and ?_ (r.eventually_all.2 fun b _ => eventually_imp_distrib_left.2 fun b0 =>
    ((h _ _ x q).2 b b0).eventually_mem (Metric.closedBall_mem_nhds _ e))
  simpa [mul_comm, Real.dist_eq, div_eq_mul_inv] using (h _ _ x q).1.eventually_mem (Metric.closedBall_mem_nhds _ e)

theorem Hull.exists_many_sections {A : Ω.Sub Unit} (x : V.field A) (e : 0 < ε) :
    ∃ B, V.field B ∧ dist A B < ε ∧ Tendsto (fun t => V.sectionRankOn .univ B t / room .univ t) atTop (𝓝 (rk B)) := by
  let f {κ : Type} [Finite κ] (A : Ω.Sub κ) (t : ι → ℝ) := V.sectionRankOn .univ A t / room .univ t
  let p {κ : Type} [Finite κ] (A : Ω.Sub κ) := Tendsto (f A) atTop (𝓝 (rk A))
  have pos : ∀ᶠ t : ι → ℝ in atTop, ∀ s, 0 < room s t := (eventually_ge_atTop 1).mono fun t l _ => Finset.prod_pos fun i _ => lt_max_of_lt_left (one_pos.trans_le (l i))
  have le {κ : Type} [Finite κ] {A : Ω.Sub κ} (x : V.field A) t : f A t ≤ rk A := div_le_of_le_mul₀ room_nonneg (rk_nonneg _) ((sectionRankOn_le x).trans_eq (mul_comm ..))
  have const {κ : Type} [Finite κ] {A : Ω.Sub κ} (c : V.const A) : p A :=
    tendsto_const_nhds.congr' (pos.mono fun t h => by simp [f, sectionRankOn_const (Hull.fieldOn_of_const c), (h _).ne'])
  have exact {κ μ : Type} [Finite κ] [Finite μ] (g : Mat κ μ) {A : Ω.Sub κ} (x : V.field A) (h : p A) : p (A ⊓ ker g) ∧ p (A.map g) := by
    have k t : f A t ≤ f (A ⊓ ker g) t + f (A.map g) t := (div_le_div_of_nonneg_right (sectionRankOn_exact x g) room_nonneg).trans_eq (add_div ..)
    have l := le (A := A ⊓ ker g) (by inside); have l' := le (A := A.map g) (by inside)
    have r : rk A = rk (A ⊓ ker g) + rk (A.map g) := by simp [rk_exact]
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa [r] using h.sub_const (rk (A.map g))) tendsto_const_nhds (fun t => by linarith [k t, l' t]) l,
      tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa [r] using h.sub_const (rk (A ⊓ ker g))) tendsto_const_nhds (fun t => by linarith [k t, l t]) l'⟩
  have fibre {κ μ : Type} [Finite κ] [Finite μ] (g : Mat κ μ) {A : Ω.Sub κ} {B : Ω.Sub μ} (x : V.field A) (y : V.field B) (h : p A) (k : p B) : p (A ⊓ B.comap g) := by
    have : (A.prod B ⊓ ker (g.comp .fst + .snd)).map .fst = A ⊓ B.comap g := by
      refine le_antisymm (map_le_iff.2 fun x ⟨h, e⟩ => ⟨h.1, ?_⟩) fun x h => ⟨Sum.elim x (-g.app x), ?_, by simp⟩
      · have : g.app (Mat.fst.app x) + Mat.snd.app x = 0 := by simpa using e
        exact Lin.Sub.mem_comap.2 (eq_neg_of_add_eq_zero_left this ▸ neg_mem (s := B) h.2)
      · simpa [funext_iff] using ⟨h.1, h.2⟩
    rw [← this]
    exact (exact _ (by inside) (exact _ (by inside) (by simpa [p, f, sectionRankOn_prod x y, add_div] using h.add k)).1).2
  let P := V.field.sep p (@fun _ _ => const (Class.top _)) (@fun _ _ _ _ x y h k => by simpa using fibre 1 x y h k) (@fun _ _ _ _ g _ x h => (exact g x h).2)
    @fun _ _ _ _ g _ x h => by simpa using fibre g (Class.top _) x (const (Class.top _)) h
  let N : SubField Ω := ⟨P.closure, fun _ _ => isClosed_closure, fun g _ h =>
    map_mem_closure (perm g).continuous h fun _ h => ⟨V.field.perm_mem g h.1, by simpa [p, f, sectionRankOn_perm g h.1] using h.2⟩⟩
  suffices V.field ≤ N from (Metric.mem_closure_iff.1 (this x) ε e).imp fun _ h => ⟨h.1.1, h.2, h.1.2⟩
  refine V.fieldOn_le_of_K (fun _ _ _ c => subset_closure ⟨V.const_le c, const c⟩) fun i _ T m ψ => subset_closure ⟨Hull.field_K m ψ, ?_⟩
  have b : (V.var i).Subbundle₃ (T.K (ψ.about (V.pt i))) := (V.var i).subbundle_kernel (V.frames_subset i m) ψ
  have t : Tendsto (fun t : ι → ℝ => t i) atTop atTop := tendsto_atTop_atTop.2 fun r => ⟨fun _ => r, fun _ h => h i⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (t.const_div_atTop (V.ht i (T.K (ψ.about (V.pt i))))).const_sub (rk (T.K (ψ.about (V.pt i)))))
    tendsto_const_nhds ?_ (.of_forall (le (by inside)))
  filter_upwards [pos, t.eventually_gt_atTop 0] with t h q
  classical
  have r : room .univ t = room (.univ \ {i}) t * t i := (Finset.prod_sdiff (Finset.subset_univ {i})).symm.trans (by simp [room, q.le])
  simp only [f]
  rw [sectionRankOn_subset (Finset.subset_univ {i}) (V.fieldOn_K m (by simp) ψ), r, mul_div_mul_left _ _ (h _).ne', sectionRankOn_singleton (by inside), sub_le_comm, le_div_iff₀ q]
  field_simp; linarith [(V.var i).le_ht b (t i)]

theorem eventually_hull_le (x : X.Over V.const V.field) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∀ᶠ t : ι → ℝ in atTop, V.hull X t (Λ * ∏ i, t i) ≤ (1 + ε) * ∏ i, t i := by
  obtain ⟨N, A, rfl, n, x, r⟩ := exists_rep x
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (mul_pos e r) (Λ + 2)
  obtain ⟨B, y, near, t⟩ := exists_many_sections x d
  filter_upwards [t.eventually_const_le (sub_lt_self _ d), eventually_ge_atTop 1] with t h big
  have p : 0 < ∏ i, t i := Finset.prod_pos fun i _ => one_pos.trans_le (big i)
  have s := sectionRankOn_supermodular (s := .univ) (a := t) (V.const_le n) y
  grw [sectionRankOn_le (A := N ⊔ B) (by inside)] at s
  rw [room_eq (zero_le_one.trans big)] at h s
  have k : V.hilbertOn .univ N B t ≤ (exc N B + δ) * ∏ i, t i := by rw [hilbertOn, exc]; linarith [(le_div_iff₀ p).1 h]
  rw [hull_sys n x (by positivity), div_le_iff₀ r]
  grw [hullOn_le (B := B) n (by positivity) (by simpa), k, excess_triangle₄ N A B, excess_le_dist₂ A B, excess_le_dist₂ B A, dist_comm B, near]
  linear_combination (∏ i, t i) * small

end Maass.Product
