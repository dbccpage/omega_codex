import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.Defs
import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.KernelDetermination
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Basic
import Gln.GaussianModel.MaassForms.Descent.Limit.Normalisation
noncomputable section
namespace SteinbergForms.Variety
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P}
  (v : S.Var) {T : Frame Ω G P} {I : Type} {π : I → Cell G} {A : I → Ω.Sub Unit} {ε : ℝ} {Z : Set Site}

theorem Var.exists_copy_near [Finite I] (m : T ∈ v.frames) (h : NearIso v.const ε T.space (fun i => T.K v.pt (π i)) ⊤ A) :
    ∃ U, v.Copy T U ∧ ∀ i, dist (U.K v.pt (π i)) (A i) ≤ ε := by
  obtain ⟨Z, z, -, -, o, -⟩ := Descent.Limit.exists_sites ⊤ ⊤ A A
  obtain ⟨B, b, n, d⟩ := Maass.Copying.exists_infinite (T.countable.union z)
  obtain ⟨Q, Q', Θ, q, q', t, w⟩ := h.exists_witness (T.countable.union z) ⟨On.inl T.on_space, fun _ => On.inl (T.on_K ..)⟩
    ⟨Class.top _, fun i => On.inr (o i)⟩ n d
  have all := (T.countable.union z).union b
  have d' := (Set.disjoint_union_left.1 d).1
  obtain ⟨V, copy, -, sites, space, K⟩ := Frame.IsCopy.exists_image (T := T.times Q w.ne.1 b q d') w.iso all t
  rw [top_inf_eq] at space
  obtain ⟨c, k, new⟩ := v.rich.exists_cancel (Class.bot _) w.mem.2.1 w.ne.2.bot_lt b (Class.bot _) q' (V.countable.union z)
  obtain ⟨U, copy', -, -, e⟩ := Frame.IsCopy.exists_down c b space.le (Set.disjoint_union_right.1 new).1
  have e' (x ψ) : U.K x ψ = c.down (V.K x ψ) := e (.K x ψ)
  refine ⟨U, ⟨((Frame.IsCopy.times ..).trans copy).trans copy', (e .space).trans (by simpa [space] using c.down_source (κ := Unit)), fun ψ => ?_⟩,
    fun i => ?_⟩
  · have a := (v.values_relImage w.mem.2.2 ((v.values_K m ψ).inf (v.values_const w.mem.1))).sup
      (v.values_const (v.const.toClass.pow (κ := Unit) (Class.bot _)))
    simp only [e', K]
    exact (((Tracks.finsetInf (fun _ => a.comap _) _).comap _).inf (v.values_const k.along)).map _
  · have a := o i; have u := V.on_K v.pt (π i)
    have f : c.down (A i ⊓ Q') = A i := by simpa [c.down_off (Y := A i) (by sites)] using c.down_inf_source (A i)
    rw [e', ← f]
    refine (c.dist_down_le (by sites) (Class.inf _ (by sites) (c.off_new q'))).trans ((div_le_iff₀ c.pos).2 ?_)
    simpa [K, ← w.rk_eq] using w.near i

namespace Var.Copy
variable {v} {U U' : Frame Ω G P}

theorem turn {Θ} (h : v.Copy T U) (p : IsPacking Θ) (c : v.const Θ) : ∃ U', v.Copy T U' ∧ ∀ x ψ, U'.K x ψ = turn Θ (U.K x ψ) := by
  obtain ⟨Z, z, o⟩ := exists_on Θ
  obtain ⟨V, k, -, -, s, e⟩ := Frame.IsCopy.exists_image (T := U) (N := ⊤) (by rw [h.space]; exact Descent.Limit.isPacking_iff.1 p) z o
  exact ⟨V, ⟨h.copy.trans k, s, fun ψ => by simpa only [e] using v.values_relImage c (h.values ψ)⟩, by simp [e, Descent.Limit.turn_unit]⟩

theorem move (h : v.Copy T U) (g) : v.Copy T (U.move g) := ⟨h.copy.trans (.move U g), by simp [h.space], fun ψ => (h.values ψ).copy g⟩

variable {J : Type*} {l : Filter J} {U U' : J → Frame Ω G P} (m : T ∈ v.frames) (d : ∀ᶠ α in G.thin, ∀ ε > 0, ∃ i, (π i).areaDist α < ε)
  (c : ∀ j, v.Copy T (U j)) (c' : ∀ j, v.Copy T (U' j)) (t : ∀ i, Tendsto (fun j => (U j).K v.pt (π i)) l (𝓝 (A i)))
  (t' : ∀ i, Tendsto (fun j => (U' j).K v.pt (π i)) l (𝓝 (A i)))
include m d c c' t t'

theorem below (ψ) : Below l U U' ψ := by
  refine .of_thin (v.subset m) (fun j => ⟨(c j).copy, (c j).space⟩) (fun j => ⟨(c' j).copy, (c' j).space⟩) ?_ ψ
  filter_upwards [d, S.thin_fits (v.subset m)] with α d f ε e
  have w := G.vol_pos T.width_pos
  obtain ⟨i, d⟩ := d (ε / 3 * G.vol T.width) (by positivity)
  have fits {U} (c : v.Copy T U) : S.full.Fits U α := ⟨⟨T, f.mem, c.copy⟩, f.small, f.wide.trans c.copy.width.ge⟩
  have near {U} (c : v.Copy T U) : dist (U.K v.pt (π i)) (U.K v.pt α) ≤ ε / 3 :=
    (U.dist_K_le ..).trans (c.copy.unit_of_top c.space ▸ (inv_mul_le_iff₀' (by positivity)).2 d.le)
  filter_upwards [((t i).dist (t' i)).eventually (ge_mem_nhds (show _ < ε / 3 by simpa))] with j h x
  refine (excess_le_of_tendsto (fits (c j)) (fits (c' j)) ((v.tendsto_excess₂ ((c j).values α) ((c' j).values α)).mono_left
    (comap_id.symm.trans (Ext.ofFull S).comap_generic).le) x).trans ((excess_le_dist₂ ..).trans ?_)
  linarith [near (c j), near (c' j), dist_triangle ((U j).K v.pt (π i)) ((U' j).K v.pt (π i)) ((U' j).K v.pt α),
    dist_triangle_left ((U j).K v.pt α) ((U' j).K v.pt α) ((U j).K v.pt (π i))]

theorem eventually_dist (ψ) (e : 0 < ε) : ∀ᶠ j in l, ∀ x, dist ((U j).K x ψ) ((U' j).K x ψ) < ε := by
  filter_upwards [below m d c c' t t' ψ (ε / 3) (by positivity), below m d c' c t' t ψ (ε / 3) (by positivity)] with j a b x
  rw [dist_eq_excess_add_excess]; linarith [a x, b x]

end Var.Copy

theorem Var.exists_copy (m : T ∈ v.frames) (d : ∀ᶠ α in G.thin, ∀ ε > 0, ∃ i, (π i).areaDist α < ε) (c : Z.Countable) (o : ∀ i, On Z (A i))
    (h : ∀ s : Finset I, ∀ ε > 0, ∃ U, v.Copy T U ∧ ∀ i ∈ s, dist (U.K v.pt (π i)) (A i) ≤ ε) :
    ∃ U, v.Copy T U ∧ U.sites = Z ∧ ∀ i, U.K v.pt (π i) = A i := by
  classical
  choose U k h using fun j : Finset I × ℕ => h j.1 (1 / (j.2 + 1)) (by positivity)
  have t (i) : Tendsto (fun j => (U j).K v.pt (π i)) atTop (𝓝 (A i)) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_ge_atTop ({i}, 0)).mono fun j l => h j i (by simpa using l.1))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_snd.mono_left (prod_atTop_atTop_eq (α := Finset I) (β := ℕ)).ge))
  have cauchy (ψ) : UniformCauchySeqOn (fun j x => (U j).K x ψ) atTop .univ := fun s n =>
    have ⟨ε, e, h⟩ := Metric.mem_uniformity_dist.1 n
    (Copy.eventually_dist m d (fun j : _ × _ => k j.1) (fun j => k j.2) (fun i => (t i).comp tendsto_fst) (fun i => (t i).comp tendsto_snd) ψ e).mono
      fun _ a x _ => h (a x)
  choose K lim using fun x ψ => cauchySeq_tendsto_of_complete ((cauchy ψ).cauchySeq (Set.mem_univ x))
  have w := G.vol_pos T.width_pos
  let V : Frame Ω G P :=
    { space := ⊤, K, width := T.width, unit := (G.vol T.width)⁻¹, sites := Z, width_pos := T.width_pos, unit_pos := by positivity, countable := c
      on_space := Class.top _
      on_K x ψ := (on_iff c).2 fun g f => eq_of_forall_dist_le fun ε e => by
        have p := (perm g : Emb Ω Ω).continuous (ι := Unit)
        exact le_of_tendsto (((p.tendsto _).comp (lim x ψ)).dist (lim x ψ)) ((Copy.eventually_dist m d (fun j => (k j).move g) k
          (fun i => (p.tendsto' _ _ ((on_iff c).1 (o i) g f)).comp (t i)) t ψ e).mono fun _ h => (h x).le)
      rk_space := by simp [w.ne']
      K_zero x := tendsto_nhds_unique (lim x 0) (by simp [Frame.K_zero, (k _).space])
      K_sup x ψ φ := tendsto_nhds_unique (lim ..) (by simpa only [Frame.K_sup] using (lim x ψ).inf_nhds (lim x φ))
      K_smul g x ψ := tendsto_nhds_unique (lim ..) (by simpa only [Frame.K_smul] using lim x (ψ.about g))
      exc_le x ψ φ l := by
        rw [excess_eq_rank_sub_rank_inf₂]
        have r (X : Ω.Sub Unit) := (by fun_prop : Continuous fun X : Ω.Sub Unit => rk X).tendsto X
        refine le_of_tendsto' (((r _).comp (lim x ψ)).sub ((r _).comp ((lim x ψ).inf_nhds (lim x φ)))) fun j => ?_
        simpa only [excess_eq_rank_sub_rank_inf₂, Function.comp, (k j).copy.unit_of_top (k j).space] using (U j).exc_le x l }
  refine ⟨V, ⟨.of_tendsto (.of_forall fun j => (k j).copy) rfl (by simp [(k _).space, V]) lim, rfl, fun ψ => .of_near fun ε e => ?_⟩, rfl,
    fun i => tendsto_nhds_unique (lim ..) (t i)⟩
  obtain ⟨j, h⟩ := (Metric.tendstoUniformlyOn_iff.1 ((cauchy ψ).tendstoUniformlyOn_of_tendsto fun x _ => lim x ψ) ε e).exists
  exact ⟨_, _, (k j).values ψ, h _ trivial, .of_forall fun x => h x trivial⟩

end SteinbergForms.Variety
