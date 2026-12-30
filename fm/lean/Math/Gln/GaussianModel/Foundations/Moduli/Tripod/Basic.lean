import Gln.GaussianModel.Foundations.Moduli.Defs

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set
variable {Ω Ω' Ω'' : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {ε δ q : ℝ} {S : Set Site}

namespace Tripod

theorem map_lub {α β I : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] [Lattice β] [BoundedOrder β] [RankLattice β]
    [CompleteSpace β] {f : α → β} (c : Continuous f) (b : f ⊥ = ⊥) (s : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (Y : I → α) :
    f (Flag.lub Y) = Flag.lub fun i => f (Y i) :=
  tendsto_nhds_unique (((c.tendsto _).comp (Flag.tendsto_lub Y)).congr fun _ => Finset.apply_sup_eq_sup_comp f s b) (Flag.tendsto_lub _)

theorem eventually_on_chain [Sited Ω] {Y : ℝ → Ω.Sub ι} (h : Monotone Y ∨ Antitone Y) : ∀ᶠ S in Site.large, ∀ t, On S (Y t) := by
  have : Isometry fun X : range Y => rk X.1 := .of_dist_eq <| by
    rintro ⟨_, s, rfl⟩ ⟨_, t, rfl⟩
    have : Y s ≤ Y t ∨ Y t ≤ Y s := by rcases h with h | h <;> rcases le_total s t with l | l <;> simp [h l]
    rw [Subtype.dist_eq]; rcases this with l | l
    · rw [dist_of_le l, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (rk_mono l))]
    · rw [dist_comm (Y s), dist_of_le l, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (rk_mono l))]
  have := this.isEmbedding.secondCountableTopology
  obtain ⟨S, c, o⟩ := exists_on_of_separable (TopologicalSpace.IsSeparable.of_subtype (range Y))
  exact (Site.eventually_subset c).mono fun _ l t => On.mono (o _ ⟨t, rfl⟩) l

def flip (X : Ω.Sub (ι × κ)) : Ω.Sub (κ × ι) := X.reindex (.prodComm ..)

@[simp] theorem flip_inf (X Y : Ω.Sub (ι × κ)) : flip (X ⊓ Y) = flip X ⊓ flip Y := rfl
@[simp] theorem flip_sup (X Y : Ω.Sub (ι × κ)) : flip (X ⊔ Y) = flip X ⊔ flip Y := by simp only [flip, reindex_eq_map, Lin.Sub.map_sup]
@[simp] theorem flip_bot : flip (⊥ : Ω.Sub (ι × κ)) = ⊥ := by simp [flip, reindex_eq_map]
@[simp] theorem flip_left (X : Ω.Sub ι) : flip (X.left κ) = X.right κ := by ext; simp [flip]
@[simp] theorem flip_right (X : Ω.Sub ι) : flip (X.right κ) = X.left κ := by ext; simp [flip]
@[simp] theorem flip_tens (X : Ω.Sub ι) (Y : Ω.Sub κ) : flip (X.tens Y) = Y.tens X := by simp [tens, inf_comm]
theorem excess_flip₂ [Ranked Ω] (X Y : Ω.Sub (ι × κ)) : exc (flip X) (flip Y) = exc X Y := by rw [exc, ← flip_sup]; simp [flip, exc]

end Tripod
open Tripod

section
variable [Ranked Ω] [Complete Ω] [Ranked Ω'] [Complete Ω'] (y : ℝ → Ω.Sub ι) (z : ℝ → Ω.Sub κ) (t : ℝ)

theorem Tripod.map_total (j : Emb Ω Ω') : j (total y z t) = total (fun a => j (y a)) (fun a => j (z a)) t :=
  (map_lub j.continuous (by simp) (by simp) _).trans (by simp [total, tens])

theorem Tripod.flip_total : Tripod.flip (total y z t) = total z y t := by
  refine (map_lub (continuous_comap _) flip_bot flip_sup _).trans (le_antisymm ?_ ?_) <;>
    exact Flag.lub_le fun a => le_trans (by change _ ≤ _; simp [show ∀ X : Ω.Sub (ι × κ), X.comap (.pull (Equiv.prodComm ι κ)) = Tripod.flip X from fun _ => rfl, -Equiv.coe_prodComm])
      (Flag.le_lub _ ⟨t - a, by simp [a.2.1, a.2.2]⟩)

end

namespace Rough
variable {V : Rough Ω ι} {V' : Rough Ω κ}

omit [Finite ι] in
@[simp] theorem map_map (f : Ω.Sub ι → Ω'.Sub ι) (g : Ω'.Sub ι → Ω''.Sub ι) : (V.map f).map g = V.map fun X => g (f X) := rfl
omit [Finite ι] in
@[simp] theorem map_id : (V.map fun X => X) = V := rfl
omit [Finite ι] in
theorem map_rescale (f : Ω.Sub ι → Ω'.Sub ι) : (V.rescale q).map f = (V.map f).rescale q := rfl
omit [Finite ι] in
@[simp] theorem rescale_one : V.rescale 1 = V := by simp [rescale]
omit [Finite ι] in
@[simp] theorem rescale_rescale (q r : ℝ) : (V.rescale q).rescale r = V.rescale (q * r) := by simp [rescale, div_div, mul_comm]

theorem In.map {P : Class Ω} {Q : Class Ω'} {f} (h : V.In P) (l : ∀ X, P X → Q (f X)) : (V.map f).In Q :=
  ⟨l _ h.1, fun t => ⟨l _ (h.2 t).1, l _ (h.2 t).2.1, l _ (h.2 t).2.2⟩⟩
theorem In.on [Sited Ω] {T} (h : V.In (On S)) (l : S ⊆ T) : V.In (On T) := h.map (f := id) fun _ o => On.mono o l
theorem In.rescale {P : Class Ω} (h : V.In P) (q) : (V.rescale q).In P := ⟨h.1, fun _ => h.2 _⟩
theorem In.map_congr {P : Class Ω} {f g : Ω.Sub ι → Ω'.Sub ι} (h : V.In P) (e : ∀ X, P X → f X = g X) : V.map f = V.map g := by
  simp [Rough.map, e _ h.1, e _ (h.2 _).1, e _ (h.2 _).2.1, e _ (h.2 _).2.2]

theorem Valid.map {f : Ω.Sub ι → Ω'.Sub ι} (h : V.Valid) (m : Monotone f) : (V.map f).Valid :=
  ⟨h.unit_pos, m.comp h.mono, m.comp_antitone h.anti_x, m.comp_antitone h.anti_m,
    fun t => (m (h.zero_le t)).trans <| (m.map_inf_le ..).trans (inf_le_inf_right _ (m.map_inf_le ..)), fun t => (m (h.le t)).trans (m.map_inf_le ..)⟩

theorem Valid.rescale (h : V.Valid) (p : 0 < q) : (V.rescale q).Valid :=
  have m : Monotone fun t => t / q := monotone_id.div_const p.le
  ⟨div_pos h.unit_pos p, h.mono.comp m, h.anti_x.comp_monotone m, h.anti_m.comp_monotone m, fun _ => h.zero_le _,
    fun t => by simpa [Rough.rescale] using h.le _⟩

def Apart [Sited Ω] (V : Rough Ω ι) (V' : Rough Ω κ) : Prop := ∃ S, V.In (On S) ∧ V'.In (On Sᶜ)

section
variable [Sited Ω] [Sited Ω']

theorem Valid.eventually_on (h : V.Valid) : ∀ᶠ S in Site.large, V.In (On S) := by
  filter_upwards [GaussianFoundations.eventually_on V.zero, eventually_on_chain (.inl h.mono), eventually_on_chain (.inr h.anti_x),
    eventually_on_chain (.inr h.anti_m)] with S z a x m using ⟨z, fun t => ⟨a t, x t, m t⟩⟩

theorem Valid.exists_on (h : V.Valid) : ∃ S : Set Site, S.Countable ∧ V.In (On S) := Site.exists_large h.eventually_on

theorem Valid.exists_subset (h : V.Valid) (o : V.In (On S)) : ∃ T ⊆ S, T.Countable ∧ V.In (On T) :=
  let ⟨T, c, k⟩ := h.exists_on
  ⟨S ∩ T, inter_subset_left, c.mono inter_subset_right, On.inter o.1 k.1,
    fun t => ⟨On.inter (o.2 t).1 (k.2 t).1, On.inter (o.2 t).2.1 (k.2 t).2.1, On.inter (o.2 t).2.2 (k.2 t).2.2⟩⟩

theorem Apart.symm (h : V.Apart V') : V'.Apart V := let ⟨S, a, b⟩ := h; ⟨Sᶜ, b, by simpa⟩
theorem Apart.map (h : V.Apart V') (j : SitedFieldEmbedding Ω Ω') : (V.map (j ·)).Apart (V'.map (j ·)) :=
  h.imp fun _ h => ⟨h.1.map fun _ => j.on, h.2.map fun _ => j.on⟩
theorem Apart.rescale (h : V.Apart V') (q r) : (V.rescale q).Apart (V'.rescale r) := h.imp fun _ h => ⟨h.1.rescale q, h.2.rescale r⟩

theorem Valid.exists_apart (h : V.Valid) (h' : V'.Valid) : ∃ g, V.Apart (V'.map (perm g ·)) :=
  let ⟨S, c, o⟩ := h.exists_on; let ⟨_, c', o'⟩ := h'.exists_on; let ⟨g, d⟩ := Site.exists_disjoint c' c
  ⟨g, S, o, o'.map fun _ o => On.compl (On.image o g) d⟩

theorem Apart.exists_perm {g g'} (a : V.Apart V') (b : (V.map (perm g ·)).Apart (V'.map (perm g' ·))) (h : V.Valid) (h' : V'.Valid) :
    ∃ k, V.map (perm k ·) = V.map (perm g ·) ∧ V'.map (perm k ·) = V'.map (perm g' ·) := by
  obtain ⟨S, o, o'⟩ := a; obtain ⟨T, p, p'⟩ := b
  have key {ι : Type} [Finite ι] {V : Rough Ω ι} {S T g} (o : V.In (On S)) (p : (V.map (perm g ·)).In (On T)) : V.In (On (S ∩ g ⁻¹' T)) :=
    ⟨On.inter o.1 (on_perm.1 p.1), fun t => ⟨On.inter (o.2 t).1 (on_perm.1 (p.2 t).1), On.inter (o.2 t).2.1 (on_perm.1 (p.2 t).2.1),
      On.inter (o.2 t).2.2 (on_perm.1 (p.2 t).2.2)⟩⟩
  obtain ⟨A, l, c, r⟩ := h.exists_subset (key o p); obtain ⟨B, l', c', r'⟩ := h'.exists_subset (key o' p')
  obtain ⟨k, e, e'⟩ := Site.exists_glue₂ c c' g g' (disjoint_left.2 fun _ a b => (l' b).1 (l a).1)
    ((disjoint_compl_right (a := T)).mono (image_subset_iff.2 fun _ a => (l a).2) (image_subset_iff.2 fun _ a => (l' a).2))
  exact ⟨k, r.map_congr fun _ o => On.congr o e, r'.map_congr fun _ o => On.congr o e'⟩

end

variable [Tensor Ω] [Tensor Ω']

theorem Near.of_le (h : V.Near δ) (p : 0 < δ) (l : δ ≤ ε) : V.Near ε :=
  have s : Icc 0 ε⁻¹ ⊆ Icc 0 δ⁻¹ := by gcongr
  ⟨h.toValid, fun t x a y c z => (h.rk_near t (s x) a (s y) c (s z)).trans l⟩

theorem near_map (j : Emb Ω Ω') : (V.map (j ·)).Near ε ↔ V.Near ε := by
  refine ⟨fun ⟨⟨a, b, c, d, e, f⟩, r⟩ => ?_, fun h => ⟨h.toValid.map fun _ _ => j.mono, ?_⟩⟩
  · simp only [map, ← Hom.map_inf, Emb.le_iff, Emb.excess_hom_eq, Monotone, Antitone] at *; exact ⟨⟨a, b, c, d, e, f⟩, r⟩
  · simpa only [map, ← Hom.map_inf, Emb.excess_hom_eq] using h.rk_near

theorem Near.map (h : V.Near ε) (j : Emb Ω Ω') : (V.map (j ·)).Near ε := (near_map j).2 h

theorem div_mem (p : 0 < δ) (hq : 0 < q) (l : δ / q ≤ ε) {t} (m : t ∈ Icc 0 ε⁻¹) : t / q ∈ Icc 0 δ⁻¹ :=
  ⟨div_nonneg m.1 hq.le, by grw [m.2, ← l]; field_simp; rfl⟩

theorem Near.rescale (h : V.Near δ) (p : 0 < δ) (hq : 0 < q) (l : δ / q ≤ ε) (l' : δ * q ≤ ε) : (V.rescale q).Near ε := by
  refine ⟨h.toValid.rescale hq, fun t x a y c z => le_trans ?_ l'⟩
  grw [← h.rk_near _ (div_mem p hq l x) _ (div_mem p hq l y) _ (div_mem p hq l z)]
  rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq, sub_mul, max_mul_of_nonneg _ _ hq.le]
  simp only [Rough.rescale, zero_mul]; field_simp; rfl

variable [Complete Ω] [Complete Ω'] {G : ℝ → Ω.Sub (ι × κ)}

namespace IsGraph

theorem mono (h : IsGraph δ V V' G) (p : 0 < δ) (l : δ ≤ ε) : IsGraph ε V V' G :=
  have s : Icc 0 ε⁻¹ ⊆ Icc 0 δ⁻¹ := by gcongr
  ⟨h.1, fun t x c y => by grw [← l]; exact h.2 t (s x) c (s y)⟩

theorem map (h : IsGraph ε V V' G) (j : Emb Ω Ω') : IsGraph ε (V.map (j ·)) (V'.map (j ·)) fun c => j (G c) :=
  ⟨fun _ _ l => j.mono (h.1 l), by
    simpa only [Rough.map, ← map_total, bot_sup_eq, ← Lax.map_left, ← Lax.map_right, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq] using h.2⟩

theorem symm (h : IsGraph ε V V' G) : IsGraph ε V' V fun c => Tripod.flip (G c) :=
  ⟨fun _ _ l => Lin.Sub.comap_mono _ (h.1 l), fun t x c y => by
    have := h.2 t x c y; dsimp only at this ⊢
    rw [← excess_flip₂ (_ ⊓ _), ← excess_flip₂ (G c), ← excess_flip₂ (G c)] at this
    simpa only [flip_inf, flip_sup, flip_bot, flip_left, flip_right, flip_total, sup_comm (V.zero.right κ), mul_comm V.unit] using this⟩

theorem _root_.GaussianFoundations.Moduli.Tripod.total_div (y : ℝ → Ω.Sub ι) (z : ℝ → Ω.Sub κ) (t) (p : 0 < q) :
    total (fun a => y (a / q)) (fun a => z (a / q)) t = total y z (t / q) := by
  refine le_antisymm (Flag.lub_le fun a => le_trans ?_ (Flag.le_lub _ ⟨a / q, div_nonneg a.2.1 p.le, by grw [a.2.2]⟩))
    (Flag.lub_le fun a => le_trans ?_ (Flag.le_lub _ ⟨a * q, mul_nonneg a.2.1 p.le, (le_div_iff₀ p).1 a.2.2⟩)) <;> simp [sub_div, p.ne']

theorem rescale (h : IsGraph δ V V' G) (p : 0 < δ) (hq : 0 < q) (l : δ / q ≤ ε) (l' : δ * q ^ 2 ≤ ε) :
    IsGraph ε (V.rescale q) (V'.rescale q) fun c => G (c / q) := by
  refine ⟨h.1.comp_monotone (monotone_id.div_const hq.le), fun t x c y => ?_⟩
  obtain ⟨a, b, d⟩ := h.2 _ (div_mem p hq l x) _ (div_mem p hq l y)
  have e : max (t - c) 0 = max (t / q - c / q) 0 * q := by rw [max_mul_of_nonneg _ _ hq.le, zero_mul]; field_simp
  have u (r : ℝ) : r / (V.unit / q * (V'.unit / q)) = r / (V.unit * V'.unit) * q ^ 2 := by field_simp
  simp only [Rough.rescale, total_div _ _ _ hq, e, u]
  exact ⟨by linear_combination q ^ 2 * a + l', by linear_combination q ^ 2 * b + l', by linear_combination q ^ 2 * d + l'⟩

theorem close (h : IsGraph ε V V' G) (a : V.Apart V') (n : V.Near ε) (n' : V'.Near ε) : V.Close ε V' :=
  let ⟨S, o, o'⟩ := a; ⟨n, n', 1, S, G, o, by simpa, by simpa⟩

end IsGraph

namespace Close

theorem mono (h : V.Close δ V') (p : 0 < δ) (l : δ ≤ ε) : V.Close ε V' :=
  let ⟨g, S, G, o, o', k⟩ := h.graph; ⟨h.left.of_le p l, h.right.of_le p l, g, S, G, o, o', k.mono p l⟩

theorem exists_graph_perm {g g'} (h : V.Close ε V') (a : (V.map (perm g ·)).Apart (V'.map (perm g' ·))) :
    ∃ G, IsGraph ε (V.map (perm g ·)) (V'.map (perm g' ·)) G := by
  obtain ⟨f, S, G, o, o', k⟩ := h.graph
  obtain ⟨f', e, e'⟩ := Apart.exists_perm (g := g) (g' := g' * f⁻¹) ⟨S, o, o'⟩ (by simpa [perm_mul]) h.left.toValid (h.right.map _).toValid
  have := k.map (perm f'); rw [e, e'] at this; exact ⟨_, by simpa [perm_mul] using this⟩

theorem exists_graph (h : V.Close ε V') (a : V.Apart V') : ∃ G, IsGraph ε V V' G := by
  simpa using h.exists_graph_perm (g := 1) (g' := 1) (by simpa)

protected theorem perm (h : V.Close ε V') (g g') : (V.map (perm g ·)).Close ε (V'.map (perm g' ·)) := by
  obtain ⟨f, a⟩ := (h.left.map (perm g)).toValid.exists_apart (h.right.map (perm g')).toValid
  obtain ⟨G, k⟩ := h.exists_graph_perm (g := g) (g' := f * g') (by simpa [perm_mul] using a)
  obtain ⟨S, o, o'⟩ := a
  exact ⟨h.left.map _, h.right.map _, f, S, G, o, o', by simpa [perm_mul] using k⟩

theorem symm (h : V.Close ε V') : V'.Close ε V := by
  obtain ⟨g, S, G, o, o', k⟩ := h.graph
  simpa using (k.symm.close (.symm ⟨S, o, o'⟩) (h.right.map _) h.left).perm g⁻¹ 1

theorem map (h : V.Close ε V') (j : SitedFieldEmbedding Ω Ω') : (V.map (j ·)).Close ε (V'.map (j ·)) := by
  obtain ⟨g, S, G, o, o', k⟩ := h.graph
  simpa using ((k.map j.toEmb).close (.map ⟨S, o, o'⟩ j) (h.left.map _) ((h.right.map _).map _)).perm 1 g⁻¹

theorem rescale (h : V.Close δ V') (p : 0 < δ) (hq : 0 < q) (l : δ / q ≤ ε) (l' : δ * q ^ 2 ≤ ε) : (V.rescale q).Close ε (V'.rescale q) := by
  obtain ⟨g, S, G, o, o', k⟩ := h.graph
  have : δ * q ≤ ε := by
    rcases le_total q 1 with s | s
    · exact le_trans (by grw [s]; simp) l
    · exact le_trans (by gcongr; nlinarith) l'
  exact ⟨h.left.rescale p hq l this, h.right.rescale p hq l this, g, S, _, o.rescale q, o'.rescale q, k.rescale p hq l l'⟩

end Close

theorem close_comm : V.Close ε V' ↔ V'.Close ε V := ⟨.symm, .symm⟩

@[simp] theorem close_perm_left {g} : (V.map (perm g ·)).Close ε V' ↔ V.Close ε V' :=
  ⟨fun h => by simpa using h.perm g⁻¹ 1, fun h => by simpa using h.perm g 1⟩

@[simp] theorem close_perm_right {g} : V.Close ε (V'.map (perm g ·)) ↔ V.Close ε V' := by rw [close_comm, close_perm_left, close_comm]

theorem exists_rescale (p : 0 < ε) (hq : 0 < q) : ∃ δ > 0, δ / q ≤ ε ∧ δ * q ^ 2 ≤ ε :=
  ⟨min (ε * q) (ε / q ^ 2), by positivity, (div_le_iff₀ hq).2 (min_le_left ..), (le_div_iff₀ (by positivity)).1 (min_le_right ..)⟩

end Rough
end GaussianFoundations.Moduli
