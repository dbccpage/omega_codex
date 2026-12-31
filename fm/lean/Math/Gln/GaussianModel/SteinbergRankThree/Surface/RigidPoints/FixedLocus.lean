import Gln.GaussianModel.SteinbergRankThree.Surface.RigidPoints.Defs
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.Variety.Systems
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {T T' : Frame Ω G P}
  {ψ θ E β : Profile G} {γ : G} {x y : P}

namespace Rigidity

theorem exists_thin {p : Profile G → Prop} (h : ∀ᶠ α in thin G, p α) : ∃ α : Profile G, 0 < α 1 ∧ p α := by
  obtain ⟨V, n, δ, d, h⟩ := eventually_thin.1 h
  obtain ⟨ψ, a, b, r⟩ := exists_profile_nhds n
  have o : 0 < (δ • ψ) 1 := by simpa [a.self_of_nhds]
  exact ⟨_, o, h _ (DFunLike.ne_iff.2 ⟨1, o.ne'⟩) (fun g m => b (right_ne_zero_of_mul m)) fun g => by simpa [d, d.le] using r g⟩

theorem exists_inside (p : 0 < ψ 1) : ∃ φ : Profile G, 0 < φ 1 ∧ φ.Inside ψ := ⟨_, by simpa, ψ.inside_lower (half_pos p)⟩

theorem thin_inside (p : 0 < ψ 1) : ∀ᶠ α : Profile G in thin G, α.Inside ψ :=
  let ⟨_, q, i⟩ := exists_inside p; (thin_le_profile q).mono fun _ l => i.mono l le_rfl

theorem thin_le_family {h : G × G → G} (p : 0 < ψ 1) (c : Continuous h) {d} (e : h (1, d) = 1) :
    ∀ᶠ q : Profile G × G in thin G ×ˢ 𝓝 d, ∀ v, q.1 v ≤ ψ (h (v, q.2)) := by
  obtain ⟨V, v, U, u, k⟩ := mem_nhds_prod_iff.1
    (((ψ.continuous.comp c).tendsto' (1, d) (ψ 1) (congrArg ψ e)).eventually_const_le (half_lt_self p))
  filter_upwards [((thin_support v).and (thin_le (half_pos p))).prod_mk u] with q ⟨⟨a, b⟩, m⟩ g
  obtain z | z := eq_or_ne (q.1 g) 0
  · simp [z]
  · exact (b g).trans (k (a := (g, q.2)) ⟨a (subset_tsupport _ z), m⟩)

theorem excess_space_kernel_pos (f : S.Fits T ψ) (z : ψ ≠ 0) (x) : 0 < exc T.space (T.K x ψ) := S.exc_K f x ▸ mul_pos T.unit_pos (area_pos.2 z)

def late (F : S.Ground) : Filter (Frame Ω G P) where
  sets := {s | ∃ (w : ℝ) (Z : Set Site), Z.Countable ∧ ∀ T ∈ F.frames, w ≤ T.width → Disjoint T.sites Z → T ∈ s}
  univ_sets := ⟨0, ∅, by simp⟩
  sets_of_superset := fun ⟨w, Z, c, h⟩ l => ⟨w, Z, c, fun T m a b => l (h T m a b)⟩
  inter_sets := fun ⟨w, Z, c, h⟩ ⟨w', Z', c', h'⟩ => ⟨max w w', Z ∪ Z', c.union c', by simp +contextual [h, h']⟩

variable (F : S.Ground)

instance : (late F).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨w, _, c, h⟩ =>
  let ⟨T, m, e, d⟩ := F.exists_frame_off c (w := max w 1) (by positivity); ⟨T, h T m (by simp [e]) d⟩

theorem eventually_mem_frames₂ : ∀ᶠ T in late F, T ∈ F.frames := ⟨0, ∅, by simp +contextual⟩

theorem eventually_le_width (w : ℝ) : ∀ᶠ T in late F, w ≤ T.width := ⟨w, ∅, by simp⟩

theorem eventually_disjoint_sites₂ {Z : Set Site} (c : Z.Countable) : ∀ᶠ T in late F, Disjoint T.sites Z := ⟨0, Z, c, by simp⟩

theorem eventually_on_compl_sites₂ (C : Ω.Sub Unit) : ∀ᶠ T in late F, On T.sitesᶜ C :=
  let ⟨_, c, o⟩ := exists_on C; (eventually_disjoint_sites₂ F c).mono fun _ => On.compl o

theorem eventually_fits_of_tsupport_subset (s : tsupport ψ ⊆ S.nhd) : ∀ᶠ T in late F, S.Fits T ψ :=
  ⟨_, ∅, Set.countable_empty, fun _ m w _ => ⟨F.subset m, s, w⟩⟩

def locus (T T' : Frame Ω G P) (γ : G) (β : Profile G) : Ω.Sub Unit := T.D T' β ⊔ T.D (T'.translate γ) β

end Rigidity
open Rigidity

theorem Surface.Apart.all (a : S.Apart x y) (m : T ∈ S.frames) : ∀ᶠ α in thin G, T.K x α ⊔ T.K y α = T.space := by
  obtain ⟨L, n, d, h⟩ : ∃ L ∈ S.frames, Disjoint T.sites L.sites ∧ ∀ᶠ α in thin G, L.K x α ⊔ L.K y α = L.space := by
    obtain ⟨L, n, h⟩ := a
    obtain ⟨g, d⟩ := Site.exists_disjoint L.countable T.countable
    exact ⟨_, S.move_mem n g, d, h.mono fun α e => by simp [← e]⟩
  obtain ⟨φ, p, e⟩ := exists_thin h
  obtain ⟨β, p, i, f, f'⟩ := exists_thin ((thin_inside p).and ((S.thin_fits m).and (S.thin_fits n)))
  obtain ⟨χ, p, j⟩ := exists_inside p
  filter_upwards [i.margin_right, j.inGraphs, S.thin_fits m] with α a b c
  have k (z) : T.space ⊓ L.K z φ ≤ T.D L β ⊔ T.K z α ⊓ L.space := T.K_zero z ▸ S.le_D_sup f f' d c z (by simpa)
  have l : T.space ⊓ L.space ≤ T.K x α ⊔ T.K y α ⊔ L.K x χ := by
    have := T.D_le_box L x b
    rw [← e, (On.indep T.on_space (L.on_K ..) d).inf_sup (On.indep T.on_space (L.on_K ..) d)]
    have u := k x; have v := k y
    unfold Frame.box at this; order
  rw [← excess_eq_zero₂, excess_inf_sup_of_on_compl₂ T.on_space (Class.sup _ (T.on_K ..) (T.on_K ..)) (On.compl L.on_space d) (On.compl (L.on_K ..) d),
    mul_eq_zero_iff_right (excess_space_kernel_pos (f'.mono j.le) (DFunLike.ne_iff.2 ⟨1, p.ne'⟩) x).ne', excess_eq_zero₂] at l
  exact l.antisymm' (by simp)

namespace Rigidity

theorem eventually_apart (m : T ∈ S.frames) {d : G} (a : S.Apart (d • x) (γ • d • x)) :
    ∀ᶠ q : Profile G × G in thin G ×ˢ 𝓝 d, T.K (q.2 • x) q.1 ⊔ (T.translate γ).K (q.2 • x) q.1 = T.space := by
  obtain ⟨φ, p, e⟩ := exists_thin (a.all m)
  filter_upwards [thin_le_family (h := fun q => q.1 * q.2 * d⁻¹) (d := d) p (by fun_prop) (by simp),
    thin_le_family (h := fun q => γ * q.1 * q.2 * (γ * d)⁻¹) (d := d) p (by fun_prop) (by simp [mul_assoc])] with q u v
  refine le_antisymm (by simp) ?_
  rw [← e, smul_smul, Frame.translate_K]
  simp only [T.K_smul]
  gcongr <;> refine le_def.2 fun g => ?_
  · simpa using u (g * q.2⁻¹)
  · simpa using v (γ⁻¹ * (g * q.2⁻¹))

theorem le_locus (F : S.Ground) (m : T' ∈ S.frames) (l : θ ≤ E) (a : ∀ d ∈ tsupport (E - θ : Profile G), S.Apart (d • x) (γ • d • x)) :
    ∀ᶠ β in thin G, ∀ᶠ T in late F, T.K x θ ⊓ T'.space ≤ locus T T' γ β ⊔ T.K x E ⊓ T'.space := by
  obtain ⟨s, t, O, o, h⟩ := mem_prod_iff.1 ((E - θ).hasCompactSupport.isCompact.mem_prod_nhdsSet_of_forall fun d k => eventually_apart m (a d k))
  obtain ⟨V, v, sub⟩ := compact_open_separated_mul_left (E - θ).hasCompactSupport.isCompact isOpen_interior (subset_interior_iff_mem_nhdsSet.2 o)
  obtain ⟨φ, p, t⟩ := exists_thin t
  obtain ⟨c, cover⟩ : ∃ c : Finset G, tsupport E ⊆ (c : Set G) * S.nhd := by
    classical
    obtain ⟨c, k⟩ := compact_covered_by_mul_left_translates E.hasCompactSupport.isCompact ⟨1, mem_interior_iff_mem_nhds.2 S.nhd_mem⟩
    exact ⟨c⁻¹, fun u e => let ⟨g, a, b⟩ := Set.mem_iUnion₂.1 (k e); ⟨g⁻¹, by simpa, _, b, by simp⟩⟩
  filter_upwards [thin_inside p, S.thin_fits m] with β i f'
  filter_upwards [eventually_fits_of_tsupport_subset F f'.small, eventually_disjoint_sites₂ F T'.countable, eventually_le_width F (S.bound * (c.card * E.peak))] with T f d w
  refine thin_layer_induction (p := fun A => T.K x θ ⊓ T'.space ≤ locus T T' γ β ⊔ T.K x A ⊓ T'.space) l le_sup_right ?_
  filter_upwards [i.margin_right, thin_ne_zero, thin_support (inv_mem_nhds_one G v)] with α margin z small A u lo hi ih
  obtain ⟨g, z⟩ := DFunLike.ne_iff.1 z
  have e : T'.K (u • x) φ ⊔ (T'.translate γ).K (u • x) φ = T'.space := by
    refine h (a := (φ, u)) ⟨t, interior_subset (sub ⟨g⁻¹, small (subset_tsupport _ z), g * u, subset_tsupport _ (apply_pos.1 ?_), by simp⟩)⟩
    have b : A (g * u) + α g ≤ E (g * u) := by simpa using le_def.1 hi (g * u)
    exact lt_max_of_lt_left (by linarith [le_def.1 lo (g * u), apply_pos.2 z])
  have k {L} (f' : S.Fits L β) (d : Disjoint T.sites L.sites) : T.K x A ⊓ L.K (u • x) φ ≤ T.D L β ⊔ T.K x (A + α.about u) ⊓ L.space := by
    have := S.bound_pos
    rw [L.K_smul]
    exact S.le_D_sup_of_cover f f' d c ((tsupport_subset hi).trans cover) (le_trans (by gcongr) w) x (by simpa using margin_about margin u)
  refine ih.trans (sup_le le_sup_left ?_)
  conv_lhs => rw [← e, (Frame.indep_K d ..).inf_sup (Frame.indep_K (T' := T'.translate γ) d ..)]
  exact sup_le ((k f' d).trans (sup_le_sup_right le_sup_left _)) ((k (f'.translate γ) d).trans (sup_le_sup_right le_sup_right _))

theorem locus_le_box (e : γ • x = x) (p : 0 < β 1) (T T' : Frame Ω G P) : ∀ᶠ t in thin G, locus T T' γ β ≤ T.box T' x t t := by
  obtain ⟨φ, p, i⟩ := exists_inside p
  filter_upwards [i.inGraphs, thin_le_profile p, thin_le_profile (ψ := (γ • φ).about γ⁻¹) (by simpa)] with t a b c
  refine sup_le ((T.D_le_box T' x a).trans (by gcongr)) ((T.D_le_box _ x a).trans (sup_le_sup_left (inf_le_inf_left _ ?_) _))
  simpa [← T'.K_smul, inv_smul_eq_iff.2 e.symm] using T'.K_anti x c

end Rigidity
end SteinbergRankThree
