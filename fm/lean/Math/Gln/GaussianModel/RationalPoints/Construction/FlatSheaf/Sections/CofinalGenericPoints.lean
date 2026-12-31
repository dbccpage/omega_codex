import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Defs
import Gln.GaussianModel.RationalPoints.Construction.Peeling.QuotientSections

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}

private theorem exists_net {α : Type*} {β : Type} (f : α → β) {l : Filter α} [l.NeBot] (h : comap f (map f l) ≤ l) {p : α → Prop} (e : ∀ᶠ a in l, p a) :
    ∃ (𝒱 : Ultrafilter β) (g : β → α), Tendsto g 𝒱 l ∧ ∀ b, p (g b) := by
  have (b : β) : ∃ a, p a ∧ ((∃ a, p a ∧ f a = b) → f a = b) := by
    by_cases k : ∃ a, p a ∧ f a = b
    exacts [k.imp fun _ k => ⟨k.1, fun _ => k.2⟩, e.exists.imp fun _ m => ⟨m, fun n => (k n).elim⟩]
  choose g m k using this
  refine ⟨.of (map f l), g, ((tendsto_comap_iff.2 (tendsto_id.congr' ?_)).mono_right h).mono_left (Ultrafilter.of_le _), m⟩
  exact eventually_map.2 (e.mono fun a h => (k _ ⟨a, h, rfl⟩).symm)

private def code (y : c.Point) (n : ℕ) : Set (L.Sub (Fin n)) := {X | y.Dom X}

private theorem comap_code : comap code (map code c.generic) ≤ c.generic := fun s m => by
  obtain ⟨P, a, n, h⟩ := c.eventually_iff.1 m
  refine ⟨code '' {y : c.Point | P ≤ y.Dom}, image_mem_map (c.eventually_iff.2 ⟨P, a, n, fun _ => id⟩), fun y ⟨y', l, e⟩ => h y fun ι _ X x => ?_⟩
  have : X.reindex (Finite.equivFin ι) ∈ code y _ := e ▸ l (P.reindex x)
  convert y.Dom.reindex (e := (Finite.equivFin ι).symm) this
  ext; simp

variable [c.Spectral] [c.spectrum.Growth]

private theorem exists_grids {p : Grid c → Prop} (e : ∀ᶠ g in Grid.thin c, p g) :
    ∃ (Γ : Type) (𝒱 : Ultrafilter Γ) (g : Γ → Grid c), Tendsto g 𝒱 (Grid.thin c) ∧ ∀ b, p (g b) := by
  let f (g : Grid c) := (code g.y, g.α)
  refine ⟨_, exists_net f (l := Grid.thin c) (le_inf (Tendsto.le_comap ?_) (Tendsto.le_comap ?_)) e⟩
  · refine (tendsto_comap_iff.2 ?_).mono_right comap_code
    exact (tendsto_map'_iff (f := Prod.fst) (g := f) |>.2 ((tendsto_map (f := code)).comp (Grid.tendsto_y (c := c)) :)).comp tendsto_comap
  · exact (tendsto_map'_iff (f := Prod.snd) (g := f) |>.2 Grid.tendsto_α).comp tendsto_comap

omit [c.Spectral] [c.spectrum.Growth] in
private theorem nonempty_sites (F : Axis c) : F.sites.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => by
  have p := F.width_pos
  have h := (On.indep_compl (F.on_T (w := F.width / 2) .rfl) (F.on_T (w := F.width / 2) (by simp [e]))).rk_inf
  have k := F.rk_T (half_le_self p.le)
  rw [max_eq_left (half_pos p).le] at k
  rw [inf_idem, show rk (F.T (F.width / 2)) = 2⁻¹ from mul_left_cancel₀ p.ne' k] at h
  norm_num at h

variable (c) in
theorem nonempty_polesAndGrids_of_countable {S : Set Site} (h : S.Countable) : Nonempty (PolesAndGrids c S) := by
  have (m : ℕ) : ∃ (b : Pole c) (T : Set Site), m ≤ b.order ∧ T ⊆ Sᶜ ∧ T.Countable ∧ On T b.B :=
    let ⟨b, l, T, s, n, e⟩ := ((Pole.tendsto_order.eventually_ge_atTop (m : ℝ)).and (Pole.eventually_on (c := c) h)).exists
    ⟨b, T, l, s, n, T, .rfl, n, e⟩
  choose b T l s n o using this
  choose F w d using fun m : ℕ => Axis.exists_wide c (h.union (n m)) ((b m).order + m + 2)
  obtain ⟨Γ, 𝒱, g, t, k⟩ := exists_grids (Grid.eventually_good.and <| (Grid.tendsto_ε.eventually_lt_const one_pos).and <|
    Grid.tendsto_y.eventually (eventually_countable_forall.2 fun m => c.eventually_dom (b m).alg))
  have sub (m) := Set.subset_iUnion (fun m => (F m).sites ∪ T m) m
  exact ⟨F, fun m => (b m).order + m + 1, b, Γ, 𝒱, g, ⋃ m, (F m).sites ∪ T m, Set.countable_iUnion fun m => (F m).countable.union (n m),
    Set.disjoint_iUnion_right.2 fun m => ((d m).mono_left Set.subset_union_left).union_right (Set.subset_compl_iff_disjoint_left.1 (s m)),
    fun m _ h => sub m (.inl h), fun _ => nonempty_sites _, fun m => On.mono (o m) fun _ h => ⟨sub m (.inr h), Set.disjoint_left.1 (d m) (.inr h)⟩,
    fun γ => (k γ).1, fun m γ => (k γ).2.2 m, fun m γ => by linarith [(k γ).2.1, l m, m.cast_nonneg (α := ℝ)], fun m => by linarith [w m],
    tendsto_atTop_mono l tendsto_natCast_atTop_atTop, tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop, t⟩

end GaussianFoundations.Points.Construction.Flat
