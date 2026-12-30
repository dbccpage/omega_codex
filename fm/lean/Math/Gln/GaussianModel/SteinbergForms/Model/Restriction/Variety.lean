import Gln.GaussianModel.SteinbergForms.Model.Restriction.OpenSubgroupCells
import Gln.GaussianModel.SteinbergForms.Variety.FunctionField

noncomputable section

namespace SteinbergForms.OpenHom
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
open scoped Pointwise

variable {H G : DimGroup} (f : OpenHom H G) {Ω : Lin} [Tensor Ω] {P : Type} [MulAction G P] {ψ : Cell H}

@[simps] def frames (S : Frames Ω G P) : Frames Ω H (f.Points P) := ⟨f.frame '' S.frames, S.bound, f ⁻¹' S.nhd⟩

section
variable {f} {S : Frames Ω G P} {U : Frame Ω H (f.Points P)}

theorem of_fits (h : (f.frames S).Fits U ψ) : ∃ T, f.frame T = U ∧ S.Fits T (f.push ψ) := by
  obtain ⟨T, m, rfl⟩ := h.mem
  exact ⟨T, rfl, m, by simpa using h.small, by simpa using h.wide⟩

theorem exists_fits (n : S.nhd ⊆ f.range) {T ψ} (h : S.Fits T ψ) : ∃ φ, f.push φ = ψ ∧ (f.frames S).Fits (f.frame T) φ := by
  obtain ⟨φ, rfl⟩ : ∃ φ, f.push φ = ψ := ⟨_, f.push_pull fun _ _ m => n (h.small (Cell.mem_supp m))⟩
  exact ⟨φ, rfl, ⟨T, h.mem, rfl⟩, by simpa using h.small, by simpa using h.wide⟩

theorem of_isStar {ι} [Fintype ι] {M} {α : ι → Cell H} (s : (f.frames S).IsStar U M α) :
    ∃ (T : _) (L : ι → _), f.frame T = U ∧ (fun i => f.frame (L i)) = M ∧ S.IsStar T L fun i => f.push (α i) := by
  obtain ⟨T, m, rfl⟩ := s.mem
  choose L e h using fun i => of_fits (s.fits i)
  obtain rfl := funext e
  exact ⟨T, L, rfl, rfl, m, by simpa using s.wide, h, s.root, s.leaves⟩

end

include f in
theorem vol_eq : H.vol = G.vol := by ext; simp only [DimGroup.vol, f.m_eq]

variable [Complete Ω] (S : Variety Ω G P) (n : S.nhd ⊆ f.range)

def variety : Variety Ω H (f.Points P) where
  toFrames := f.frames S.toFrames
  one_le_bound := S.one_le_bound
  nhd_mem := f.isOpenEmbedding.continuous.tendsto' 1 1 (map_one _) S.nhd_mem
  compact_nhd := f.isClosedEmbedding.isCompact_preimage S.compact_nhd
  exists_frame p := have ⟨T, m, w⟩ := S.exists_frame p; ⟨_, ⟨T, m, rfl⟩, w⟩
  translate_mem := by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, S.translate_mem m _, (f.frame_translate T g).symm⟩
  move_mem := by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, S.move_mem m g, rfl⟩
  exc_K h x := by obtain ⟨T, rfl, u⟩ := of_fits h; simpa using S.exc_K u (f.pt x)
  le_layer h h' d x _ _ _ _ l i k := by
    obtain ⟨T, rfl, u⟩ := of_fits h; obtain ⟨T', rfl, v⟩ := of_fits h'
    rw [frame_D]
    refine S.le_layer u v d (f.pt x) (f.push_mono l) (by simpa [← push_sub]) fun _ _ c b p q r => ?_
    obtain ⟨u, y, rfl⟩ := f.mem_push.1 p
    obtain ⟨v, z, rfl⟩ := f.mem_push.1 r
    exact f.apply_mem_push.2 (k u v c b y (by simpa using q) z)
  le_D_sup_of_cover h h' d s c w x k := by
    obtain ⟨T, rfl, u⟩ := of_fits h; obtain ⟨T', rfl, v⟩ := of_fits h'
    rw [frame_D]
    refine S.le_D_sup_of_cover u v d (s.map ⟨f, f.isOpenEmbedding.injective⟩) ?_ (by simpa using w) (f.pt x) (f.push_sub .. ▸ f.margin_push k)
    rw [supp_push, Set.image_subset_iff]
    intro _ m
    obtain ⟨a, p, b, q, rfl⟩ := c m
    exact ⟨f a, Finset.mem_map_of_mem _ p, f b, q, by simp⟩
  grids {ψ} s := (S.grids (ψ := f.push ψ) (by simpa using s)).imp fun δ => .imp_right <| .imp fun w h t p => Set.forall_mem_image.2 fun T m l =>
    let ⟨n, a, b⟩ := h t p T m l
    ⟨n, f.vol_eq ▸ a, fun ε e => let ⟨x, c⟩ := b ε e; ⟨fun j => f.pt.symm (x j), by simpa [← push_scale] using c⟩⟩
  connected := by
    rintro _ ψ ⟨T, m, rfl⟩ z x
    simpa [push_smul] using S.connected (ψ := f.push ψ) m (by simpa only [← Cell.peak_pos, peak_push] using z) (f.pt x)
  star_le s := by obtain ⟨T, L, rfl, rfl, u⟩ := of_isStar s; simpa [f.vol_eq] using S.star_le u
  lists w₀ w α p q ε e := by
    obtain ⟨N, β, a, b, h⟩ := S.lists w₀ w (fun i => f.push (α i)) p q ε e
    obtain ⟨β, rfl⟩ : ∃ γ : Fin N → _, (fun j => f.push (γ j)) = β := ⟨_, funext fun j => f.push_pull fun _ _ m => n ((a j).1 (Cell.mem_supp m))⟩
    refine ⟨N, β, by simpa using a, by simpa [f.vol_eq] using b, fun t r U M s => ?_⟩
    obtain ⟨T, L, rfl, rfl, u⟩ := of_isStar s
    intro c d
    obtain ⟨x, l⟩ := h t r T L (by simpa only [push_scale] using u) c d
    exact ⟨fun j => f.pt.symm (x j), by simpa [f.vol_eq, ← push_scale] using l⟩
  boxed w w' ψ ε p := by
    obtain ⟨N, A, B, i, h⟩ := S.boxed w w' (f.push ψ) ε p
    choose A B g i e using fun j => f.exists_box Ω P (i j)
    refine ⟨N, A, B, i, fun t r _ _ a b d c c' => ?_⟩
    obtain ⟨T, rfl, u⟩ := of_fits a; obtain ⟨T', rfl, v⟩ := of_fits b
    rw [push_scale] at u v
    obtain ⟨x, l⟩ := h t r T T' u v d c c'
    exact ⟨fun j => f.pt.symm (g j • x j), by simpa [push_scale, e] using l⟩

@[simp] theorem variety_toFrames : (f.variety S n).toFrames = f.frames S.toFrames := rfl

theorem generic_eq : (f.variety S n).generic = S.generic.comap f.pt := by
  simp only [Variety.generic, comap_iInf, comap_principal]
  refine le_antisymm (iInf_mono fun N => le_iInf₂ fun T ψ => le_iInf fun h => ?_) (iInf_mono fun N => le_iInf₂ fun U ψ => le_iInf fun h => ?_)
  · choose φ e k using fun i => exists_fits n (h i)
    obtain rfl := funext e
    exact iInf₂_le_of_le (fun i => f.frame (T i)) φ (iInf_le_of_le k le_rfl)
  · choose T e k using fun i => of_fits (h i)
    obtain rfl := funext e
    exact iInf₂_le_of_le T (fun i => f.push (ψ i)) (iInf_le_of_le k le_rfl)

theorem tendsto_pt : Tendsto f.pt (f.variety S n).generic S.generic := (f.generic_eq S n).le |> tendsto_iff_comap.2
theorem tendsto_pt_symm : Tendsto f.pt.symm S.generic (f.variety S n).generic := by simpa [generic_eq] using tendsto_id

variable {S} (v : S.Var) {ι : Type} [Finite ι] {A : Ω.Sub ι}

@[simps pt] def var : (f.variety S n).Var where
  const := v.const
  frames := f.frame '' v.frames
  rich := v.rich
  subset := Set.image_mono v.subset
  exists_frame p := have ⟨T, m, w⟩ := v.exists_frame p; ⟨_, ⟨T, m, rfl⟩, w⟩
  translate_mem := by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, v.translate_mem m _, (f.frame_translate T g).symm⟩
  move_mem := by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, v.move_mem m g, rfl⟩
  const_space := by rintro _ ⟨T, m, rfl⟩; exact v.const_space m
  const_D := by
    rintro _ _ ψ ⟨T, m, rfl⟩ ⟨T', m', rfl⟩ d a b
    rw [frame_D]
    exact v.const_D m m' d ⟨v.subset m, by simpa using a.small, by simpa using a.wide⟩ ⟨v.subset m', by simpa using b.small, by simpa using b.wide⟩
  pt := f.pt.symm v.pt
  generic ι _ U ψ X m c := by
    choose T m e using m
    obtain rfl := funext e
    exact (v.generic ι T (fun i => f.push (ψ i)) X m c).comp (f.tendsto_pt S n)

@[simp] theorem var_const : (f.var n v).const = v.const := rfl
@[simp] theorem var_frames : (f.var n v).frames = f.frame '' v.frames := rfl

theorem values_iff {Y : P → Ω.Sub ι} : (f.var n v).Values A (fun x => Y (f.pt x)) ↔ v.Values A Y := by
  refine ⟨fun h => .of_near fun ε p => ?_, fun h => .of_near fun ε p => ?_⟩
  · obtain ⟨N, U, ψ, R, m, c, a, b⟩ := Variety.Var.exists_expr_values _ h p
    choose T k e using fun i => (m i).1
    obtain rfl := funext e
    exact ⟨_, _, v.values_relImage c (v.values_block k fun i => f.push (ψ i)), a, (f.tendsto_pt_symm S n).eventually b⟩
  · obtain ⟨N, T, ψ, R, m, c, a, b⟩ := v.exists_expr_values h p
    choose φ e _ using fun i => exists_fits n (m i).2
    obtain rfl := funext e
    exact ⟨_, _, (f.var n v).values_relImage c ((f.var n v).values_block (T := fun i => f.frame (T i)) (fun i => ⟨_, (m i).1, rfl⟩) φ), a,
      (f.tendsto_pt S n).eventually b⟩

@[simp] theorem var_field : (f.var n v).field = v.field := SubField.ext fun _ _ X =>
  ⟨fun m => (Variety.Var.exists_values _ m (on_univ X)).elim fun Y h => v.field_of_values ((f.values_iff n v (Y := fun x => Y (f.pt.symm x))).1 h.1),
    fun m => (v.exists_values m (on_univ X)).elim fun _ h => Variety.Var.field_of_values _ ((f.values_iff n v).2 h.1)⟩

theorem var_act (g) (a : v.field A) : (f.var n v).act g A = v.act (f g) A :=
  let ⟨Y, h, _⟩ := v.exists_values a (on_univ A)
  v.eq_of_values ((f.values_iff n v (Y := fun x => Y (f g • x))).1 ((f.var n v).values_act ((f.values_iff n v).2 h) g)) (v.values_act h (f g))

end SteinbergForms.OpenHom
