import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Ultralimit
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergRankThree.Frame

variable {Ω Ω' k : Lin} [Tensor Ω] [Tensor Ω'] [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P]

theorem Frame.map_injective (j : SitedFieldEmbedding Ω Ω') : Function.Injective fun T : Frame Ω G P => T.map j := fun T T' e => by
  simpa [Frame.ext_iff, funext_iff] using e

namespace Surface
variable [Complete Ω] [Complete Ω'] [Complete k] (S : Surface Ω G P)

theorem exists_transfer (a : SitedFieldEmbedding k Ω) (b : SitedFieldEmbedding k Ω') {s : Set (Frame k G P)} (e : S.frames = (·.map a) '' s) :
    ∃ S' : Surface Ω' G P, S'.bound = S.bound ∧ S'.nhd = S.nhd ∧ S'.frames = (·.map b) '' s := by
  let R : Frames Ω' G P := ⟨(·.map b) '' s, S.bound, S.nhd⟩
  have mem {T : Frame k G P} : T.map a ∈ S.frames ↔ T ∈ s := e ▸ (map_injective a).mem_set_image
  have fits {U ψ} (f : R.Fits U ψ) : ∃ T : Frame k G P, T.map b = U ∧ S.Fits (T.map a) ψ := by
    obtain ⟨T, m, rfl⟩ := f.mem; exact ⟨T, rfl, mem.2 m, f.small, f.wide⟩
  have star {ι} [Fintype ι] {U M} {α : ι → Profile G} (h : R.IsStar U M α) : ∃ (T : Frame k G P) (L : ι → Frame k G P), T.map b = U ∧
      (fun i => (L i).map b) = M ∧ S.IsStar (T.map a) (fun i => (L i).map a) α := by
    obtain ⟨T, m, rfl⟩ := h.mem
    choose L r f using fun i => fits (h.fits i)
    obtain rfl := funext r
    exact ⟨T, L, rfl, rfl, mem.2 m, h.wide, f, h.root, h.leaves⟩
  refine ⟨{ R with
    one_le_bound := S.one_le_bound, nhd_mem := S.nhd_mem, compact_nhd := S.compact_nhd
    exists_frame p := by simpa [e, R] using S.exists_frame p
    translate_mem := fun ⟨T, m, r⟩ g => r ▸ ⟨T.translate g, mem.1 (S.translate_mem (mem.2 m) g), rfl⟩
    move_mem := fun ⟨T, m, r⟩ g => r ▸ ⟨T.move g, mem.1 (T.map_move a g ▸ S.move_mem (mem.2 m) g), map_move ..⟩
    exc_K f x := by obtain ⟨T, rfl, u⟩ := fits f; simpa using S.exc_K u x
    le_layer f f' d x _ _ _ _ l h := by
      obtain ⟨T, rfl, u⟩ := fits f; obtain ⟨T', rfl, v⟩ := fits f'
      simpa only [D_map, map_K, map_space, ← Hom.map_inf, ← Hom.map_sup, Emb.le_iff] using S.le_layer u v d x l h
    mul_le_of_cover s f f' d c w x _ _ h := by
      obtain ⟨T, rfl, u⟩ := fits f; obtain ⟨T', rfl, v⟩ := fits f'
      simpa only [D_map, map_K, map_space, ← Hom.map_inf, ← Hom.map_sup, Emb.le_iff] using S.mul_le_of_cover s u v d c w x h
    grids h := by simpa only [e, R, Set.forall_mem_image, map_K, map_space, map_width, map_unit, ← Hom.map_finsetInf, Emb.excess_hom_eq] using S.grids h
    connected n := by simpa only [e, R, Set.exists_mem_image, map_K, map_width, ← rk_eq_zero, Emb.rk_eq] using S.connected n
    star_le h := by
      obtain ⟨T, L, rfl, rfl, z⟩ := star h
      simpa only [D_map, map_space, map_width, map_unit, ← Hom.map_finsetInf, ← Hom.map_finsetSup, ← Hom.map_inf, Emb.excess_hom_eq] using S.star_le z
    lists w₀ w α ε p := by
      obtain ⟨n, β, u, v, H⟩ := S.lists w₀ w α ε p
      refine ⟨n, β, u, v, fun t q U M h => ?_⟩
      obtain ⟨T, L, rfl, rfl, z⟩ := star h
      simpa only [D_map, map_K, map_space, map_width, map_unit, ← Hom.map_finsetInf, ← Hom.map_finsetSup, ← Hom.map_inf, ← Hom.map_sup,
        Emb.excess_hom_eq] using H t q _ _ z }, rfl, rfl, rfl⟩

theorem exists_map' (j : SitedFieldEmbedding Ω Ω') : ∃ (S' : Surface Ω' G P) (e : S.Ext S'), e.emb = j ∧ (∀ x, e.pt x = x) ∧ e.frame = (·.map j) ∧
    S'.frames = e.frame '' S.frames :=
  have ⟨S', b, n, f⟩ := S.exists_transfer (.id Ω) j (Set.image_id _).symm
  ⟨S', ⟨j, .id G, (·.map j), b, n, fun m => f ▸ ⟨_, m, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => map_move .., fun _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ _ => D_map ..⟩, rfl, fun _ => rfl, rfl, f⟩

theorem exists_ultrapower₄ {I : Type} (𝒰 : Ultrafilter I) : ∃ (S' : Surface (FieldUltrapower 𝒰 Ω) G (I → P)) (e : S.Ext S'), e.emb = udiag 𝒰 Ω ∧
    (∀ x, e.pt x = fun _ => x) ∧ S'.frames = e.frame '' S.frames ∧ ∀ T x ψ, (e.frame T).K x ψ = ulim 𝒰 fun i => T.K (x i) ψ := by
  have := (S.exists_frame one_pos).nonempty
  choose U h w s using fun T : Frame Ω G P => exists_isLim 𝒰 (T := fun _ => T) T.width_pos (fun _ => (one_mul _).symm) T.countable
    (fun _ => le_rfl) T.rk_pos (.of_forall fun _ => le_rfl)
  have D (T T' ψ) : (U T).D (U T') ψ = udiag 𝒰 Ω (T.D T' ψ) := by
    refine le_antisymm ?_ (by simpa using (h T).le_D (h T') ψ)
    rw [← D_map]
    exact le_D.2 ⟨by simpa [(h _).space] using (U T).D_le (U T') ψ, fun x A B i => by
      simpa [Frame.box, (h _).space, (h _).K] using (U T).D_le_box (U T') (fun _ => x) i⟩
  have tr (T : Frame Ω G P) (g) : U (T.translate g) = (U T).translate g := (h _).unique ((h T).translate g) (by simp [s])
  have mv (T : Frame Ω G P) (g) : U (T.move g) = (U T).move g := (h _).unique ((h T).move g) (by simp [s])
  choose! T m r using fun V (m : V ∈ U '' S.frames) => m
  obtain ⟨S', b, n, f⟩ := Limits.exists_surface (S := S) (t := fun _ => 1) ⟨U '' S.frames, fun V _ => T V, fun v _ => m _ v,
    fun {V} v => by simpa [r V v] using h (T V), fun {V V' ψ} f f' _ => by simpa [r V f.mem, r V' f'.mem] using D (T V) (T V') ψ⟩
    (fun n => (S.connected n).imp fun c H x p => have ⟨T, m, e, z⟩ := H x p; ⟨_, ⟨T, m, rfl⟩, (w T).trans e, by simp [(h T).K, z]⟩)
    (by rintro _ ⟨_, m, rfl⟩ g; exact ⟨_, S.translate_mem m g, tr ..⟩) (by rintro _ ⟨_, m, rfl⟩ g; exact ⟨_, S.move_mem m g, mv ..⟩)
  exact ⟨S', ⟨udiag 𝒰 Ω, ⟨fun x _ => x, fun _ _ => rfl⟩, U, b, n, fun m => f ▸ ⟨_, m, rfl⟩, fun _ => w _, fun _ => s _, fun _ => tr _, fun _ => mv _,
    fun _ => by simp [(h _).space], fun _ x ψ => ((h _).K (fun _ => x) ψ).trans (by simp), fun _ _ _ => D _ _⟩, rfl, fun _ => rfl, f, by simp [(h _).K]⟩

end Surface
end SteinbergRankThree
