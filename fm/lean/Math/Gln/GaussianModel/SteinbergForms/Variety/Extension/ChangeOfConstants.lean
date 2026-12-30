import Gln.GaussianModel.SteinbergForms.Variety.Extension.Ultraproduct
noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Frame

variable {Ω Ω' k : Lin} [Tensor Ω] [Tensor Ω'] [Tensor k] {G : DimGroup} {P : Type} [MulAction G P]

theorem Frame.map_injective (j : SitedFieldEmbedding Ω Ω') : Function.Injective fun T : Frame Ω G P => T.map j := fun T T' e => by
  simpa [Frame.ext_iff, funext_iff] using e

namespace Variety
variable [Complete Ω] [Complete Ω'] [Complete k] (S : Variety Ω G P)

theorem exists_transfer (a : SitedFieldEmbedding k Ω) (b : SitedFieldEmbedding k Ω') {s : Set (Frame k G P)} (e : S.frames = (·.map a) '' s) :
    ∃ S' : Variety Ω' G P, S'.bound = S.bound ∧ S'.nhd = S.nhd ∧ S'.frames = (·.map b) '' s := by
  let R : Frames Ω' G P := ⟨(·.map b) '' s, S.bound, S.nhd⟩
  have mem {T : Frame k G P} : T.map a ∈ S.frames ↔ T ∈ s := e ▸ (map_injective a).mem_set_image
  have h : R.LimitOf S id True := .of_linked (a.toPartialFieldEmb ⊤) (b.toPartialFieldEmb ⊤) rfl rfl Width.pos_one (fun _ => Function.surjective_id) (·.map a) le_rfl
    (fun T m => ⟨mem.2 m, by simp, rfl, fun x ψ => ⟨T.K x ψ, by simp⟩⟩) fun T _ T' _ _ ψ => ⟨T.D T' ψ, by simp [D_map]⟩
  exact ⟨h.variety h.reflected (fun p => by simpa [e, R] using S.exists_frame p)
    (fun ⟨T, m, r⟩ g => r ▸ ⟨T.translate g, mem.1 (S.translate_mem (mem.2 m) g), rfl⟩)
    fun ⟨T, m, r⟩ g => r ▸ ⟨T.move g, mem.1 (T.map_move a g ▸ S.move_mem (mem.2 m) g), map_move ..⟩, rfl, rfl, rfl⟩

theorem exists_map' (j : SitedFieldEmbedding Ω Ω') : ∃ (S' : Variety Ω' G P) (e : S.Ext S'), e.emb = j ∧ (∀ x, e.pt x = x) ∧ e.frame = (·.map j) ∧
    S'.frames = e.frame '' S.frames :=
  have ⟨S', b, n, f⟩ := S.exists_transfer (.id Ω) j (Set.image_id _).symm
  ⟨S', ⟨j, .id G, (·.map j), b, n, fun m => f ▸ ⟨_, m, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => map_move .., fun _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ _ => D_map ..⟩, rfl, fun _ => rfl, rfl, f⟩

theorem exists_ultrapower₃ {I : Type} (𝒰 : Ultrafilter I) : ∃ (S' : Variety (FieldUltrapower 𝒰 Ω) G (I → P)) (e : S.Ext S'), e.emb = udiag 𝒰 Ω ∧
    (∀ x, e.pt x = fun _ => x) ∧ S'.frames = e.frame '' S.frames ∧ ∀ T x ψ, (e.frame T).K x ψ = ulim 𝒰 fun i => T.K (x i) ψ := by
  choose U h w s using fun T : Frame Ω G P => exists_isLim 𝒰 (T := fun _ => T) T.width_pos (fun _ => (one_mul _).symm) T.countable
    (fun _ => le_rfl) T.rk_pos (.of_forall fun _ => le_rfl)
  have D (T T' ψ) : (U T).D (U T') ψ = udiag 𝒰 Ω (T.D T' ψ) := by
    refine le_antisymm ?_ (by simpa using (h T).le_D (h T') ψ)
    rw [← D_map]
    exact le_D.2 ⟨by simpa [(h _).space] using (U T).D_le (U T') ψ, fun x A B i => by
      simpa [Frame.box, (h _).space, (h _).K] using (U T).D_le_box (U T') (fun _ => x) i⟩
  have tr (T : Frame Ω G P) (g) : U (T.translate g) = (U T).translate g := (h _).unique ((h T).translate g) (by simp [s])
  have mv (T : Frame Ω G P) (g) : U (T.move g) = (U T).move g := (h _).unique ((h T).move g) (by simp [s])
  obtain ⟨S', b, n, f⟩ := exists_of_limits (all := True) (s := U '' S.frames) (fun _ => .refl S) (fun _ => Width.pos_one)
    (Set.image_subset_iff.2 fun T m => ⟨_, fun _ => m, h T⟩) (fun p => by simpa [w] using S.exists_frame p)
    (by rintro _ ⟨_, m, rfl⟩ g; exact ⟨_, S.translate_mem m g, tr ..⟩) (by rintro _ ⟨_, m, rfl⟩ g; exact ⟨_, S.move_mem m g, mv ..⟩)
  exact ⟨S', ⟨udiag 𝒰 Ω, ⟨fun x _ => x, fun _ _ => rfl⟩, U, b, n, fun m => f ▸ ⟨_, m, rfl⟩, fun _ => w _, fun _ => s _, fun _ => tr _, fun _ => mv _,
    fun _ => by simp [(h _).space], fun _ x ψ => ((h _).K (fun _ => x) ψ).trans (by simp), fun _ _ _ => D _ _⟩, rfl, fun _ => rfl, f, by simp [(h _).K]⟩

end Variety
end SteinbergForms
