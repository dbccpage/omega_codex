import Gln.GaussianModel.MaassForms.HardSubspace.Charges.FaceEmbedding
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.MeshGrading

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Lists
open GaussianFoundations Lin.Sub
variable {L : Lin} [World L] {ι α : Type} [Finite ι] [Finite α] {S : Subquot L α} {R : L.Sub (α ⊕ Unit)}

omit [World L] in
theorem rel_along {x y} : (packAlong ι R).Rel x y ↔ ∀ k, R.Rel (fun a => x (k, a)) fun _ => y k := mem_packAlong

variable (i : GraphIso R S.bot S.top ⊥ ⊤)

include i in
theorem iso_along : GraphIso (packAlong ι R) (S.bot.right ι) (S.top.right ι) ⊥ ⊤ := by
  refine ⟨Lin.Sub.ext fun x => ?_, Lin.Sub.ext fun x => ?_, top_unique fun y _ => ?_, bot_unique fun y m => ?_⟩
  · simp only [mem_map_fst, rel_along, mem_right, i.mem_source]
    exact ⟨fun ⟨y, h⟩ k => ⟨_, h k⟩, fun h => ⟨fun k => (h k).choose (), fun k => (h k).choose_spec⟩⟩
  · simp only [mem_comap_inl, rel_along, mem_right, i.mem_kernel]; rfl
  · choose x h using fun k => (i.mem_target (y := fun _ => y k)).1 (by simp)
    exact mem_map_snd.2 ⟨x.uncurry, rel_along.2 h⟩
  · exact mem_bot.2 (funext fun k => congrFun (mem_bot.1 (i.mem_slack.2 (mem_packAlong.1 (mem_comap_inr.1 m) k))) ())

include i in
theorem rk_down (Y : S.lin.Sub ι) : rk ((packAlong ι R).relImage (S.lift Y)) = rk Y := by
  have : S.size = 1 := by simpa [i.relImage_source, excess_of_ge₂ S.lt.le, Subquot.size] using (i.rk_relImage S.top).symm
  rw [(iso_along i).rk_relImage, inf_eq_left.2 (S.lift_le Y), excess_of_ge₂ (S.le_lift Y), S.rk_lift, this]; simp

variable (ι) in
def down : GaussianFoundations.Flag.Map (S.lin.Sub ι) (L.Sub ι) := .ofRk (fun Y => (packAlong ι R).relImage (S.lift Y))
  (fun _ _ l => relImage_mono le_rfl (S.lift_le_iff.2 l)) (by simpa using (iso_along i).relImage_source) (rk_down i)

theorem down_apply (Y) : down ι i Y = (packAlong ι R).relImage (S.lift Y) := rfl

theorem isEmb_down : (down ι i).IsEmb := ⟨⟨rk_down i⟩, fun Y Z => by simp only [down_apply, S.lift_inf, (iso_along i).relImage_inf (S.le_lift Y)]⟩

theorem down_induce (X) : down ι i (S.induce X) = (packAlong ι R).relImage X := by
  rw [down_apply, S.lift_induce, ← (iso_along i).relPreimage_relImage, (iso_along i).relImage_relPreimage]; simp

theorem down_surjective : Function.Surjective (down ι i) := fun Y =>
  ⟨S.induce ((packAlong ι R).relPreimage Y), by rw [down_induce, (iso_along i).relImage_relPreimage]; simp⟩

theorem lift_eq (Y) : S.lift Y = (packAlong ι R).relPreimage (down ι i Y) := by rw [down_apply, (iso_along i).relPreimage_relImage]; simp

theorem down_le_comap {κ : Type} [Finite κ] {g : Mat ι κ} {Y Z} (h : Y ≤ Lin.Sub.comap g Z) : down ι i Y ≤ (down κ i Z).comap g := fun v m => by
  obtain ⟨_, m, r⟩ := mem_relImage.1 m
  obtain ⟨t, c, rfl⟩ := (S.mem_lift _).1 m
  refine mem_relImage.2 ⟨S.flat (g.app t), (S.flat_mem_lift _).2 (S.cls_app g t ▸ h c), rel_along.2 fun k => ?_⟩
  let u j : R := ⟨_, rel_along.1 r j⟩
  show _ ∈ R
  convert (g.app u k).2; ext a
  refine Eq.trans ?_ (g.app_natural (.mk' (fun x : R => x.1 a) fun _ _ => rfl) u k)
  cases a <;> simp [u, S.flat_app]

theorem down_pow (Y) : down ι i (Y.pow ι) = (down Unit i Y).pow ι := by
  refine eq_of_le_of_rk_le (fun v m => mem_pow.2 fun k => ?_) (by simp [(isEmb_down i).rk_eq])
  simpa [Function.comp_def] using down_le_comap i (g := .pull fun _ : Unit => k) (Z := Y) (fun x m => by simpa [Function.comp_def] using mem_pow.1 m k) m

theorem neutral_down (n : Neutral R) {X} (x : Neutral X) : Neutral (down ι i (S.induce X)) := down_induce i X ▸ Neutral.relImage (Neutral.packAlong n) x

end Maass.HardSubspace₂.SeparatingFlags₂.Lists
