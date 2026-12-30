import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.MatrixLengths

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Maass Set Equiv
open GaussianFoundations.Laurent (Op)

variable {K : Lin} [Tensor K] {τ : SitedFieldEmbedding K K}

variable (τ) in
@[simps] def Gen.map : Gen K →* Gen K where
  toFun Y := ⟨Y.sites, push τ '' Y.ops, Y.countable, fun ⟨_, m, e⟩ => by simpa [← e] using Y.on m⟩
  map_one' := Gen.ext rfl (by simp)
  map_mul' Y Z := Gen.ext rfl (by ext; simp only [Gen.mem_mul, mem_image]; grind)

variable {G : DimGroup} {ι : Type} [Fintype ι] [DecidableEq ι] {B : Base K G ι} {X Y : Gen K} {x : Op K} {w : ι → Width} {L M : Gen K × Gen K}

theorem Gen.map_smul (g : Perm Site) : Gen.map τ (g • X) = g • Gen.map τ X := Gen.ext rfl (by simp [Gen.ops_smul, image_image, push_smul])

theorem map_pair : (Gen.map τ).prodMap (Gen.map τ) (pair X) = pair (Gen.map τ X) := Prod.ext (Gen.map τ).map_one rfl

namespace Base.IsSymmetry
variable (h : B.IsSymmetry τ)
include h

theorem mem_cl : push τ x ∈ B.cl (Gen.map τ X).ops ↔ x ∈ B.cl X.ops := by
  let e := Equiv.ofBijective (push τ) ⟨push_injective τ, h.onto⟩
  refine ⟨fun m : e x ∈ B.cl (e '' _) => ?_, map_mem_cl fun n _ _ => h.len n⟩
  simpa using map_mem_cl (φ := e.symm) (fun n _ _ f => (h.len n _).symm.trans (congrArg _ (Matrix.ext fun _ _ => e.apply_symm_apply _))) m

theorem sends : B.Sends (Gen.map τ X) (Gen.map τ Y) (push τ x) ↔ B.Sends X Y x := forall_mem_image.trans (by simp only [← map_mul, h.mem_cl]; rfl)

theorem iso {u : (Op K)ˣ} : B.Iso (Gen.map τ X) (Gen.map τ Y) (u.map (push τ)) ↔ B.Iso X Y u := and_congr h.sends h.sends

theorem pos (p : B.Pos X w) : B.Pos (Gen.map τ X) w := by
  have any {X Y w} (p : B.Pos X w) (q : B.Pos Y w) : B.Pos (Gen.map τ X) w → B.Pos (Gen.map τ Y) w := fun ⟨_, _, s, i⟩ =>
    have ⟨_, j, _⟩ := p.exists_iso q countable_empty (by simp); ⟨_, _, s, i.trans (h.iso.2 j)⟩
  have ⟨P, _, s, _⟩ := p
  refine any s.pos p (s.induction (p := fun X => B.Pos (Gen.map τ X)) (by simpa using IsStar.one.pos) fun r m X w _ d p => (Gen.map τ).map_mul .. ▸ .mul ?_ p d)
  obtain ⟨s, a, t, b, e, f, l⟩ := h.twigs r.factor _ (B.twig m).1
  replace a : IsStar B.twigs s.gen r.wide := by simpa only [Stem.wide, e] using IsStar.isStar_of_mem_twigs a
  replace b : IsStar B.twigs t.gen r.wide := by simpa only [Stem.wide, f] using IsStar.isStar_of_mem_twigs b
  refine any a.pos (IsStar.isStar_of_mem_twigs m).pos ⟨_, 1, b, fun x m n => ?_, fun x m => by simpa using subset_cl (l.image_subset m)⟩
  obtain ⟨_, _, y, i, k⟩ := B.vols_le n a
  refine Length.cl_mono ?_ (b.subset_cl (l <| i ·) (k.trans (h.len n (row y)).ge) (show 1 * x ∈ t.gen.ops by simpa))
  exact fun _ ⟨q, e⟩ => ⟨_, i q, e⟩

theorem maps (m : B.Maps L M x) : B.Maps ((Gen.map τ).prodMap (Gen.map τ) L) ((Gen.map τ).prodMap (Gen.map τ) M) (push τ x) := fun E w p d o a => by
  obtain ⟨E, rfl⟩ : ∃ D, Gen.map τ D = E := ⟨⟨E.sites, push τ ⁻¹' E.ops, E.countable, fun m => by simpa using E.on m⟩, Gen.ext rfl (image_preimage_eq _ h.onto)⟩
  obtain ⟨a, rfl⟩ : ∃ b, push τ b = a := h.onto a
  obtain ⟨P, s, -⟩ := B.exists_star p.nonneg countable_empty
  obtain ⟨u, i, -⟩ := (h.pos s.pos).exists_iso p countable_empty (by simp)
  obtain ⟨u, rfl⟩ := (Units.map_bijective (f := (push τ : Op K →* Op K)) ⟨push_injective τ, h.onto⟩).2 u
  have sec (L a) : B.Sec ((Gen.map τ).prodMap (Gen.map τ) L) (Gen.map τ E) (push τ a) ↔ B.Sec L E a :=
    forall_mem_image.trans (by simp only [MonoidHom.coe_prodMap, Prod.map_snd, ← map_mul, h.mem_cl]; rfl)
  simpa only [← map_mul, sec] using m E w ⟨P, u, s, h.iso.1 i⟩ d (by simpa using o) a

theorem valid (v : B.Valid L w) : B.Valid ((Gen.map τ).prodMap (Gen.map τ) L) w := have ⟨_, _, _, u, c, x, d, i⟩ := v.out
  ⟨v.pos.imp fun _ => h.pos, _, _, _, u.map (push τ), h.pos c, h.pos x, d, by simpa only [map_mul, map_pair] using! i.imp h.maps h.maps⟩

def act : B.Line →* B.Line where
  toFun L := ⟨_, _, L.ok, fun o => h.valid (L.valid o)⟩
  map_one' := Line.ext (MonoidHom.map_one _) rfl rfl
  map_mul' _ _ := Line.ext (MonoidHom.map_mul ..) rfl rfl

end Base.IsSymmetry
end SteinbergForms.Twigs
