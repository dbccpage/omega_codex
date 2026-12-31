import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {I ι κ : Type} [Finite ι] [Finite κ] {θ : ℝ}

namespace Tests
variable {F k : Lin} [Sited F] [Sited k] (t : Tests F)

def TrivialOn (P : Class F) : Prop := ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X : F.Sub ι⦄, P X → t θ f X = rk (X.map f)

def TrivialAlong (j : SitedFieldEmbedding k F) : Prop := ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X : k.Sub ι), t θ f (j X) = rk (X.map f)

variable {t} {P : Class F} {j : SitedFieldEmbedding k F}

theorem TrivialOn.scale (h : t.TrivialOn P) (p : 0 < θ) : TrivialOn (fun s => t (s * θ)) P := fun _ q => h (mul_pos q p)

theorem TrivialAlong.scale (h : t.TrivialAlong j) (p : 0 < θ) : TrivialAlong (fun s => t (s * θ)) j := fun _ q => h (mul_pos q p)

theorem TrivialOn.along (h : t.TrivialOn P) (m : ∀ ⦃ι : Type⦄ [Finite ι] (X : k.Sub ι), P (j X)) : t.TrivialAlong j :=
  fun _ p _ _ _ _ f X => by rw [h p f (m X), ← Hom.map_map, j.rk_eq]

theorem TrivialAlong.comp {k' : Lin} [Sited k'] (h : t.TrivialAlong j) (i : SitedFieldEmbedding k' k) : t.TrivialAlong (j.comp i) :=
  fun _ p _ _ _ _ f X => (h p f (i X)).trans (by rw [← Hom.map_map, i.rk_eq])

theorem TrivialAlong.range [Complete k] (h : t.TrivialAlong j) : t.TrivialOn j.range.toClass := by
  rintro _ p _ _ _ _ f _ ⟨X, -, rfl⟩; rw [h p, ← Hom.map_map, j.rk_eq]

theorem TrivialOn.exc_eq_of_trivialOn (h : t.TrivialOn P) {X Y : F.Sub ι} (x : P X) (y : P Y) (p : 0 < θ := by positivity) : t.exc θ X Y = exc X Y := by
  rw [Tests.exc, h p _ (P.prod x y), ← Lin.Sub.sup_eq_map, exc]

end Tests

namespace ValuedLimit
variable {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] {t : ∀ i, Tests (F i)} (V : ValuedLimit 𝒰 F t)

def redPoint : Galois.Point (FieldUltraproduct 𝒰 F) V.K.Res := ⟨⟨red.toLax.comp V.point.toLax, fun _ => (red.rk_eq _).trans (V.point.rk_eq _)⟩, by simp⟩

@[simp] theorem redPoint_apply (X : (FieldUltraproduct 𝒰 F).Sub ι) : V.redPoint X = red (V.point X) := rfl

theorem redPoint_surjective (Y : V.K.Res.Sub ι) : ∃ X, V.redPoint X = Y := by
  obtain ⟨Y, rfl⟩ := red_surjective Y; obtain ⟨X, rfl⟩ := V.surjective Y; exact ⟨X, rfl⟩

section
variable {P : ∀ i, Class (F i)} (h : ∀ᶠ i in 𝒰, (t i).TrivialOn (P i)) {X Y : ∀ i, (F i).Sub ι} [HasLim X] [HasLim Y]
  (x : ∀ᶠ i in 𝒰, P i (X i)) (y : ∀ᶠ i in 𝒰, P i (Y i))
include h x

theorem test_const (f : Mat ι κ) (p : 0 < θ := by positivity) : test θ f (V.lim X) = rk ((ulim 𝒰 X).map f) :=
  V.test_lim_eq (ultralimit_map₂ X f ▸ (tendsto_rk_ultralimit 𝒰 _).congr' (by filter_upwards [h, x] with i h x using (h p f x).symm)) p

theorem rk_map_red_const (f : Mat ι κ) : rk ((red (V.lim X)).map f) = rk ((ulim 𝒰 X).map f) :=
  tendsto_nhds_unique (V.depths_test f X).zero (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ p => (V.test_const h x f p).symm))

theorem rk_map_const (f : Mat ι κ) : rk ((V.lim X).map f) = rk ((ulim 𝒰 X).map f) :=
  tendsto_nhds_unique (V.depths_test f X).atTop (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ p => (V.test_const h x f p).symm))

include y

theorem exc_lim_eq_exc_ulim : exc (V.lim X) (V.lim Y) = exc (ulim 𝒰 X) (ulim 𝒰 Y) := by
  have := V.rk_map_const h (X := fun i => (X i).prod (Y i)) (by filter_upwards [x, y] with i using (P i).prod) (.fst + .snd)
  simpa [exc, rk_lim, ← Lin.Sub.sup_eq_map] using this

theorem excess_red_lim_eq_excess_ulim : exc (red (V.lim X)) (red (V.lim Y)) = exc (ulim 𝒰 X) (ulim 𝒰 Y) := by
  have := V.rk_map_red_const h (X := fun i => (X i).prod (Y i)) (by filter_upwards [x, y] with i using (P i).prod) (.fst + .snd)
  simpa [exc, red.rk_eq, rk_lim, ← Lin.Sub.sup_eq_map] using this

end

section
variable {k : ∀ i, SubField (F i)} (h : ∀ᶠ i in 𝒰, (t i).TrivialOn (k i).toClass) {X : (FieldUltraproduct 𝒰 F).Sub ι}

def onConst : PartialFieldEmb (.uprod 𝒰 k) V.K := (V.point.toPPoint _).toPartialFieldEmb <| by
  rintro _ _ _ _ ⟨X, _, x, rfl⟩ ⟨Y, _, y, rfl⟩
  simpa [exc, rk_lim, point_ultralimit₂] using (V.exc_lim_eq_exc_ulim h (.of_forall x) (.of_forall y)).ge

def redOnConst : PartialFieldEmb (.uprod 𝒰 k) V.K.Res := (V.redPoint.toPPoint _).toPartialFieldEmb <| by
  rintro _ _ _ _ ⟨X, _, x, rfl⟩ ⟨Y, _, y, rfl⟩
  simpa [exc, red.rk_eq, rk_lim, point_ultralimit₂] using (V.excess_red_lim_eq_excess_ulim h (.of_forall x) (.of_forall y)).ge

@[simp] theorem onConst_apply : V.onConst h X = V.point X := rfl
@[simp] theorem redOnConst_apply : V.redOnConst h X = red (V.point X) := rfl

end

section
variable {k : I → Lin} [∀ i, Tensor (k i)] (j : ∀ i, SitedFieldEmbedding (k i) (F i)) (h : ∀ᶠ i in 𝒰, (t i).TrivialAlong (j i)) (f : Mat ι κ) (X : (FieldUltraproduct 𝒰 k).Sub ι)

include h in
theorem depths_along : Depths (𝒰 : Filter I) (fun _ _ => rk (X.map f)) (test · f (V.point (SitedFieldEmbedding.uprod 𝒰 j X)))
    (rk ((red (V.point (SitedFieldEmbedding.uprod 𝒰 j X))).map f)) (rk ((V.point (SitedFieldEmbedding.uprod 𝒰 j X)).map f)) := by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  rw [SitedFieldEmbedding.uprod_ultralimit, point_ultralimit₂]
  refine { V.depths_test f _ with tendsto := fun p => tendsto_const_nhds_iff.2 (V.test_lim_eq ?_ p).symm }
  exact ultralimit_map₂ X f ▸ (tendsto_rk_ultralimit 𝒰 _).congr' (h.mono fun i h => (h p f _).symm)

def emb : SitedFieldEmbedding (FieldUltraproduct 𝒰 k) V.K := ((V.point.toPPoint ⊤).after (.uprod 𝒰 j) fun _ _ _ => trivial).toSitedFieldEmbedding fun _ _ X Y => by
  simpa [← Lin.Sub.sup_eq_map] using (V.depths_along j h (.fst + .snd) (X.prod Y)).le_top_of one_pos (.of_forall fun _ => le_rfl)

def redEmb : SitedFieldEmbedding (FieldUltraproduct 𝒰 k) V.K.Res := ((V.redPoint.toPPoint ⊤).after (.uprod 𝒰 j) fun _ _ _ => trivial).toSitedFieldEmbedding fun _ _ X Y => by
  simpa [← Lin.Sub.sup_eq_map] using (V.depths_along j h (.fst + .snd) (X.prod Y)).le_bot_of fun _ _ => .of_forall fun _ => le_rfl

theorem emb_apply : V.emb j h X = V.point (SitedFieldEmbedding.uprod 𝒰 j X) := rfl

@[simp] theorem red_emb : red (V.emb j h X) = V.redEmb j h X := rfl

theorem emb_ultralimit₃ (X : ∀ i, (k i).Sub ι) [HasLim X] : V.emb j h (ulim 𝒰 X) = V.lim fun i => j i (X i) := by simp [emb_apply, lim]

theorem test_emb (p : 0 < θ := by positivity) : test θ f (V.emb j h X) = rk (X.map f) :=
  (tendsto_const_nhds_iff.1 ((V.depths_along j h f X).tendsto p)).symm

end

variable {k : Lin} [Tensor k] (j : ∀ i, SitedFieldEmbedding k (F i)) (h : ∀ᶠ i in 𝒰, (t i).TrivialAlong (j i)) (f : Mat ι κ) (X : k.Sub ι)

def base : SitedFieldEmbedding k V.K := (V.emb j h).comp (udiag 𝒰 k)

def redBase : SitedFieldEmbedding k V.K.Res := (V.redEmb j h).comp (udiag 𝒰 k)

theorem base_apply : V.base j h X = V.lim fun i => j i X := by rw [← V.emb_ultralimit₃ j h fun _ => X, ulim_const_eq_ultrapowerDiagonal]; rfl

@[simp] theorem red_base : red (V.base j h X) = V.redBase j h X := rfl

theorem test_base (p : 0 < θ := by positivity) : test θ f (V.base j h X) = rk (X.map f) :=
  (V.test_emb j h f (udiag 𝒰 k X) p).trans (by rw [← Hom.map_map]; exact Emb.rk_eq ..)

end ValuedLimit
end RankTwoForms
