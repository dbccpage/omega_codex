import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.SubmoduleSpans

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Transport
open Transport.Frame (rowsOf irreg)
open FormsAsCovers.Shear (tw)
open Spans (Slide)

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {c e g : G}

def untwist (Z : GradedSubmodules (M.twist c)) : GradedSubmodules M := ⟨fun a => (Z.1 (a - c)).comap (M.act a (a - c + c) 1).hom, fun a b x v m => by
  have : M.act (a - c + c) (b - c + c) x (M.act a _ 1 v) ∈ Z.1 (b - c) := GradedSubmodules.act_mem Z m _ x
  rwa [act_cast (sub_add_cancel a c).symm, ← cast_act (sub_add_cancel b c).symm] at this⟩

theorem untwist_apply (Z : GradedSubmodules (M.twist c)) (a) : (untwist Z).1 (a + c) = Z.1 a := by
  change (Z.1 (a + c - c)).comap (M.act _ (a + c - c + c) 1).hom = _
  rw [add_sub_cancel_right, GrMod.act_one]; rfl

theorem untwist_twist (Z : GradedSubmodules M) : untwist (twist Z c) = Z := GradedSubmodules.ext ((Equiv.addRight c).surjective.forall.2 (untwist_apply _))

theorem twist_surjective : Function.Surjective fun Z : GradedSubmodules M => twist Z c := fun Z => ⟨untwist Z, GradedSubmodules.ext (untwist_apply Z)⟩

theorem exists_untwist (f : Slide (M.twist c) (N.twist c) e) : ∃ g : Slide M N e, ∀ a b, g.app (a + c) (b + c) = f.app a b := by
  let g (a b) : M.obj a →ₗ[Kᵐᵒᵖ] N.obj b := (N.act (b - c + c) b 1).hom ∘ₗ f.app (a - c) (b - c) ∘ₗ (M.act a (a - c + c) 1).hom
  have k (a b) : g (a + c) (b + c) = f.app a b := by unfold g; rw [add_sub_cancel_right, add_sub_cancel_right, GrMod.act_one, GrMod.act_one]; rfl
  refine ⟨⟨g, ?_⟩, k⟩
  rintro a b _ _ rfl rfl
  obtain ⟨a, rfl⟩ := add_right_surjective c a; obtain ⟨b, rfl⟩ := add_right_surjective c b
  dsimp only; rw [add_right_comm a, add_right_comm b, k, k]; exact f.comm rfl rfl

theorem Span.of_top [HasLengths M] (f : M.twist c ⟶ N) : (Span.of f).top = twist (GradedSubmodules.pow Unit (⊤ : GradedSubmodules M)) c :=
  le_antisymm (fun _ _ _ _ _ => trivial) fun _ v _ => ⟨v (), trivial, rfl⟩

theorem Span.of_bot [HasLengths M] (f : M ⟶ N) : (Span.of f).bot = GradedSubmodules.pow Unit (pre f ⊥) :=
  le_antisymm ((gc _).l_le fun _ _ m _ _ => m) fun _ v m => ⟨v (), m () trivial, rfl⟩

theorem pow_twist (Z : GradedSubmodules M) (ι) : GradedSubmodules.pow ι (twist Z c) = twist (GradedSubmodules.pow ι Z) c := rfl

variable [Algebra ℚ Kᵐᵒᵖ] [Module ℝ G]

theorem lens_iso {C} [HasLengths M] [HasLengths N] [HasLengths C] (f : M ⟶ N) (i : N ≅ C) (a) :
    cokerLen (f ≫ i.hom) a ≤ cokerLen f a ∧ ((f ≫ i.hom).app a).hom.ker = (f.app a).hom.ker :=
  have b := ((GrMod.eval _ _ a).mapIso i).toLinearEquiv.bijective
  ⟨(cokerLen_comp ..).trans (add_le_of_nonpos_left (Rk.real_eq_zero (LinearMap.range_eq_top.2 b.2).ge).le), LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 b.1)⟩

theorem exists_recentre [NeZero r] [HasLengths M] (𝔹) [Same 𝔸 𝔹] {E : 𝔸.Mod Kᵐᵒᵖ} (u : M.twist g ⟶ rowsOf E) (k : e + g = c) : ∃ v : M.twist c ⟶ rowsOf ((switch 𝔹).obj ((tw _ _ e).obj E)),
    ∀ a, cokerLen v a ≤ cokerLen u (a + e) ∧ (v.app a).hom.ker = (untwist (pre u ⊥)).1 (a + c) := by
  have row (a) : a + c = a + e + g := by rw [add_assoc, k]
  have comm {a a' b b'} (e : a = a') (f : b = b') (x) : M.act a b x ≫ M.act b b' 1 = M.act a a' 1 ≫ M.act a' b' x := by subst e f; simp
  let f : M.twist c ⟶ (M.twist g).twist e := ⟨fun a => M.act _ _ 1, fun _ _ => comm (row _) (row _)⟩
  obtain ⟨i⟩ : Nonempty ((rowsOf E).twist e ≅ rowsOf ((switch 𝔹).obj ((tw _ _ e).obj E))) :=
    ⟨(Transport.Frame.rowModuleFunctor _ _).mapIso ((coh_switch (𝔸' := 𝔹) 0 ((tw _ _ e).obj E)).some ≪≫ (Rate.Fast.rows_tw 0 e E).some).symm⟩
  refine ⟨(f ≫ (GrMod.twistF _ _ e).map u) ≫ i.hom, fun a => ?_⟩
  have key (b) (p : b = a + e + g) : ex ⊤ (M.act b (a + e + g) 1 ≫ u.app (a + e)).hom.range ≤ cokerLen u (a + e) ∧
      (M.act b (a + e + g) 1 ≫ u.app (a + e)).hom.ker = (untwist (pre u ⊥)).1 b := by subst p; rw [GrMod.act_one, untwist_apply]; exact ⟨le_rfl, rfl⟩
  exact (lens_iso _ i a).imp (·.trans (key _ (row a)).1) (·.trans (key _ (row a)).2)

theorem irreg_switch [NeZero r] (𝔹) [Same 𝔸 𝔹] (E : 𝔸.Mod Kᵐᵒᵖ) (a) : irreg ((switch 𝔹).obj E) a = irreg E a := by
  simp only [Robustness.Ranks.irreg_eq, Robustness.Ranks.side, show ((switch 𝔹).obj E).obj.hl a = E.obj.hl a from funext (Same.homologyLength_large_obj E.obj a)]

theorem chi_switch [NeZero r] (𝔹) [Same 𝔸 𝔹] (E : 𝔸.Mod Kᵐᵒᵖ) : ((switch 𝔹).obj E).obj.chi = E.obj.chi := funext fun a => by
  simp only [Large.chi, show ((switch 𝔹).obj E).obj.hl a = E.obj.hl a from funext (Same.homologyLength_large_obj E.obj a)]

theorem Spanned.exists_recentre [NeZero r] [HasLengths M] (𝔹) [Same 𝔸 𝔹] {E : 𝔸.Mod Kᵐᵒᵖ} {u : M.twist g ⟶ rowsOf E} {σ o Z} (z : Spanned σ o (GradedSubmodules.map u (twist Z g)))
    (k : e + g = c) : letI τ := tw 𝔸 Kᵐᵒᵖ e; ∃ (v : M.twist c ⟶ rowsOf ((switch 𝔹).obj (τ.obj E))) (π : M.twist c ⟶ rowsOf ((switch 𝔹).obj (τ.obj z.T.Z))),
    ∀ a δ ε, irreg E (a + e) = 0 → kerLen u (a + e) = 0 ∧ cokerLen u (a + e) = 0 → z.Near (a + e) δ → δ ≤ ε → (irreg (τ.obj E) a = 0 ∧ cokerLen v a ≤ 0) ∧
      (irreg (τ.obj z.T.A) a ≤ ε ∧ irreg (τ.obj z.T.Z) a ≤ ε) ∧ cokerLen π a ≤ ε ∧ ex (Z.1 (a + c)) (π.app a).hom.ker ≤ 0 ∧ ex (π.app a).hom.ker (Z.1 (a + c)) ≤ ε := by
  obtain ⟨v, hv⟩ := Rough.exists_recentre 𝔹 u k
  obtain ⟨π, hπ⟩ := Rough.exists_recentre 𝔹 (u ≫ (rows K 𝔸).map z.T.q) k
  refine ⟨v, π, fun a δ ε reg lens n l => ⟨⟨(irreg_twist ..).trans reg, (hv a).1.trans lens.2.le⟩,
    ⟨(irreg_twist ..).trans_le (n.sub.trans l), (irreg_twist ..).trans_le (n.quot.trans l)⟩,
    (hπ a).1.trans ((cokerLen_comp ..).trans ((add_le_of_nonpos_right lens.2.le).trans ((rows_tri z.T.tri _).2.2.2.trans (n.sub.trans l)))), ?_⟩⟩
  rw [(hπ a).2]
  suffices ∀ b, b = a + e + g → letI W := (untwist (pre (u ≫ (rows K 𝔸).map z.T.q) ⊥)).1 b; ex (Z.1 b) W ≤ 0 ∧ ex W (Z.1 b) ≤ ε from this (a + c) (by rw [add_assoc, k])
  rintro _ rfl; rw [untwist_apply]
  exact ⟨((ex_map (u.app _).hom _ (((rows K 𝔸).map z.T.q).app (a + e)).hom.ker).symm.trans n.escape).le,
    (ex_of_null lens.1 ..).ge.trans ((ex_mono (Submodule.map_comap_le (u.app _).hom (((rows K 𝔸).map z.T.q).app (a + e)).hom.ker) le_rfl).trans (n.fill.trans l))⟩

end FormsAsCovers.Summit.Products.Rough
