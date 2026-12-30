import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.Rees.Main
import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.ConstantCoefficients
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions

noncomputable section
namespace RamanujanBound.Variety
open Function Filter Test
variable {k : Type} [Field k] {p : ℕ} [CharP k p] [Fact p.Prime] {X : Variety k} [X.Projective]

def Point.Excess (z : X.Point) (h : X.G) (ν : ℚ) : Prop :=
  ∀ {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ Γ M) {W F : Variety k} [W.Projective] [F.Projective]
    {C : X.Covering Γ} {D : W.Covering Γ} {E : F.Covering Γ} [C.Smooth] (π : D.Hom C) [π.Linear] (j : E.Hom D)
    (q : E.Hom (C.comap (X.cutMap z.ideal))) {f : W.Form}, z ∈ C.Z → π.Exceptional z f → j.IsDivisor f → j.ring f.val = 0 →
    (X.cutMap z.ideal).comp q.toMap = π.toMap.comp j.toMap → ∀ m : M, ∃ δ r : E.Test ρ,
      π.pull (C.cyc ρ z m) = j.gysin f.deg (chern (j.deg (π.deg h - f.deg)) r + δ) ∧
      chern (j.deg (π.deg h)) δ = (π.comp j).pull (C.cyc ρ z m) -
        ((-1) ^ z.dim * ν : ℂ) • q.pull ((C.comap (X.cutMap z.ideal)).point ρ (X.cut z.ideal).generic m)

theorem BlowUp.excess {z : X.Point} (B : BlowUp fun _ : Unit => z) (sz : (X.cut z.ideal).SmoothAlong ⊥) {h : X.G} {ν : ℚ}
    (H : ∀ {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ Γ M) (C : X.Covering Γ) [C.Smooth], z ∈ C.Z → ∀ m, ∃ δ r,
      (C.hom B.map).pull (C.cyc ρ z m) =
        (B.incl C).gysin (B.form ()).deg (chern ((B.incl C).deg (B.map.deg h - (B.form ()).deg)) r + (B.proj C).pull δ) ∧
      chern ((X.cutMap z.ideal).deg h) δ =
        (C.hom (X.cutMap z.ideal)).pull (C.cyc ρ z m) - ((-1) ^ z.dim * ν : ℂ) • Covering.point _ ρ (X.cut z.ideal).generic m) : z.Excess h ν := by
  intro Γ M _ _ _ ρ W F _ _ C D E _ π _ j q f mem ex dv zero comm m
  have : (C.comap (X.cutMap z.ideal)).Smooth := ⟨fun x _ => sz x (by simp)⟩
  obtain ⟨δ, r, u, v⟩ := H ρ C mem m
  obtain ⟨g, rfl, rfl⟩ : ∃ g : D.Hom (C.comap B.map), (C.hom B.map).comp g = π ∧ g.form (B.form ()) = f := by
    obtain ⟨g, -, a, b⟩ := B.lift π.toMap (fun _ => f) fun _ => ex
    exact ⟨Blow.factor π (C.hom B.map) g a, Blow.hom_ext a, b ()⟩
  obtain ⟨g', e⟩ : ∃ g' : E.Hom _, (B.incl C).comp g' = g.comp j :=
    ⟨Blow.factor (g.comp j) (B.incl C) ((g.comp j).toCut _ ((Ideal.span_singleton_le_iff_mem (RingHom.ker (g.comp j).ring)).2 zero)) rfl, rfl⟩
  obtain rfl : (B.proj C).comp g' = q := by
    have := (congrArg B.map.comp (congrArg Covering.Hom.toMap e)).trans comm.symm
    exact Blow.hom_ext (Map.ext (Ideal.Quotient.ringHom_ext (congrArg Map.ring this)) (congrArg Map.deg this :))
  refine ⟨g'.pull ((B.proj C).pull δ), g'.pull r, ?_, ?_⟩
  · rw [Covering.Hom.pull_comp, u, (B.isDivisor C).baseChange (g' := g') dv (congrArg (·.toMap) e), map_add, g'.pull_chern]
    congr 4
    exact congrArg (·.deg (B.map.deg h - (B.form ()).deg)) e |>.trans (congrArg j.deg (map_sub g.deg ..))
  · have := congrArg ((B.proj C).comp g').pull v
    rw [map_sub, map_smul, Covering.Hom.pull_chern, ← Covering.Hom.pull_comp] at this
    rw [← Covering.Hom.pull_comp, ← show (C.hom (X.cutMap z.ideal)).comp ((B.proj C).comp g') = ((C.hom B.map).comp g).comp j from Blow.hom_ext comm,
      ← this]
    congr 2
    exact congrArg (·.deg h) comm.symm

theorem Point.exists_excess [IsGround k] [IsDomain X.A] {x z : X.Point} (l : x < z) (sx : X.SmoothAlong x.ideal)
    (sz : (X.cut z.ideal).SmoothAlong ⊥) (e : z.dim + z.dim = X.dim) {h : X.G} (a : X.Ample h) :
    ∀ᶠ n : ℕ in atTop, ∃ ν > 0, z.Excess (n • h) ν := by
  have := Integral.of_point z
  let T := Covering.trivial X Unit z.ideal
  have s : T.Smooth := ⟨fun y m => sx y (l.le.trans m)⟩
  have smooth {Γ : Type} [Group Γ] (C : (X.cut z.ideal).Covering Γ) : C.Smooth := ⟨fun x _ => sz x (by simp)⟩
  obtain ⟨B⟩ := (Crossing.of_disjoint (z := fun _ : Unit => z) (fun _ => s.out) (fun _ => sz) (by simp)).nonempty_blowUp (fun _ => s.out)
    fun _ => ne_bot_of_gt (α := Ideal X.A) l
  obtain ⟨φ, one⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero' ℂ)
  filter_upwards [B.eventually_formula T l sx rfl e a one] with n ⟨ν, δ, r, neg, u, v⟩
  refine ⟨_, neg_pos.2 neg, B.excess sz fun {Γ M} _ _ _ ρ C _ mem m => ?_⟩
  let R : LocalSystemAddMap T (.trivial ℂ Unit ℂ) C ρ :=
    ⟨fun y => .mk' (fun c => (φ c : ℂ) • C.spread ρ z m y) (by simp [add_smul]), fun _ => Covering.mem_Z_of_le mem, fun c a b => by
      simp [← (Covering.isUpperSet_dom a (Covering.mem_dom_spread (ρ := ρ) mem m)).2 _ b]⟩
  have hR (c) : R.map z c = (φ c : ℂ) • m := congrArg _ (Covering.spread_self mem m)
  have cyc : recolour R (T.cyc _ z 1) = C.cyc ρ z m := by rw [Blow.recolour_cyc R (le_refl z), hR, one]; simp
  let RF := Blow.comap (Blow.comap R B.map) (B.W.cutMap (.span {(B.form ()).val}))
  refine ⟨recolour (Blow.comap R _) δ, recolour RF r, ?_, ?_⟩
  · rw [← cyc, (T.hom B.map).pull_recolour (C.hom B.map) rfl R (Blow.comap R _) fun _ _ _ => rfl, u,
      (B.incl T).recolour_gysin (B.incl C) _ RF rfl fun _ _ => rfl, map_add (recolour RF), recolour_chern,
      (B.proj T).pull_recolour (B.proj C) rfl (Blow.comap R _) RF fun w _ c => congrArg (R.map · c) (B.pt_proj w).symm]
  · rw [← recolour_chern, v, map_add, ← cyc, (T.hom (X.cutMap z.ideal)).pull_recolour (C.hom _) rfl R (Blow.comap R _) fun _ _ _ => rfl,
      Blow.recolour_point _ ((T.hom (X.cutMap z.ideal)).mem_Z.2 (pt_generic_cut z).ge), sub_eq_add_neg, ← neg_smul, ← map_smul]
    congr 2
    refine (congrArg (R.map · ν) (pt_generic_cut z)).trans ((hR ν).trans ?_)
    simp [← mul_assoc, ← mul_pow]

end RamanujanBound.Variety
