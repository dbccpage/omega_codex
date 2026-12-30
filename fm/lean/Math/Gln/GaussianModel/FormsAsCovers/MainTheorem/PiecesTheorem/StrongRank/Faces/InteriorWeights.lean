import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.InteriorValues

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda
open Grand.Limit (Divisors IsConvex)
open Model.Over (Flat IsTaut)
open Summit.Strong (HasRoundings Copies)
open scoped Matrix
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] (X : Summit.Model P d)

irreducible_def faceCount : ℕ := (exists_labelled X).choose
irreducible_def faceCostConst : ℝ := (exists_labelled X).choose_spec.choose

theorem faceCostConst_pos : 0 < faceCostConst X := faceCostConst_def X ▸ (exists_labelled X).choose_spec.choose_spec.1

variable {H : (convex P).Convex}

def Spares (p h z z' e : Deg H) : Prop := ∃ q : Deg H, 0 ≤ q.1 ∧ X.Negligible p q ∧ ∃ t : ℝ, ∀ j ≤ faceCount X, IsConvex (h + t • (z + z') - j • (e - q)).1

variable {X} {Y : X.Over} {V : Prime.Ends.Wide Y H} {g h w o u f e p z z' : Deg H} {𝒱 : Ultrafilter ℕ} {θ : ℕ → ℕ → Transport.Test H} {c : ℝ}

def DensityRay.Gives (ω : DensityRay X 𝒱 g z z' θ c) (K : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a)) (σ : ℝ) (h w o u f e : Deg H) (γ₀ y δ : ℝ) : Prop :=
  ∀ ⦃F Ω : Type⦄ [OpField F] [OpField Ω] [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω} {Γ : Plane S φ T.reserved} {B : Prime.Ground}
    {A A' : B.Tame tripleUltrafilter} {N : Sites T A} {j : Op A'.L →+* Up Γ.E} {E : Y.Sheaf H} [HasLengths E.M] {M M₀ : Y.Mod H} {L : Flat fun _ => E.M} {L' : Flat fun _ => M} {L₀ : Flat fun _ => M₀}
    {b : Deg H} {k k' : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} (R' : ∀ a : Deg H, IsConvex a.1 → N.Row L' (a + o) (k' a))
    {π : ∀ a, Matrix (Fin (k' a)) (Fin (k a)) (Op A.L)} {g₁ : E.M ⟶ M} {g₀ : E.M ⟶ M₀} {U J rest : GradedSubmodules E.M} {x : Fin (d + 1) → ℝ} {sites} {slope η γ : ℝ},
  ω.Values j R b (fun a => (π a *ᵥ · = 0)) η x → η ≤ γ → γ₀ ≤ γ → IsDyadic L Γ o z z' ω.𝒰 ω.u ω.p slope → IsTaut M ∧ IsTaut M₀ →
  (∀ a, Function.Surjective (g₁.app a) ∧ Function.Surjective (g₀.app a)) → (∀ a, (g₁.app a).hom.ker = J.1 a ∧ (g₀.app a).hom.ker = U.1 a) →
  (∀ a p, ∃ Z, NearSectionPair.IsMatrix g₁ (R a p).1.1 (R' a p).1.1 Z ∧ (π a).map A.ι = ((R' a p).U.map (emb _ (Up F)) * Z * (R a p).V.map (emb _ (Up F))).map N.Φ) → IsConvex b.1 →
  (∀ r : Fin (d + 1), ∃ v : Deg H, 0 ≤ v.1 ∧ u + (d + 2 + r.1) • f + v = (d + 2 + r.1) • g + b ∧ Halves T U J rest (u + (d + 2 + r.1) • f) h o v w e γ (faceCount X)) →
  Copies (V' := L₀.wide) K (fun _ => ⊥) sites σ → |∑ r, Summit.Generic.twistWeights d (d + 2) r * x r - y| ≤ 3 * faceCostConst X * (c * γ) + δ

set_option maxHeartbeats 1600000 in
theorem DensityRay.exists_gives (ω : DensityRay X 𝒱 h z z' θ c) {𝒯 D} (norm : Summit.Strong.HasNorm X 𝒯 D ∅ p c) (grows : Summit.Strong.Grows 𝒯) (base : IsConvex p.1 ∧ 0 ≤ p.1) {α β : ℕ}
    (whole : ∀ i, ∃ a b : ℕ, ω.u i + ω.p i = (β + 1) * 2 ^ a ∧ ω.u i = (α + 1) * 2 ^ b) (mem : ∀ i, ω.test i ∈ 𝒯 (long h 0 z z' ω.u ω.p i)) (legs : IsConvex z.1 ∧ IsConvex z'.1)
    (far : ∃ t : ℝ, IsConvex (t • ((β + 1) • z + (α + 1) • z') - p).1) (am : Transport.IsAmple (Y.all.rich H) h) (has : IsConvex (h.1 - D)) (cv : IsConvex w.1) (sum : h + w = g) :
    ∃ ω : DensityRay X 𝒱 g z z' θ c, (∀ i, ∃ a b : ℕ, ω.u i + ω.p i = (β + 1) * 2 ^ a ∧ ω.u i = (α + 1) * 2 ^ b) ∧
      ∀ {K σ} {o u f e : Deg H} {γ y δ : ℝ} {Y' : X.Over} (Q : Y'.Cx H), Summit.Strong.HasNorm X 𝒯 0 {e.1} p 0 → IsConvex e.1 ∧ 0 ≤ e.1 → Spares X p h z z' e →
        IsConvex u.1 → IsConvex f.1 → 0 < γ → (∀ {V' : Prime.Ends.Wide Y H} [∀ a, IsLat Y.flat.C (V'.obj a)] {sites}, Copies (V := V) (V' := V') K (fun _ => ⊥) sites σ →
          ∀ r : Fin (d + 1), HasRoundings (V := V') (fun _ => ⊥) sites h z z' (u + (d + 2 + r.1) • f + o) α β 𝒯 (σ • Q.obj.chi) γ (c * γ)) →
        (∀ᶠ m in 𝒱, ∀ᶠ n in atTop, |σ * θ m n (Products.Rough.shift (u + o) Q.obj.chi) - y| ≤ δ) → ω.Gives K σ h w o u f e γ y δ := by
  subst sum
  have cast {a b : Deg H} (k : IsConvex a.1) (e : a = b) : IsConvex b.1 := e ▸ k
  have plus {a b : Deg H} (x : IsConvex a.1) (y : IsConvex b.1) : IsConvex (a + b).1 := x.add y
  have times {a : Deg H} {t : ℝ} (x : IsConvex a.1) (p : 0 ≤ t) : IsConvex (t • a).1 := x.const_mul p
  have split (i) : long h 0 z z' ω.u ω.p i = h + (ω.u i • (z + z') + ω.p i • z) := by rw [long]; simp [twists]; module
  obtain ⟨s, s0, far⟩ : ∃ s > (0 : ℝ), IsConvex (s • (z + z') - p).1 := far.elim fun t k =>
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop (t * (β + 1))).and (eventually_ge_atTop (t * (α + 1))))).exists.imp fun s => .imp_right fun l =>
      cast (plus k (plus (times legs.1 (sub_nonneg.2 l.1)) (times legs.2 (sub_nonneg.2 l.2)))) (by module)
  obtain ⟨ρ, ρ0, round⟩ : ∃ ρ > (0 : ℝ), IsConvex (h - ρ • Tests.Space.polar H).1 := id am
  have late : Tendsto ω.u ω.𝒰 atTop := tendsto_atTop.2 fun x => ω.ray.eventually (q := fun m _ => x ≤ m) ((eventually_ge_atTop x).mono fun _ l => .of_forall fun _ => l)
  have inside (i) : IsConvex ((long h 0 z z' ω.u ω.p i).1 - D) := by
    rw [split, Submodule.coe_add, add_sub_right_comm]; exact has.add (plus (times (plus legs.1 legs.2) (ω.ray.pos i).1.le) (times legs.1 (ω.ray.pos i).2.le))
  have tall (i) {n : ℝ} (le : n ≤ ω.u i / (ρ * s)) : IsConvex (long h 0 z z' ω.u ω.p i - ρ • (Tests.Space.polar H + n • p)).1 :=
    cast (plus (plus round (times far (div_pos (ω.ray.pos i).1 s0).le)) (plus (times legs.1 (ω.ray.pos i).2.le) (times base.1 (mul_nonneg ρ0.le (sub_nonneg.2 le)))))
      (by rw [split]; match_scalars <;> field)
  have top := late.atTop_div_const (mul_pos ρ0 s0)
  refine ⟨ω.widen norm grows ⟨base.1, cv⟩ ρ0 top (.of_forall fun i => ⟨inside i, tall i le_rfl, mem i⟩), whole, ?_⟩
  rintro K σ o u f e γ₀ y δ Y' Q edge convex ⟨q, q0, tiny, t, spares⟩ cu cf γ0 rounds mean F Ω _ _ _ _ S T φ Γ B A A' N j E _ M M₀ L L' L₀ b k k' R R' π g₁ g₀ U J rest x sites slope η γ
    values le large bed taut onto ker mat cb halves copies
  have all := @(exists_labelled X).choose_spec.choose_spec.2
  rw [← faceCostConst_def, ← faceCount_def] at all
  have c0 := ω.pos; replace γ0 := γ0.trans_le large
  have : ∀ a, IsLat Y.flat.C (L₀.wide.obj a) := have := taut.2.space; inferInstance
  refine (all norm edge grows c0 base.1 base.2 convex.1 convex.2 q0 tiny ρ0 (L₀ := L₀) (u := u + o) (f := f) R' (rest := rest) (K := sites) (Q := Q) (σ := σ) (δ := c * γ) values le γ0 bed whole
    (.of_forall mem) (fun n => ?_) taut onto ker mat cf am cv cb (fun r => ?_) (by simpa only [map_smul, smul_eq_mul] using mean)).trans_eq (by rw [abs_of_pos (mul_pos c0 γ0)]; ring)
  · filter_upwards [top.eventually_ge_atTop n, late.eventually_ge_atTop t] with i x y
    exact ⟨inside i, tall i x, fun j l => cast (b := long h 0 z z' ω.u ω.p i - j • (e - q))
      (plus (spares j l) (plus (times (plus legs.1 legs.2) (sub_nonneg.2 y)) (times legs.1 (ω.ray.pos i).2.le))) (by rw [split]; module)⟩
  obtain ⟨v, v0, sum, halves⟩ := halves r
  refine ⟨_, v, plus (b := (d + 2 + r.1) • f) cu ((Summit.convex P).Convex.nsmul_mem cf _), v0, sum, add_right_comm .., halves, ?_⟩
  exact (rounds copies r).imp fun _ => .imp_right fun all _ _ _ _ ray whole _ _ top rows => (all ray whole top rows).mono fun _ ⟨R, mirrors, close⟩ =>
    ⟨R.weaken large le_rfl, mirrors, fun θ m => (close θ m).trans (mul_le_mul_of_nonneg_left large c0.le)⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
