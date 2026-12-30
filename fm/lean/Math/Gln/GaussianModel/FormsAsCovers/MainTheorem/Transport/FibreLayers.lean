import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.SheafDescent

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Real FormsAsCovers.Rate.Fast ZeroObject
open RamanujanBound.Descent (cone ext_cone tri_cone ext_comp)
open FormsAsCovers.Shear (tw sec twAdd twZero)
open Grand.GradedComplexes (Kills kills_id)
open scoped Grand.GradedComplexes

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] (L : 𝔸.Line) {σ : Stability (𝔸.Mod R)} {M A E : 𝔸.Mod R} {τ : 𝔸.Mod R → ℝ} {g : Cost (𝔸.Mod R)}
  {a c ω φ ψ : ℝ} {j k : ℕ}

abbrev OnPoint (E : 𝔸.Mod R) : Prop := Large.Nil (.of L.x L.x_mem) E.obj

theorem pointClass : Tests.IsTriClass (OnPoint (R := R) L) :=
  ⟨fun z => (Tests.Mods.nilClass _).zero ((isFin _).ι.map_isZero z), fun n h => (Tests.Mods.nilClass _).iso (FinPart.shiftIso _ n).symm h.shift,
    fun t => Large.Nil.ext (FinPart.isExt_iff.1 t)⟩

variable {L}

theorem sec_eq_zero : sec (L.x ^ k) (k • L.deg) E = 0 ↔ Kills (.of L.x L.x_mem ^ k) (𝟙 E.obj) := by
  rw [kills_id, show (.of L.x L.x_mem ^ k : Axes.Form 𝒜).cen = L.x ^ k from Subtype.ext rfl, show (.of L.x L.x_mem ^ k : Axes.Form 𝒜).g = k • L.deg from rfl,
    ← (isFin _).ι.map_eq_zero_iff]
  rfl

theorem OnPoint.same (h : OnPoint L E) : ∀ n : ℕ, Nonempty ((tw 𝔸 R (n • L.deg)).obj E ≅ E)
  | 0 => ⟨twZero (zero_smul ..) E⟩
  | n + 1 => by
    have := (tri_cone (E.obj.times L.y L.deg)).isIso_left.2 <| Large.isZero_of_nil L.noZero <| by
      rintro _ (rfl | rfl)
      exacts [⟨.of L.x L.x_mem, rfl, Grand.GradedComplexes.nil_cone' h _⟩, ⟨.of L.y L.y_mem, rfl, Grand.GradedComplexes.nil_cone (.of L.y L.y_mem) _⟩]
    exact ⟨(twAdd (succ_nsmul ..).symm E).symm ≪≫ Functor.mapIso _ (h.same n).some ≪≫ ObjectProperty.isoMk _ (@asIso _ _ _ _ _ this).symm⟩

variable [Algebra ℚ R] (gentle : (pencil R L).Gentle σ)
include gentle

theorem kills_cuts (h : Kills (.of L.x L.x_mem ^ k) (𝟙 E.obj)) (θ) :
    Kills (.of L.x L.x_mem ^ k) (𝟙 (σ.lo θ E).obj) ∧ Kills (.of L.x L.x_mem ^ k) (𝟙 (σ.hi θ E).obj) := h.cuts (by
  change σ.Lowers _ (tw 𝔸 R (k • L.deg)).obj π
  rw [← natCast_zsmul]; exact fun _ _ => gentle.above_tw _) le_rfl (σ.cuts θ E)

variable (add : TriAdditive τ) (a0 : 0 ≤ a) (bound : ∀ E, IsPart σ M E → g.Thick E → sec (L.x ^ 2) (2 • L.deg) E = 0 → |τ E| ≤ a * σ.mass E + g E)
include add a0 bound

set_option maxHeartbeats 800000 in
theorem sector_layers (p : IsPart σ M A) (i : Light σ g c ω j A) (b : σ.Between ψ φ A) (kill : Kills (.of L.x L.x_mem ^ k) (𝟙 A.obj))
    (lo : -(2 * π / 3) ≤ ψ := by angles) (hi : φ ≤ π / 6 := by angles) (wide : φ ≤ ψ + 2 * π / 3 := by angles) (le : ψ ≤ φ := by angles) :
    |τ A| ≤ 2 * a * σ.mass A + k * (c ^ (j + 3) * ω) := by
  have on {E} (e : E ≅ A) : OnPoint L E := (pointClass L).iso e.symm (Grand.GradedComplexes.nil_iff.2 ⟨k, kill⟩)
  have coker {E F} (y : E ⟶ F) (e : E ≅ A) (f : F ≅ A) : IsPart σ M (σ.hi ψ (cone y)) ∧ Light σ g c ω (j + 2) (σ.hi ψ (cone y)) ∧ OnPoint L (σ.hi ψ (cone y)) := by
    obtain ⟨I, u, v⟩ := (ext_cone y).assoc' (σ.isExt ψ _)
    have l : σ.below φ I := u.below₂ (b.below.of_iso e.symm) ((σ.below_lo ..).mono le)
    obtain ⟨n, z⟩ := Grand.GradedComplexes.nil_iff.1 ((pointClass L).ext₃ (ext_cone y) (on e) (on f))
    exact ⟨(p.iso f.symm).quot v (l.mono hi) ((σ.above_hi ..).mono lo), (i.iso f.symm).quot v l (σ.above_hi ψ _) wide,
      Grand.GradedComplexes.nil_iff.2 ⟨n, (kills_cuts gentle z ψ).2⟩⟩
  have all {n E F} {y : E ⟶ F} (h : (Shear.point R L).IsPow n y) (e : E ≅ A) (f : F ≅ A) :
      |τ (σ.hi ψ (cone y))| ≤ 2 * a * σ.proj (ψ + π / 3) (σ.hi ψ (cone y)) + n * (c ^ (j + 3) * ω) := by
    induction h with
    | zero y h =>
      have z := Slicing.isZero_hi.2 (.zero (σ := σ.toSlicing) (θ := ψ) ((tri_cone y).isIso_left.1 h))
      simp [add.zero z, (σ.proj_additive _).zero z]
    | @succ n E F y _ ih =>
      have e' : (tw 𝔸 R L.deg).obj E ≅ A := (one_nsmul L.deg ▸ (on e).same 1).some ≪≫ e
      obtain ⟨I, -, Q, bI, -, -, ⟨u, v, s⟩, t⟩ := σ.exists_defect (ext_comp (f := (Shear.point R L).x E) (g := y) rfl) ψ
      obtain ⟨⟨p₁, i₁, n₁⟩, p₂, i₂, n₂⟩ := And.intro (coker ((Shear.point R L).x E ≫ y) e f) (coker y e' f)
      have bQ : σ.Between ψ φ Q := ⟨t.above₁ (σ.above_hi ψ _) (σ.above_hi ψ _),
        s.isExt.below₂ (((ext_cone _).below₃ (b.below.of_iso e.symm) (b.below.of_iso e'.symm)).hi ψ) bI.below.mono⟩
      have two : Kills (.of L.x L.x_mem ^ 2) (𝟙 (cone (sec L.x L.deg E)).obj) := by
        rw [sq]; simpa using ((Tests.Mods.kills_cone (.of _ L.x_mem) E.obj).src (f := (Shear.coneSec L.x _ _).inv)).left (Shear.coneSec ..).hom
      have zero : sec (L.x ^ 2) (2 • L.deg) (σ.hi ψ (cone (sec L.x L.deg E))) = 0 := sec_eq_zero.2 (kills_cuts gentle two ψ).2
      obtain ⟨w, h⟩ := s.desc (sec (L.x ^ 2) (2 • L.deg) Q) ((Shear.natural_sec _ _ u).trans ((zero =≫ _).trans zero_comp))
      have light := (i₁.left t i₂).mono (j + 3)
      have := bound Q (p₁.sub t (bQ.below.mono hi) p₂.2.above) light.thick (by
        rw [← h, bI.below.perp (bQ.above.of_iso (((pointClass L).ext₁ t n₁ n₂).same 2).some.symm) le_rfl w, comp_zero])
      grw [add t, σ.proj_additive _ t, abs_add_le, this, ih e' f, light.le, mass_le_two_mul (θ := ψ + π / 3) bQ.mono]
      push_cast; linarith only
  have f := ((on (.refl A)).same k).some
  have h := all (Shear.isPow_sec L k rfl A) (.refl _) f
  have e := ((ext_cone (0 : 0 ⟶ (tw 𝔸 R (k • L.deg)).obj A)).nonempty_iso₂₃ (isZero_zero _)).some.symm ≪≫ f
  have cut : σ.Cuts ψ _ (cone (sec (L.x ^ k) (k • L.deg) A)) A :=
    ⟨(ext_comp (f := (0 : A ⟶ 0)) (zero_comp.trans (sec_eq_zero.2 kill).symm)).iso₃ e,
      (ext_cone _).below₃ b.below (.zero (isZero_zero _)), b.above⟩
  grw [add.iso cut.hiIso, Shear.proj_le_mass, σ.mass_iso cut.hiIso] at h
  exact h

theorem layers (p : IsPart σ M A) (i : Light σ g c ω 0 A) (zero : sec (L.x ^ k) (k • L.deg) A = 0) : |τ A| ≤ 2 * a * σ.mass A + 2 * k * (c ^ 5 * ω) := by
  obtain ⟨l, h⟩ := kills_cuts (k := k) gentle (sec_eq_zero.1 zero) (-(π / 4))
  grw [add (σ.isExt (-(π / 4)) A), abs_add_le, sector_layers gentle add a0 bound (p.lo _) ((i.lo _).mono 2) (p.2.above.between_lo _) l,
    sector_layers gentle add a0 bound (p.hi _) (i.hi _) (p.2.below.between_hi _) h, ← σ.mass_lo_add_hi (-(π / 4)) A]
  linarith only

end

variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {ι : Type} [Fintype ι] {t : Test H}
  {D : Set (P → ℝ)} {h f : Deg H} {b θ : ι → ℝ} {c B : ℝ} {σ : Stability (Y.Cx H)} {N A : Y.Cx H} {k : ℕ}

theorem cen_pow (p : 0 ≤ f.1) : ∀ n : ℕ, Y.all.cen f 1 ^ n = Y.all.cen (n • f) 1
  | 0 => by rw [zero_smul, pow_zero]; exact Subtype.ext (Tests.Filtration.of_one (F := Y.all) (H := H)).symm
  | n + 1 => by
    rw [pow_succ, cen_pow p n, succ_nsmul]
    exact Subtype.ext ((Y.all.cox H).eqn_add (g := n • f) (g' := f) (nsmul_nonneg p n) p).symm

theorem Rounds.at_point (r : Rounds h 1 c σ) (ample : IsAmple (Y.all.rich H) h) {L : (Y.all.axes H).Line} (eq : L.x = Y.all.cen L.deg 1) (pos : 0 ≤ L.deg.1)
    (small : AreSmall Y (insert (2 • L.deg).1 D) (c⁻¹ • h)) (w : Weighs b θ (1 / 2)) (B0 : 0 ≤ B)
    (bound : Bounded X t (insert (2 • L.deg).1 D) h fun _ E => B * size h E + gauges h b θ E) (fine : IsFine D h N) (p : IsPart σ N A) (thick : IsThick A)
    (zero : sec (L.x ^ k) (k • L.deg) A = 0) : |value t A| ≤ 2 * c ^ 3 * B * size h A + 4 * c * (145 * c ^ 2) ^ 5 * k * gauges h b (2 * θ ·) A := by
  have c1 := r.one_le
  obtain ⟨-, g, e, dom⟩ := small _ (.inl rfl)
  obtain rfl := Subtype.ext e
  have gentle : (pencil _ L).Gentle σ := (r.turns (δ := (2 * c)⁻¹) (by positivity) (dom.smul (x := 2⁻¹) (by simp)).congr).mono
    (by field_simp; linarith only [pi_gt_three])
  grw [layers gentle (additive_value t) (a := c * B * c) (by positivity) (fun E p k z => ?_) p
    ⟨r.isSubobjectBoundedSeminormCost_gauges ample (w.mul two_pos (by norm_num)) (x := 2 * c) (by positivity), thick, (one_mul _).ge⟩ zero, r.mass_le]
  · dsimp only; linarith only
  · rw [eq, cen_pow pos] at z
    grw [(r.part small fine p z k).le w B0 (by positivity) (by rwa [one_smul]), r.le_mass, mul_assoc (c * B)]

end FormsAsCovers.Summit.Transport
