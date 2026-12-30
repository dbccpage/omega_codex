import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Descent.GenericFibres
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing ZeroObject FormsAsCovers.Rate.Fast
open RamanujanBound.Descent hiding Pencil

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D]

theorem mul_vert_le (P : Pencil D) (σ : Stability D) (n : ℕ) (E) : n * P.vert σ E ≤ σ.mass E + σ.mass (P.tw n E) := by
  have t := (isExt_twist_fibres P (List.nodup_range (n := n)) (a := 0) (b := n) (by simp) E).iso₁ (P.zero E)
  have := P.fibre_sum_le_length_mul (E := E) (l := .range n) (-σ.mass ·) (c := -P.vert σ E) (by simp [σ.mass_zero (isZero_zero D)]) (by simp) fun j _ => neg_le_neg (P.vert_le σ j E)
  rw [List.length_range] at this
  linarith [σ.isNorm.le₃ t]

theorem mass_sub_le {σ : Stability D} {A E Q : D} {θ} (t : IsExt A E Q) (a : σ.below (θ + 2 * π / 3) A) (b : σ.above θ Q) : σ.mass A ≤ 144 * σ.mass E := by
  have h := low_ext σ t.inv (θ + 2 * π / 3) (θ + π)
  rw [low, σ.mass_iso a.loIso] at h
  linarith [low_eq_zero (b.shift (θ := θ + π) (-1)) _ le_rfl, low_le σ (θ + π) E]

open RamanujanBound.Axes
open FormsAsCovers.Shear (sec move twAdd)
open Grand.GradedComplexes (Kills)
open scoped Grand.GradedComplexes
open Language.Thick (len_coh homologyLength_cone_eq_sub_hrank)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R]

theorem size_cone_sec [Module ℝ G] (h g : G) (x : Subring.center B) (X : 𝔸.Mod R) : size h (cone (sec x g X)) = loss h g x.1 X := by
  obtain ⟨K, i, s, -⟩ := Same.exists_model (s := .refl) 𝔸 X.obj
  rw [size_eq_sum, loss_eq_sum]
  refine Finset.sum_congr rfl fun n _ => (hasSum_row ..).unique ((hasSum_row ..).congr_fun fun j => ?_)
  have e j : (Large.hrank (sec x g X).hom (n • h) j).toReal = (Large.hrank (Language.Thick.mul (n • h) (n • h + g) x.1 X).hom 0 j).toReal := by
    rw [Language.Thick.hrank_model i (c := n • h) (d := n • h + g) (by simp) (by simp) (s _) (s _), ← Large.hrank_times s i]; rfl
  simp only [len_coh, homologyLength_cone_eq_sub_hrank, e, Language.Thick.hl_down_obj_eq, zero_smul, zero_add]
  simp [Shear.tw, FinPart.map]

theorem noZero_power (L : 𝔸.Line) (k : ℕ) : 𝔸.NoZero {L.x.1 ^ k, L.y.1} := by
  induction k with
  | zero => exact fun _ => ⟨0, Ideal.subset_span (by simp)⟩
  | succ k ih =>
    have h := Tests.Mods.noZero_mul (𝔸 := 𝔸) (s := ![.of L.x L.x_mem ^ k, .of L.y L.y_mem]) (t := ![.of L.x L.x_mem, .of L.y L.y_mem])
      (T := Ideal.span {L.x.1 ^ (k + 1), L.y.1}) (by convert ih; ext; simp [Fin.exists_fin_two, eq_comm]; rfl)
      (by convert L.noZero; ext; simp [Fin.exists_fin_two, eq_comm]) fun i j => by
        have y (z : B) : z * L.y ∈ Ideal.span {L.x.1 ^ (k + 1), L.y.1} := Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        fin_cases i <;> fin_cases j
        exacts [Ideal.subset_span (.inl (pow_succ L.x.1 k).symm), y _, (Subring.mem_center_iff.1 L.y.2 L.x ▸ y _ :), y _]
    simpa [NoZero] using h

variable [Algebra ℚ R] (L : 𝔸.Line) {σ : Stability (𝔸.Mod R)} {T : 𝔸.Mod R → Prop} {M N : 𝔸.Mod R} {τ g : 𝔸.Mod R → ℝ} {n : ℕ} {b γ : ℝ}

theorem fibred_point (turns : σ.Turns σ.toSlicing ((pencil R L).T 1).obj (π / 12)) (kept : IsKept σ (pencil R L) T) (thick : T N) (b0 : 0 ≤ b)
    (small : ∀ y k : ℕ, y + k ≤ n → 144 * σ.mass (cone (sec (L.x ^ k) (k • L.deg) ((pencil R L).tw y N))) ≤ γ)
    (h : ∀ A, IsPart σ M A → T A → ∀ k ≤ 2 * n, sec (L.x ^ k) (k • L.deg) A = 0 → τ A ≤ b * σ.mass A + g A) : Fibred σ (pencil R L) M N τ g n b γ := by
  rintro φ Z H y z abs le top ⟨i, _, t⟩ hi lo made e e0
  obtain ⟨_, _⟩ := abs_le.1 abs
  obtain ⟨k, rfl⟩ := le.dest
  let P := pencil R L
  have gentle := gentle_of_turns turns
  have mem : (L.x ^ k).1 ∈ 𝒜 ((k : ℤ) • L.deg) := natCast_zsmul L.deg k ▸ SetLike.pow_mem_graded k L.x_mem
  let Y := cone (sec (L.x ^ k) ((k : ℤ) • L.deg) (P.tw y Z))
  have u : IsExt (P.tw y Z) (P.tw (y + k : ℕ) Z) Y := (ext_cone _).iso₂ (P.add (a := y) (b := k) rfl Z)
  have far {a} (e : a = L.deg) : Nonempty ((Shear.tw 𝔸 R a).obj Y ≅ Y) := e ▸
    have := 𝔸.isIso_toTwist_cone (P.tw y Z).obj mem L.y_mem (noZero_power L k) ((tri_cone (sec (L.x ^ k) ((k : ℤ) • L.deg) (P.tw y Z))).map (isFin _).ι)
    ⟨ObjectProperty.isoMk _ (@asIso _ _ _ _ _ this).symm⟩
  have same (j : ℕ) : P.tw j Y ≅ Y := j.rec (P.zero Y) fun j ih => (P.add (a := j) (b := 1) rfl Y).symm ≪≫ (P.T 1).mapIso ih ≪≫ (far (one_smul ..)).some
  have v := (u.map (P.T k)).of_iso (P.add (c := (y + k : ℕ)) rfl Z) (.refl _) (same k)
  have mY := (made.tw turns lo.mono k).quot v lo.mono
  have tZ := kept.cut (θ := φ - π / 2) (t.isExt.map (P.T (y + k : ℕ))) lo.mono hi (kept.tw _ thick)
  refine ⟨Y, φ - π / 6, ⟨le_rfl, by angles⟩, u, mY, ?_, ?_⟩
  · obtain ⟨c, -, w⟩ := nine (t.map (P.T y)) ((t.map (P.T y)).map (P.T k)) (Shear.natural_sec (L.x ^ k) _ _)
    have a : σ.above (φ - π / 2) ((cone c)⟦(-1 : ℤ)⟧) := ((ext_cone c).above₃ (θ := φ - 3 * π / 2) (gentle.above_down (by simp) hi)
      (hi.of_iso (P.add (a := y) (b := k) rfl H).symm).mono).shift _
    grw [low_ext σ w.inv (φ - 7 * π / 12) (φ - π / 2), low_eq_zero a _ le_rfl, low_le, zero_add]
    have := small y k top
    rwa [← natCast_zsmul] at this
  · have kill : Kills (.of _ mem * .of _ mem) (𝟙 Y.obj) := by
      simpa using ((Tests.Mods.kills_cone (.of _ mem) (P.tw y Z).obj).src (f := (Shear.coneSec (L.x ^ k) _ _).inv)).left (Shear.coneSec ..).hom
    have deg : (k : ℤ) • L.deg + (k : ℤ) • L.deg = (k + k) • L.deg := by simp [add_smul]
    have drop {a} (e : a = (k + k) • L.deg) : σ.Lowers σ.toSlicing (Shear.tw 𝔸 R a).obj π := by
      rw [e, ← natCast_zsmul]; exact fun _ _ => gentle.above_tw _
    have zero := Grand.GradedComplexes.kills_id.1 (kill.cuts (drop deg) le_rfl (σ.cuts (φ - π / 6) Y)).2
    grw [h _ ⟨mY.hi _, ((v.below₃ lo (gentle.below_tw k lo)).between_hi _).mono⟩ (kept.hi _ (kept.ext₃ v tZ (kept.tw k tZ))) (k + k) (by omega)
      (by rw [← deg, pow_add]; exact ObjectProperty.hom_ext _ zero), σ.mass_hi_le]
    linarith

end FormsAsCovers.Summit.Transport
