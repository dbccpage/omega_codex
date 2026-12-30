import Gln.GaussianModel.QuaternionForms.Disc.Comparison.Action
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.ChangeOfBasis
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Theorems

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function Filter MulOpposite
open PowerSeries (X C coeff)
open scoped PowerSeries Pointwise ENNReal

variable {R F F' E : Type} [NRing R] [VField F] [VField F'] [VField E] {T : SeriesSpace F} {U : Space F'} {c : Const F →ᵣ 𝒪 F'} {y : Point c}
  {K : RIdeal (𝒪 F)⟦X⟧} {a : 𝒪 F} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

theorem apart_of_frames (h : z ⫫ T.frames 0) : z ⫫ T.frame := T.frames_zero_fst ▸ Frame.apart_fst h

theorem isKernel_top : T.IsKernel ⊤ := ⟨.of_fixed (by simp), by simp, 0, 0, 0, by simp, by simp, by simp, by simp⟩

theorem exists_generator [VComplete F] (h : T.IsKernel K) : ∃ f, Lies (range (T.frames 0)) f ∧ img f = K :=
  let ⟨f, _, _, _, l, e, _⟩ := h.exists_division; ⟨f, (lies_prod.1 l).1, e⟩

theorem C_mem_stab_img {A : Type} [NRing A] {f : A⟦X⟧} {z : Frame} (l : Lies (range z) (img f)) (x : A →ᵣ R) {b : R} (k : b ⫫ z) :
    C b ∈ RIdeal.stab (img (x.series f)) := mem_stab_of_apart <| (l.of_frame (Series.C_apart₁ k)).symm.of fun g e => by
  simpa using congrArg (RIdeal.push x.series) e

theorem C_mem_stab [VComplete F] (h : T.IsKernel K) (x : 𝒪 F →ᵣ R) {b : R} (k : b ⫫ T.frame) : C b ∈ RIdeal.stab (K.push x.series) := by
  obtain ⟨f, -, rfl⟩ := exists_generator h
  simpa using C_mem_stab_img h.lies x k

theorem Split.gauge_eq {m} (S : Split (Const F) m) (d : Const F →ᵣ R) (G : Gauge Rᵐᵒᵖ) {I : RIdeal R⟦X⟧} {z : Frame} (p : S.e ⫫ z)
    (h : ∀ b, b ⫫ z → C (d b) ∈ RIdeal.stab I) : G ⊤ ((S.map d.toRingHom).pull I) = .ofReal (m * ‖S.e‖) * G.along MvPowerSeries.C ⊤ I := by
  rw [Split.gauge_pull, ENNReal.ofReal_mul (by simp), ENNReal.ofReal_natCast, mul_assoc]
  have := gauge_img_apart (Z := R⟦X⟧) (G.along MvPowerSeries.C) ((Series.constHom Unit R).comp d) (I := I) (z := z) h p
  rw [← this]; rfl

variable (T U y) in
structure Chart where
  m : ℕ
  S : Split (Const F) m
  apart : S.e ⫫ T.frame
  lies : Lies (range (T.frames 0)) S
  sites : Lies (range (T.frames 0)) U.sites
  const {b : Const F} : b ⫫ U.sites → ∀ φ n, U.on (c b) φ n = c b * φ n
  act {a : 𝒪 F} : a ⫫ T.frames 0 → ∀ i φ, ser ((S.map c.toRingHom).β i (U.on (y a) φ)) = T.actOver c a * ser ((S.map c.toRingHom).β i φ)

namespace Chart

variable (Γ : Chart T U y)

def weight : ℝ≥0∞ := .ofReal (Γ.m * ‖Γ.S.e‖)

def ker (K : RIdeal (𝒪 F)⟦X⟧) : Submodule (𝒪 F')ᵐᵒᵖ (ℕ → 𝒪 F') := (Γ.S.map c.toRingHom).pull (K.push y.hom.series)

@[simp] theorem ker_top : Γ.ker ⊤ = ⊤ := by simp [ker]
theorem e_apart (h : z ⫫ T.frames 0) : Γ.S.e ⫫ z := (Γ.lies.of_frame h).symm.of fun _ e => by rw [← Split.smul_e, e]

theorem e_apart_act (h : a ⫫ T.frames 0) : Γ.S.e ⫫ T.act a := (Act.apply_apart (T.act_apart Γ.apart.symm) (Γ.e_apart h).symm).symm

inductive Means (T : SeriesSpace F) (y : Point c) : Expr U → Pair F → Prop
  | fst {a : 𝒪 F} (h : y a ⫫ U.sites) : a ⫫ T.frames 0 → Means T y (.x (y a) h) (ConfigurationRing.var F 0 a)
  | snd {a : 𝒪 F} (h : y a ⫫ U.sites) : a ⫫ T.frames 0 → Means T y (.y (y a) h) (ConfigurationRing.var F 1 a)
  | add {a a' : Expr U} {b b' : Pair F} : Means T y a b → Means T y a' b' → Means T y (a.add a') (b + b')
  | mul {a a' : Expr U} {b b' : Pair F} : Means T y a b → Means T y a' b' → Means T y (a.mul a') (b * b')

variable {a : Expr U} {b : Pair F}

theorem Means.apart (h : Means T y a b) : b ⫫ T.frames 0 := by induction h <;> apart

theorem Means.value (h : Means T y a b) {d : Const F' →ᵣ 𝒪 E} {p' q' : Point d} {e : Const F →ᵣ R} {p q : Point e} (φ : R →ᵣ 𝒪 E)
    (k : ∀ a, p' (y a) = φ (p a)) (l : ∀ a, q' (y a) = φ (q a)) : a.value p' q' = φ (p.pair q b) := by induction h <;> simp [Expr.value, *]

include Γ in
theorem exists_expr (b : Pair F) : ∃ a : Expr U, Means T y a (fresh (T.frames 0) 0 b) := by
  have x a : ∃ e : Expr U, Means T y e (ConfigurationRing.var F 0 (fresh (T.frames 0) 0 a)) := ⟨_, .fst (Γ.sites.of_frame (y.hom.apart (fresh_apart _ 0 a))) (by simp)⟩
  let Q : Subring (Pair F) :=
    { carrier := {b | ∃ a : Expr U, Means T y a b}
      zero_mem' := by simpa using x 0
      one_mem' := by simpa using x 1
      add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩
      mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩
      neg_mem' := fun ⟨_, h⟩ => let ⟨_, k⟩ := x (-1); ⟨_, by simpa using k.mul h⟩ }
  have v i a : fresh (T.frames 0) 0 (ConfigurationRing.var F i a) ∈ Q := by
    rw [← map_fresh]; fin_cases i; exacts [x a, ⟨_, .snd (Γ.sites.of_frame (y.hom.apart (fresh_apart _ 0 a))) (by simp)⟩]
  exact RTensor.mem (Q := Q.comap (freshHom (T.frames 0) 0)) (fun a => by have := v 0 (𝒪.ofConst F a); rwa [Point.const] at this) v b

theorem means (h : Means T y a b) : Γ.S.e ⫫ T.pair b ∧
    ∀ i φ, ser ((Γ.S.map c.toRingHom).β i (a.on φ)) = y.hom.series (T.pair b) * ser ((Γ.S.map c.toRingHom).β i φ) := by
  induction h with
  | fst _ h =>
    rw [T.pair_fst h, T.actOver_apply, NHom.series_series, y.hom_comp]
    exact ⟨(NHom.apart _ (Γ.e_apart_act h).symm).symm, Γ.act h⟩
  | @snd a _ h =>
    have := Γ.e_apart h
    rw [T.pair_snd h]
    refine ⟨by apart, fun i φ => ?_⟩
    rw [show Expr.on _ φ = y a • φ from rfl, Row.apply_const_mul]
    · ext n : 1; simp
    · exact fun m n => by simpa using (c.apart (Row.entry_apart (Split.β_apart (Γ.lies.of_frame (y.hom.apart h)).symm))).comm
  | add _ _ h k => exact ⟨by simpa using (add_apart h.1.symm k.1.symm).symm, by simp only [Expr.on, map_add, h.2, k.2, add_mul, implies_true]⟩
  | mul _ _ h k => exact ⟨by simpa using (mul_apart h.1.symm k.1.symm).symm, by simp only [Expr.on, map_mul, h.2, k.2, mul_assoc, implies_true]⟩

theorem len_eq [VComplete F] (o : Bijective y.hom) (d : y.depth ≠ 0) (k : T.IsKernel K) (h : Means T y a b) :
    Len ⊤ (.span (𝒪 F')ᵐᵒᵖ (Γ.ker K ∪ range a.on)) = Γ.weight * (y.depth * SLen ⊤ (K ⊔ img (T.pair b))) := by
  obtain ⟨p, e⟩ := Γ.means h
  have comm {e : Const F} (p : e ⫫ T.pair b) : Commute (C (c e)) (y.hom.series (T.pair b)) :=
    (y.hom.series.apart (Series.C_apart₁ (c.apart p)).symm).symm.comm
  have m := comm p
  obtain ⟨z, q, l⟩ := (Γ.apart.symm.prod p.symm).exists_frame
  rw [Split.range_eq (Γ.S.map c.toRingHom) m e, Submodule.span_union, Submodule.span_eq, Submodule.span_eq, ker,
    ← Split.pull_sup (Γ.S.map c.toRingHom) (C_mem_stab k _ (c.apart Γ.apart)) m.mem_stab, Γ.S.gauge_eq c _ q.symm, ← len_push o d]
  · simp [weight]
  · intro e s
    obtain ⟨s, t⟩ := apart_prod.1 (l.of_frame s)
    exact RIdeal.mem_stab_sup (C_mem_stab k _ (c.apart s)) (comm t).mem_stab

end Chart

theorem len_copy (g : 𝔖) (I : RIdeal (𝒪 F)⟦X⟧) : SLen ⊤ (g • I) = SLen ⊤ I := by
  rw [RIdeal.copy_eq_push, ← one_mul (SLen ⊤ I)]
  convert along_push' (φ := MulSemiringAction.toRingHom 𝔖 (𝒪 F) g) (G := Len) (G' := Len) (w := 1) (MulAction.bijective g) (fun I => ?_) ⊤ I
  · simp
  · rfl
  · rw [Len_top, Len_top]; exact iInf_pull (MulAction.surjective g) (by simp) one_ne_zero ENNReal.one_ne_top I

theorem len_pair_copy (k : T.IsKernel K) {b : Pair F} {g : 𝔖} (h : b ⫫ T.frames 0) (l : g • b ⫫ T.frames 0) :
    SLen ⊤ (K ⊔ img (T.pair (g • b))) = SLen ⊤ (K ⊔ img (T.pair b)) := by
  obtain ⟨p, e, f⟩ := h.exists_glue (g := g) (h := 1) (by simpa)
  rw [one_smul] at f
  rw [← e, ← len_copy p (K ⊔ img (T.pair b)), RIdeal.copy_sup, RIdeal.copy_img,
    Act.smul_eq_iff.1 (T.lies_pair.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 f))),
    k.lies.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 (by rw [← T.frames_zero_fst, Frame.smul_fst, f])))]

end QuaternionForms.DiscComparison
