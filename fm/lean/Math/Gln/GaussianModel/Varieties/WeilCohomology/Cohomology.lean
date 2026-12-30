import Gln.GaussianModel.Varieties.WeilCohomology.EmbeddedVarieties
import Gln.GaussianModel.Varieties.WeilCohomology.EllipticCurve
import Gln.GaussianModel.Varieties.CycleClasses.Main

noncomputable section
namespace GaussianVarieties.Weil
open CategoryTheory MonoidalCategory RamanujanBound Variety GaussianFoundations.Laurent GaussianCohomology ClassSpace CorrespondenceSpace

abbrev E : Obj := ⟨cubic weierstrass⟩

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R)

open CartesianMonoidalCategory in
theorem Theory.mem_through {C : Type*} [Category C] [CartesianMonoidalCategory C] (T : Theory ℝ C) {E X : C} (u v) :
    T.int (T.pull (lift (snd _ E) (fst .. ≫ snd X X)) v * T.pull (lift (fst .. ≫ fst ..) (snd ..)) u) ∈ T.through E X :=
  Submodule.subset_span ⟨u, T.pull (lift (snd ..) (fst ..)) v, by simp [mul_comm]⟩

variable (R) in
def ordinaryCurve : (ordinary R).Curve E :=
  have O := Cubic.isOrigin R weierstrass
  have Q := O.quaternions.choose_spec
  have h (u) : O.quaternions.choose u ⊚ 𝔥 _ = O.quaternions.choose u := (congrArg _ Q.one).symm.trans (by rw [← Q.mul, mul_one])
  { o := ord R (Cubic.origin weierstrass).sheaf
    j := O.quaternions.choose
    Δ_eq := by
      have (o : ClassSpace E.var R) : Δ E.var = pull (E.var.fst _) o + pull (E.var.snd _) o + 𝔥 o := by simp [𝔥, cross_eq_mul]; abel
      exact (this _).trans (congrArg _ Q.one.symm)
    o_mul u := by
      refine (comp_mult (O.quaternions.choose u) _).symm.trans (?_ : _ = (0 : CorrespondenceSpace E.var E.var R))
      rw [O.mult_eq, comp_box]; exact (congrArg _ (O.app_odd (h u) _)).trans (map_zero _)
    swap u := (transpose_def _).symm.trans (Q.star u).symm
    chi_j u := (trace_def _).symm.trans (trace_quaternion O.square.choose_spec Q u)
    int_j u x := by
      have (φ : CorrespondenceSpace E.var E.var R) (x) : push (E.var.fst _) (φ * pull (E.var.snd _) x) = app φᵀ x := by rw [transpose_eq_push, app_push]
      exact (this ..).trans (O.app_transpose_odd (h u) x)
    fierz p q r s := fierz O.square.choose_spec Q p.map q.map r.map s.map
    Δ_mem X := by
      have (φ : CorrespondenceSpace X.var X.var R) (h : Motive.Through E.var φ) : φ ∈ (ordinary R).through E X := by
        induction h with
        | comp a b => rw [comp_def]; exact (ordinary R).mem_through (E := E) (X := X) b a
        | add _ _ a b => exact Submodule.add_mem _ a b
      exact this _ O.through }

theorem lim_curve (x : CorrespondenceSpace E.var E.var R) : γ.LimCl (fun _ => x) (Λ.frame _ γ 1 x) := Λ.lim_const γ (by simp) x

open CartesianMonoidalCategory in
def scaledCurve : (scaled γ).Curve E :=
  let L := toScaled γ; let K := ordinaryCurve R
  have o : L.To (X := E) (fun _ => K.o) (Λ.frame E.var γ 1 K.o) := Λ.lim_const γ (fun _ => rfl) _
  let j : Quaternion ℝ →ₗ[ℝ] (scaled γ).A (E ⊗ E) := (Λ.frame (E.var.prod E.var) γ 1).toLinearMap ∘ₗ K.j
  have h (u) : L.To (fun _ => K.j u) (j u) := lim_curve ..
  have v (n) : E.S.volAt n = 1 := Blocks.volAt_fixed (fun _ => rfl) n
  { o := Λ.frame E.var γ 1 K.o
    j
    Δ_eq := L.tends.unique (Germs.LimCl.Δ (X := E.var)) (L.tends.add (L.tends.add (L.pull (fst E E) o) (L.pull _ o)) (h 1)) fun _ => by
      rw [v, one_smul]; exact K.Δ_eq
    o_mul u := L.tends.unique (L.mul (L.pull _ o) (h u)) L.tends.zero fun _ => K.o_mul u
    swap u := L.tends.unique (L.pull _ (h u)) (h _) fun _ => K.swap u
    chi_j u := tendsto_nhds_unique (L.chi (L.pull _ (h u))) (by simp [K.chi_j, L, toScaled, v])
    int_j u x := L.tends.unique (L.int (L.mul (h u) (L.pull _ (L.tends.onto x).choose_spec))) L.tends.zero (by simp [K.int_j])
    fierz p q r s u v := L.tends.unique (L.mul (L.pull _ (h u)) (L.pull _ (h v)))
      (L.tends.const _ (L.tends.sum _ fun _ => L.mul (L.pull _ (h _)) (L.pull _ (h _)))) fun _ => K.fierz p q r s u v
    Δ_mem X := by
      obtain ⟨n, u, v, e⟩ := Λ.exists_through X.var γ (Cubic.isOrigin R weierstrass) fun _ => rfl
      simp only [Λ.comp_def] at e
      exact Set.mem_of_eq_of_mem e (Submodule.sum_mem _ fun k _ => (scaled γ).mem_through (E := E) (X := X) (v k) (u k)) }

abbrev super : Super E := (scaledCurve γ).super

def toSuper : (ordinaryCurve R).super.Limit (super γ) :=
  (toScaled γ).super _ _ (fun _ => inv_eq_one.2 (Blocks.volAt_fixed (fun _ => rfl) _)) fun _ => lim_curve ..

open Super Theory.Curve
variable {U V W : Obj}

def toH : Λ W.var γ →ₐ[ℝ] (super γ).H W := (H.of.restrictScalars ℝ).comp (scaledCurve γ).real

variable (x : Λ W.var γ)

@[simp] theorem chi_toH : (toH γ x).chi = Λ.chi x := chi_real (scaledCurve γ) x
@[simp] theorem par_toH : (toH γ x).par = toH γ x := H.par_of _
@[simp] theorem conj_toH : (toH γ x).conj = toH γ x := (H.conj_of _).trans (congrArg H.of (conj_real (scaledCurve γ) x))
theorem pull_toH (f : V ⟶ W) : H.pull f (toH γ x) = toH γ (Λ.pull f.map x) := (H.of_pull ..).symm.trans (congrArg H.of (real_pull (scaledCurve γ) f x).symm)
theorem commute_toH (y) : Commute (toH γ x) y := H.of_comm ..
theorem toH_injective : Function.Injective (toH γ (W := W)) := H.of_injective.comp (scaledCurve γ).real_injective

theorem exists_toH (y : (super γ).H W) : ∃ a b, H.of y.even = toH γ a + Complex.I • toH γ b :=
  have ⟨a, b, e⟩ := exists_real _ y.even; ⟨a, b, by rw [e, map_add, map_smul]; rfl⟩

theorem mem_span_toH {s : Set (Λ W.var γ)} {t} (h : Submodule.span ℝ s = ⊤) (l : ∀ a ∈ s, toH γ a ∈ t) {y : (super γ).H W} (e : y.par = y) : y ∈ Submodule.span ℂ t := by
  have (a : Λ W.var γ) : toH γ a ∈ Submodule.span ℂ t := Submodule.span_mono (Set.image_subset_iff.2 l) <|
    Submodule.span_le_restrictScalars ℝ ℂ _ (Submodule.apply_mem_span_image_of_mem_span (toH γ).toLinearMap (h.ge (x := a) trivial))
  obtain ⟨a, b, k⟩ := exists_toH γ y
  rw [show y = .of y.even by rw [H.of_even, e]; module, k]
  exact add_mem (this a) (Submodule.smul_mem _ _ (this b))

theorem chi_ext {u : Λ U.var γ} {v : Λ V.var γ} {f : U ⟶ W} {g : V ⟶ W} (h : ∀ a, Λ.chi (Λ.pull f.map a * u) = Λ.chi (Λ.pull g.map a * v)) (y) :
    (toH γ u * H.pull f y).chi = (toH γ v * H.pull g y).chi := by
  have {U : Obj} (u : Λ U.var γ) (f : U ⟶ W) : (toH γ u * H.pull f y).chi = (toH γ u * H.pull f (H.of y.even)).chi :=
    congrArg (super γ).chi ((H.even_of_mul ..).trans (H.even_of_mul (H.pull f (H.of y.even)) _).symm)
  obtain ⟨a, b, e⟩ := exists_toH γ y
  simp only [this, e, mul_add, mul_smul_comm, ← map_mul, map_add, map_smul, pull_toH, chi_toH, mul_comm u, mul_comm v, h]

theorem chi_push_mul (f : V ⟶ W) (v y) : (toH γ (Λ.push f.map v) * y).chi = (toH γ v * H.pull f y).chi := by
  rw [← chi_ext γ (u := Λ.push f.map v) (v := v) (f := 𝟙 W) (g := f) fun a => ?_, H.pull_id]
  exact tendsto_nhds_unique ((a.lim.pull (.id _)).mul (v.lim.push f.map)).chi (((a.lim.pull f.map).mul v.lim).chi.congr fun _ => by simp [ClassSpace.mul_push]; field_simp [γ.volAt_ne])

end GaussianVarieties.Weil
