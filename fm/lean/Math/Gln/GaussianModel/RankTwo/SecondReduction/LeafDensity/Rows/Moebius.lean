import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LineExistence
import Gln.GaussianModel.RankTwo.Points.Grid.LengthComparison

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations hiding lenAt
open GaussianFoundations.Galois Maass Planes Points Points.Grid Filter ValuedField Polynomial Component
open GaussianFoundations.Motives (Qbar)

namespace Rows
variable {p : RayPrime} {β : Type} {Q D e : ℕ} {a b c d : LocalRingAtPrime p}

theorem below_le_moebius {A : Type} [CommRing A] [Algebra (LocalRingAtPrime p) A] (u : IsUnit (a * d - b * c)) {x y : A} (h : (c • x + d • 1) * y = a • x + b • 1) :
    below (LocalRingAtPrime p) x D ≤ (below (LocalRingAtPrime p) y D).map (.mulLeft _ ((c • x + d • 1) ^ (D - 1))) := below_le fun j l => by
  obtain ⟨t, u⟩ := u.exists_left_inv
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  refine ⟨aeval y ((C (t * d) * X + C (-(t * b))) ^ j * (C (-(t * c)) * X + C (t * a)) ^ k), aeval_mem_below ((degree_le_of_natDegree_le
    (natDegree_mul_le_of_le (natDegree_pow_le_of_le j natDegree_linear_le) (natDegree_pow_le_of_le k natDegree_linear_le))).trans_lt (by norm_cast; omega)), ?_⟩
  have u := congrArg (algebraMap _ A) u
  rw [LinearMap.mulLeft_apply, Nat.add_sub_cancel, pow_add, map_mul, map_pow, map_pow, mul_mul_mul_comm, ← mul_pow, ← mul_pow, ← mul_one (x ^ j), ← one_pow k]
  simp only [Algebra.smul_def, map_mul, map_sub, map_add, map_neg, map_one, aeval_C, aeval_X] at h u ⊢
  congr 2
  · rw [one_pow]; linear_combination algebraMap _ A t * algebraMap _ A d * h + x * u
  · rw [one_pow]; linear_combination u - algebraMap _ A t * algebraMap _ A c * h

theorem exists_moebius {x y : LocalRingAtPrime p} (u : IsUnit (a * d - b * c)) (h : (c * x + d) * y = a * x + b) :
    ∃ φ : Jet p y e →ₐ[LocalRingAtPrime p] Jet p x e, (c • Jet.var .. + d • 1) * φ (.var ..) = a • .var .. + b • 1 := by
  have u : IsUnit (c * x + d) := isUnit_of_dvd_unit ⟨a - c * y, by linear_combination c * h⟩ u
  obtain ⟨w, k⟩ := (IsNilpotent.isUnit_add_left_of_commute (.smul ⟨e, Jet.var_pow (c := x) (d := e)⟩ c) (u.map (algebraMap ..)) (.all ..)).exists_left_inv
  have h := congrArg (algebraMap _ (Jet p x e)) h
  simp only [Algebra.smul_def, map_mul, map_add] at h k ⊢
  refine ⟨Jet.lift (x := algebraMap _ _ y + w * algebraMap _ _ (a - c * y) * (.var .. - algebraMap _ _ x)) (by simp [mul_pow, Jet.var_pow]), ?_⟩
  rw [Jet.lift_var, map_sub, map_mul]
  linear_combination h + (algebraMap _ _ a - algebraMap _ _ c * algebraMap _ _ y) * (Jet.var p x e - algebraMap _ _ x) * k

theorem dominated_moebius {s : Finset β} {x y : β → LocalRingAtPrime p} (u : IsUnit (a * d - b * c)) (h : ∀ k ∈ s, (c * x k + d) * y k = a * x k + b) (l : D ≤ Q) (l' : e ≤ Q) (m) :
    Dominated s m (cutAt (LocalRingAtPrime p) Q D).range (fun k => (jet Q (x k) e).ker) (cutAt (LocalRingAtPrime p) Q D).range fun k => (jet Q (y k) e).ker := by
  classical
  choose φ k using fun k : s => exists_moebius (e := e) u (h k k.2)
  refine .of_maps (fun _ => jet_surjective l') (fun k => if m : k ∈ s then .mulLeft _ ((c • Jet.var .. + d • 1) ^ (D - 1)) ∘ₗ (φ ⟨k, m⟩).toLinearMap else 0) ?_
  rintro _ ⟨v, rfl⟩
  have := below_le_moebius (D := D) u (x := fun k : s => Jet.var p (x k) e) (y := fun k => φ k (.var ..)) (funext k)
  rw [← range_evalAt_cutAt _ l, ← range_evalAt_cutAt _ l] at this
  obtain ⟨_, ⟨w, rfl⟩, h⟩ := this ⟨v, rfl⟩
  refine ⟨_, ⟨w, rfl⟩, fun k m => ⟨0, ?_⟩⟩
  have := congrArg (Pi.evalAlgHom (LocalRingAtPrime p) _ ⟨k, m⟩) h
  simp only [LinearMap.mulLeft_apply, LinearMap.comp_apply, map_mul, map_evalAt] at this
  simpa [m, sub_eq_zero, map_evalAt] using this

variable (Q) in
def dilate (c : LocalRingAtPrime p) : Module.End (LocalRingAtPrime p) (Fin Q → LocalRingAtPrime p) := .pi fun j => c ^ j.1 • .proj j

theorem map_dilate_le (x : LocalRingAtPrime p) : (jet Q (c * x) e).ker.map (dilate Q c) ≤ (jet Q x e).ker := Submodule.map_le_iff_le_comap.2 fun v h => by
  have := congrArg (Jet.lift (x := c • Jet.var p x e) (by simp [Algebra.smul_def, ← mul_sub, mul_pow, Jet.var_pow])) (LinearMap.mem_ker.1 h)
  rw [map_evalAt, map_zero] at this
  simpa [evalAt, Fintype.linearCombination_apply, dilate, _root_.smul_pow, smul_smul, mul_comm] using this

theorem range_le_dilate (h : d ∣ c) : ((c ^ D • 1) * cutAt (LocalRingAtPrime p) Q D).range ≤ (dilate Q d).range := by
  rintro _ ⟨v, rfl⟩
  have (j : Fin Q) : d ^ j.1 ∣ ((c ^ D • 1) * cutAt (LocalRingAtPrime p) Q D : Module.End ..) v j := by
    by_cases l : j.1 < D <;> simp [l]
    exact (pow_dvd_pow_of_dvd_of_le h l.le).mul_right _
  choose w e using this
  exact ⟨w, funext fun j => (e j).symm⟩

end Rows

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {β : Type} {Λ : Levels W} {l : F.I → ℝ} {n M : ℕ} {Θ v : ℝ}
  {s : Finset β} {B : β → F.K.Sub Unit}

variable (F) in
abbrev Rows.Int : Type := ∀ i, LocalRingAtPrime (F.p i)

abbrev Rows.Int.val (k : Rows.Int F) (i : F.I) : Qbar := LocalRingAtPrime.toQbar _ (k i)

theorem Rows.lenAt_moebius {x y : β → Int F} (a b c d : Int F) (u : ∀ᶠ i in F.𝒰, IsUnit (a i * d i - b i * c i))
    (h : ∀ j ∈ s, ∀ᶠ i in F.𝒰, (c i * x j i + d i) * y j i = a i * x j i + b i) (p : 0 ≤ Θ) (hv : v ∈ Set.Icc 0 1) (o : ∀ j, On Λ.sitesᶜ (B j)) :
    lenAt s Θ (lat (polys F Λ l v)) (fun j => zeros F Λ l (x j).val n ⊔ B j) = lenAt s Θ (lat (polys F Λ l v)) fun j => zeros F Λ l (y j).val n ⊔ B j := by
  have key {x y : β → Int F} (a b c d : Int F) (u : ∀ᶠ i in F.𝒰, IsUnit (a i * d i - b i * c i))
      (h : ∀ j ∈ s, ∀ᶠ i in F.𝒰, (c i * x j i + d i) * y j i = a i * x j i + b i) :=
    (Action.model F Λ l).rep.len_le (s := s) (U := fun j => (cutAt _ _ ⌊v * Λ.width (l j.1) j.2⌋₊).range) (U' := fun j => (cutAt _ _ ⌊v * Λ.width (l j.1) j.2⌋₊).range)
      (Z := fun k j => (jet _ (x k j.1) (Λ.width (l j.1) j.2 / n)).ker) (Z' := fun k j => (jet _ (y k j.1) (Λ.width (l j.1) j.2 / n)).ker)
      ((u.and (s.eventually_all.2 h)).mono fun _ h => univ_mem' (f := (τ.𝒰 : Filter τ)) fun _ =>
        dominated_moebius h.1 h.2 (Nat.floor_le_of_le (mul_le_of_le_one_left (by simp) hv.2)) (Nat.div_le_self ..) _) ((base F).ratio_nat p) le_rfl (lies_ball _ 0) o
  simp only [← Action.zeros_model, ← Action.polys_model _ _ _ hv.1, Rep.lat_polys]
  refine le_antisymm (by simpa [Rep.zeros] using key a b c d u h) ?_
  simpa [Rep.zeros] using key (x := y) (y := x) d (-b) (-c) a (u.mono fun _ => by simp [mul_comm]) fun j m => (h j m).mono fun _ h => by simp; linear_combination -h

theorem lenAt_moebius {x y : β → Slope F} (γ : F.I → Matrix (Fin 2) (Fin 2) FldInt) (u : ∀ᶠ i in F.𝒰, (F.p i).residue (γ i).det ≠ 0)
    (h : ∀ j ∈ s, ∀ᶠ i in F.𝒰, (intEmb (γ i 1 0) * (x j).val i + intEmb (γ i 1 1)) * (y j).val i = intEmb (γ i 0 0) * (x j).val i + intEmb (γ i 0 1)) (p : 0 ≤ Θ) (hv : v ∈ Set.Icc 0 1)
    (o : ∀ j, On Λ.sitesᶜ (B j)) : lenAt s Θ (lat (polys F Λ l v)) (fun j => zeros F Λ l (fun i => (x j).val i) n ⊔ B j) =
      lenAt s Θ (lat (polys F Λ l v)) fun j => zeros F Λ l (fun i => (y j).val i) n ⊔ B j := by
  simp only [← zeros_num]
  let e (a b) : Rows.Int F := fun i => algebraMap _ _ (γ i a b)
  refine Rows.lenAt_moebius (e 0 0) (e 0 1) (e 1 0) (e 1 1) (u.mono fun _ h => by simpa [Matrix.det_fin_two] using LocalRingAtPrime.isUnit_iff.2 h) (fun j m => ?_) p hv o
  filter_upwards [h j m, (x j).toQbar_num, (y j).toQbar_num] with i h a b
  exact Rows.toQbar_injective _ (by simpa [← a, ← b, e] using h)

theorem Rows.opImage_ball (f : Laurent.Op F.K) (t) : opImage f (ball t) = twist t (opImage f (ball 0)) := by simp [opImage]

theorem Rows.lenAt_le_dilate (k : β → Int F) (pos : 0 < M) (p : 0 ≤ Θ) (hv : 0 ≤ v) (o : ∀ j, On Λ.sitesᶜ (B j)) :
    lenAt s Θ (lat (polys F Λ (low F M) v)) (fun j => zeros F Λ (low F M) (k j).val n ⊔ B j) ≤
      len (ball 0) (ball Θ ⊔ s.inf fun j => ball (v * M + Θ) ⊔ sub (zeros F Λ (low F M) (fun i => -(intEmb (F.p i).gen * (k j).val i)) n ⊔ B j)) := by
  let ψ := (Action.model F Λ (low F M)).rep
  let a (j : F.I × τ) := dilate (Λ.width M j.2) (-LocalRingAtPrime.gen (F.p j.1))
  have top : twist (v * M) (lat (polys F Λ (low F M) v)) ≤ opImage (ψ.hom a) (ball 0) := by
    refine le_trans (le_of_eq ?_) (ψ.image_le (.of_forall fun j => range_le_dilate (D := ⌊v * Λ.width M j.2⌋₊) (LocalRingAtPrime.associated_gen (F.p j.1)).dvd.neg_left))
    have := (Action.var F Λ (low F M) pos 1 (fun _ => ⟨0, rfl⟩) (by simp)).ratio_floor hv
    rw [← Action.polys_model _ _ _ hv, Rep.lat_polys, Rep.mod_range, ← Rows.opImage_ball, ← ψ.scalar (by simpa using this), ← Grid.opImage_mul, ← map_mul]
    congr 2 with j : 1
    simp
  have bot (j) : opImage (ψ.hom a) (ball (v * M + Θ) ⊔ sub (zeros F Λ (low F M) (fun i => -(intEmb (F.p i).gen * (k j).val i)) n ⊔ B j)) ≤
      ball (v * M + Θ) ⊔ sub (zeros F Λ (low F M) (k j).val n ⊔ B j) := by
    have e := Action.zeros_model F Λ (low F M) (fun i => -LocalRingAtPrime.gen (F.p i) * k j i) n
    conv_rhs at e => simp only [map_mul, map_neg, LocalRingAtPrime.toQbar_algebraMap, neg_mul]
    rw [← e, ← Action.zeros_model]
    simp only [Hom.map_sup, Grid.opImage_sup]
    exact sup_le_sup (ψ.stable _ (by sites)) (sup_le_sup (ψ.image_space (.of_forall fun _ => map_dilate_le _)) (ψ.stable _ (by sites [o j])))
  have i := ψ.integral a
  have b := ball_le_inf s (v * M + Θ) fun j => zeros F Λ (low F M) (k j).val n ⊔ B j
  rw [lenAt, ← len_twist (v * M) _ _ (within_inf (lat_le_ball _))]
  simp only [Hom.map_finsetInf, Hom.map_sup (twist _), twist_ball, twist_sub, Function.comp_def]
  refine le_trans (le_of_eq ?_) ((len_sup_twist_mono top (le_refl (s.inf fun j => ball (v * M + Θ) ⊔ sub (zeros F Λ (low F M) (k j).val n ⊔ B j))) p
    (le_sup_of_le_right i).within).trans
    (le_trans (len_mono_right _ ?_ ⟨Θ, ?_⟩) (len_relImage_le (sub (ψ.hom a).graph) _ _)))
  · rw [sup_of_le_left (le_trans (by grw [lat_le_ball]; simp [add_comm]) b)]
  · rw [← opImage, Grid.opImage_sup, Rows.opImage_ball, sup_comm]
    exact sup_le_sup_right (Finset.le_inf fun j m => (Grid.opImage_mono (Finset.inf_le m)).trans (bot j)) _
  · exact (Rows.opImage_ball ..).ge.trans (Grid.opImage_mono le_sup_left)

end RankTwoForms.Integers.Dense
