import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.CanonicalPoint
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main

noncomputable section
namespace SteinbergRankThree.Gauss.Primes.Numbers
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
open GaussianFoundations.Nullstellensatz
open Maass.Adic (Scalars)
open Maass.Reduction (Induces)
open Maass.Reduction.Valuation (HasConstants)
open Maass.Reduction.ValuationRanks.Valuations (diag poles smul_def)

variable {K F k : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem graph_eq_weigh (c : K.Map Unit Unit) (f : Mat ι κ) (X : K.Sub ι) :
    X.comap .fst ⊓ ((diag κ c).comp (.ofMat f)).graph = (weigh (Sum.elim 1 fun _ => c)).image (X.map (.pair 1 f)) := by
  rw [← Lin.Map.image_ofMat, ← Lin.Map.image_comp]
  refine le_antisymm (fun v m => Lin.Map.mem_image.2 ⟨_, m.1, ?_⟩) (Lin.Map.image_le_iff.2 fun u m => by simpa [Lin.Map.mem_graph, diag_eq_smul, funext_iff])
  ext (_ | i); exacts [by simp, by simpa [diag_eq_smul] using congrFun (Lin.Map.mem_graph.1 m.2) i]

variable [Tensor K] [Tensor F] [Tensor k] [Complete K] [Complete F] [Complete k] {x : Galois.Point K k} {R : Ruler x} {c : ℝ}

omit [Complete F] in
theorem exists_termwise {𝒰 : Ultrafilter ℕ} {T : Tests F} (V : ValuedLimit 𝒰 (fun _ => F) fun _ => T) (ψ : SitedFieldEmbedding F F) (p : 0 < c)
    (h : ∀ (s) {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X), T s f (ψ X) = T (s * c) f X) :
    ∃ φ : SitedFieldEmbedding V.K V.K, IsScalingEmbedding φ c ∧ ∀ {ι : Type} [Finite ι] (X : ℕ → F.Sub ι), φ (V.lim X) = V.lim (ψ <| X ·) := by
  let y := V.point.comp (ψ.upow 𝒰).toPoint
  have e {ι : Type} [Finite ι] (X : ℕ → F.Sub ι) : y (ulim 𝒰 X) = V.lim (ψ <| X ·) := congrArg (V.point ·) (SitedFieldEmbedding.uprod_ultralimit ..)
  have t {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (A) (s) (q : 0 < s) : test s f (y A) = test (s * c) f (V.point A) := by
    obtain ⟨X, -, rfl⟩ := exists_ultralimit_eq A
    rw [e]; exact tendsto_nhds_unique ((V.tendsto_test f _ q).congr fun _ => h ..) (V.tendsto_test f X (mul_pos q p))
  have r {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (A) : rk ((y A).map f) = rk ((V.point A).map f) :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_test_atTop ..) ((tendsto_test_atTop ..).comp (tendsto_id.atTop_mul_const p)) ((eventually_gt_atTop 0).mono (t f A))
  obtain ⟨z, hz⟩ := exists_point_factor V.point y V.surjective fun _ _ _ _ f A => (r f A).le
  refine ⟨z.toSitedFieldEmbedding fun _ _ X Y => ?_, ⟨p, fun f X q => ?_⟩, fun X => (hz _).trans (e X)⟩
  · obtain ⟨A, a⟩ := V.surjective (X.prod Y); rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, ← a, hz, r]
  · obtain ⟨A, rfl⟩ := V.surjective X; rw [← t f A _ q, ← hz]; rfl

namespace Choice
variable (C : Choice R F) {D : SubField K} (h : HasConstants x D)

def prevaluation : Prevaluation F where
  Ω := k
  point := C.point
  const := D.image C.j
  constants := ⟨h.rich.image C.j, fun X => C.rational.dense.induction_on X (SubField.closed _ _) fun P => P.val_mem _ _
    (fun _ _ X => (h.rich.exchangeable_image_iff C.j).2 (h.old X)) fun s => Constants.baseConstantPart_iff.2 fun _ _ => Constants.follows_of_on (On.mono (C.t s).on_val (by simp)), by
      rintro ι _ _ _ ⟨X, a, rfl⟩ ⟨Y, b, rfl⟩; rw [← Hom.map_sup, C.j.rk_eq]; simpa using h.rk_sup a b⟩
  power := C.t
  ne_zero s := (C.t.val_isUnit s).ne_zero
  mul_le s t := by simp [← AddChar.map_add_eq_mul, (C.t.val_isUnit _).ne_zero]
  le_mul s t := by simp [← AddChar.map_add_eq_mul, (C.t.val_isUnit _).ne_zero]
  zero := C.hasValue_zero

omit [Complete F] in
theorem count_prevaluation_eq_upTo {s τ} (p : 0 < s) (q : R.Pure s τ) (f : Mat ι κ) (X) : (C.prevaluation h).count s f (C.j X) = upTo x τ f X := by
  rw [upTo, graph_eq_weigh, ← C.point_divide p q, Hom.map_map, ← graph_eq_weigh, AddChar.map_neg_eq_inv]; rfl

theorem exists_dilation {σ σ'} (i : Induces x σ σ') (p : 0 < c) (pure : ∀ {s τ}, R.Pure s τ → R.Pure (c * s) (mapAut σ.toHom τ)) : ∃ ψ : SitedFieldEmbedding F F,
    (∀ {ι : Type} [Finite ι] (P : Poly K ι), ψ (P.val C.j C.t) = (P.move σ.toEmb c).val C.j C.t) ∧ (∀ {ι : Type} [Finite ι] (X : K.Sub ι), ψ (C.j X) = C.j (σ X)) ∧
      ∀ (s) {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X), (C.prevaluation h).count s f (ψ X) = (C.prevaluation h).count (s * c⁻¹) f X := by
  obtain ⟨ψ, e⟩ := C.rational.exists_dilation σ p.ne'
  refine ⟨ψ, e, fun X => by simpa only [Poly.val_const, SitedFieldEmbedding.comp_apply] using e (.of 0 X), fun s ι κ _ _ f X => ?_⟩
  have z (A : F.Sub (ι ⊕ κ)) : σ' (C.point A) = C.point (ψ A) := C.rational.dense.induction_on A (isClosed_eq (by fun_prop) (by fun_prop)) fun P => by
    simp only [e, point_val]; exact (C.move_leading P i p pure fun P => (e P).symm).trans (C.point_val _).symm
  have n (s) : ψ.onMap (Scalars.val (C.t s)) = Scalars.val (C.t (c * s)) :=
    Lin.Map.graph_injective (by rw [← Hom.map_graph, ← Poly.val_number C.j, e, Poly.val_number]; rfl)
  refine .trans ?_ (σ'.rk_eq _)
  simp [Prevaluation.count, prevaluation, poles, z, smul_def, ← AddChar.map_neg_eq_inv, n, mul_left_comm c, p.ne', -Emb.rk_eq]; rfl

end Choice

instance : HasNumbers := .mk fun {K k} _ _ _ _ _ {x D R σ c} h d => by
  obtain ⟨F, _, _, ⟨C⟩⟩ := exists_choice R
  obtain ⟨V, -⟩ := ValuedLimits.of_prevaluations (hyperfilter ℕ) _ (fun _ => C.prevaluation h) (θ := fun _ => 1) (by simp)
  choose ψ val old count using fun j => C.exists_dilation h (d.induces j).choose_spec (zpow_pos d.pos j) (d.pure j)
  choose φ scales lim using fun j => exists_termwise V (ψ j) (zpow_pos d.pos (-j)) (by simp [Prevaluation.test, count, mul_assoc])
  have add {ι : Type} [Finite ι] (i j) (A : F.Sub ι) : ψ (i + j) A = ψ i (ψ j A) :=
    C.rational.dense.induction_on A (isClosed_eq (by fun_prop) (by fun_prop)) fun P => by simp [val, Poly.move, d.add, zpow_add₀ d.pos.ne', mul_assoc]
  refine ⟨V.K, V.diagPoint.comp C.j.toPoint, fun {τ} p _ _ _ _ f X θ q => ?_, φ, fun i j A => ?_, scales, fun j X => (lim j _).trans (by simp [old]; rfl)⟩
  · refine (tendsto_nhds_unique (V.tendsto_test f (fun _ => C.j X) q) tendsto_const_nhds).trans (intervalIntegral.integral_congr_ae (.of_forall fun t m => ?_))
    rw [mul_one]; exact C.count_prevaluation_eq_upTo h (mul_pos (by simpa using m.1) q) (p _) f X
  · obtain ⟨X, -, rfl⟩ := V.exists_lim A; simp [lim, add]

end SteinbergRankThree.Gauss.Primes.Numbers
