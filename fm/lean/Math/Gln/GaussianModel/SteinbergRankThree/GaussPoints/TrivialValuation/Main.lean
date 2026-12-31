import Gln.GaussianModel.SteinbergRankThree.GaussPoints.TrivialValuation.Field
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.TrivialValuation.PointAtZero
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Constants

noncomputable section
namespace SteinbergRankThree.Gauss.Trivial
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter RankTwoForms RankTwoForms.ValuedField Primes.Numbers
open GaussianFoundations.Nullstellensatz
open Maass.Adic (Scalars)
open Maass.Reduction.ValuationRanks.Valuations (HasValue poles smul_def)

variable {k F : Lin} [Tensor k] [Tensor F] {ι κ : Type} [Finite ι] [Finite κ]

theorem poles_eq {j : SitedFieldEmbedding k F} {z : Galois.Point F k} (e : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), z (j X) = X) {c : Scalars F} (n : c ≠ 0)
    (v : HasValue z.toSpec (Scalars.val c) 0) (f : Mat ι κ) (X) :
    poles z.toSpec ((j X).comap .fst ⊓ (c⁻¹ • Lin.Map.ofMat f : F.Map ι κ).graph) = X.map f := by
  have iff (u) : u ∈ (c⁻¹ • Lin.Map.ofMat f : F.Map ι κ).graph ↔ f.app (c⁻¹ • fun i => u (.inl i)) = fun i => u (.inr i) := by
    rw [Lin.Map.mem_graph]; refine Eq.congr_left (funext fun i => .trans ?_ (f.app_natural (DistribSMul.toAddMonoidHom F.M c⁻¹) _ i).symm)
    simp [smul_def, diag_eq_smul]
  refine le_antisymm (fun y m => ?_) (map_le_iff.2 fun x m => ?_)
  · have := z.le_comap (f := .snd) (Y := j (X.map f)) (fun u m => ?_) (mem_comap.1 m)
    · rw [e] at this; simpa using this
    rw [Hom.map_map]; exact mem_comap.2 (Lin.Sub.mem_map.2 ⟨_, Primes.Numbers.smul_mem c⁻¹ (mem_comap.1 m.1), by simpa using (iff u).1 m.2⟩)
  have o : (Mat.pair (1 : Mat ι ι) f).app x ∈ z (j (X.map (.pair 1 f))) := by rw [e]; exact Lin.Sub.mem_map.2 ⟨x, m, rfl⟩
  refine mem_comap.2 (mem_comap.2 (Set.mem_of_eq_of_mem (by ext (_ | _) <;> simp) ((hasValue_weigh z (c := Sum.elim (fun _ => _) 1)
    (d := Sum.elim 0 1) (Sum.forall.2 ⟨fun _ => v, fun _ => .one⟩)).mem o fun u m => ?_)))
  rw [Hom.map_map] at m; obtain ⟨u, l, rfl⟩ := Lin.Sub.mem_map.1 m
  exact mem_inf.2 ⟨by simpa [Pi.smul_def] using Primes.Numbers.smul_mem c l, (iff _).2 (by simp [Pi.smul_def, n])⟩

variable (k) in
theorem exists_valued [Complete k] [IsRich k] : ∃ (L : Lin) (_ : Tensor L) (_ : ValuedField L) (j : SitedFieldEmbedding k L),
    ∀ {ι : Type} [Finite ι] (X : k.Sub ι), (Data.const : SubField L) (j X) := by
  obtain ⟨F, _, _, j, t, h⟩ := exists_powers k; obtain ⟨z, e, zero⟩ := exists_origin h
  have n (s) := (t.val_isUnit s).ne_zero
  have c : Reduction.Valuation.HasConstants z j.range := ⟨j.rich_range, fun X => h.dense.induction_on X (SubField.closed _ _) fun P => P.val_mem _ _
    (fun _ _ X => le_baseConstantPart (j.range_self X)) fun s => Constants.baseConstantPart_iff.2 fun _ _ => Constants.follows_of_on (On.mono (t s).on_val (by simp)), by
      rintro ι _ _ _ ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩; rw [← Hom.map_sup, j.rk_eq]; simp [e]⟩
  let v : Prevaluation F := ⟨k, z, _, c, t, n, by simp [← AddChar.map_add_eq_mul, n], by simp [← AddChar.map_add_eq_mul, n], zero⟩
  have triv : Tests.TrivialAlong v.test j := fun θ p _ _ _ _ f X =>
    (intervalIntegral.integral_congr_ae (g := fun _ => rk (X.map f)) (.of_forall fun s m =>
      congrArg rk (poles_eq e (n _) (zero (mul_pos (by simpa using m.1) p)) f X))).trans (by simp)
  obtain ⟨V, -, const⟩ := ValuedLimit.exists_of_prevaluations (hyperfilter ℕ) _ (fun _ => v) (θ := fun _ => 1) (by simp)
  exact ⟨V.K, _, inferInstance, V.base (fun _ => j) (.of_forall fun _ => triv.scale one_pos), fun X =>
    (const _).2 ⟨_, inferInstance, fun _ => j.range_self X, (V.base_apply ..).symm⟩⟩

end SteinbergRankThree.Gauss.Trivial
