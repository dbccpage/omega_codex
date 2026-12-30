import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.Defs
import Gln.GaussianModel.RankTwo.Square.FarImages.ExcessLaws
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.SubspaceLimit
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Topology ValuedField

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) {ι : Type} [Finite ι]

abbrev both : Ultrafilter (ℕ × Φ.I) := uiter (hyperfilter ℕ) fun _ => Φ.𝒰

theorem tendsto_snd : Tendsto Prod.snd (Φ.both : Filter (ℕ × Φ.I)) Φ.𝒰 := fun _ h => eventually_uiter.2 (.of_forall fun _ => h)

theorem tendsto_prime : Tendsto (fun i => (Φ.p i : ℕ)) Φ.𝒰 atTop := tendsto_natCast_atTop_iff.1 <|
  (Real.tendsto_exp_atTop.comp (Q.tendsto_log_large.comp (Φ.huge.mono_right Q.hugeFor_le_large))).congr fun i => Real.exp_log (mod_cast (Φ.p i).2.pos)

theorem exists_bothPoint : ∃ x : Galois.Point (FieldUltraproduct Φ.both fun _ => L) Φ.Star, ∀ {ι : Type} [Finite ι], Function.Surjective (fun X => x (ι := ι) X) ∧
    ∀ (X : ℕ × Φ.I → L.Sub ι) [HasLim X], x (ulim _ X) = Φ.pow.lim fun n => Φ.limit.lim fun i => X (n, i) := by
  let σ := FieldUltraproduct.iterate (hyperfilter ℕ) (fun _ => Φ.𝒰) fun _ _ => L
  let y := Point.uprod (hyperfilter ℕ) fun _ => Φ.limit.point
  refine ⟨Φ.pow.point.comp (y.comp σ.toPoint), ⟨fun Y => ?_, fun X _ => ?_⟩⟩
  · obtain ⟨X, ⟨S, c, o⟩, rfl⟩ := Φ.pow.exists_lim Y
    obtain ⟨V, cV, v, d⟩ := exists_infinite_off c
    have k n : ∃ Z, On (S ∪ V) Z ∧ Φ.limit.point Z = X n := by
      obtain ⟨Z, e⟩ := Φ.limit.surjective (X n)
      obtain ⟨T, t, z⟩ := Site.exists_large (eventually_on Z)
      obtain ⟨u, f, l⟩ := exists_perm_into c t v d
      exact ⟨perm u Z, On.mono (On.image z u) l, by rw [Point.map_perm, e, On.fixed (o n) f]⟩
    choose Z z e using k
    have : HasLim (K := fun _ : ℕ => FieldUltraproduct Φ.𝒰 fun _ => L) Z := .of_on (c.union cV) z
    obtain ⟨A, a⟩ := FieldUltraproduct.surjective_iterate (𝒰 := hyperfilter ℕ) (𝒱 := fun _ => Φ.𝒰) (M := fun _ _ => L) (ulim _ Z)
    exact ⟨A, show Φ.pow.point (y (σ A)) = _ by simp [σ, a, y, e, ValuedLimit.lim]⟩
  · have := HasLim.outer (M := fun _ _ => L) (fun _ => Φ.𝒰) X
    change Φ.pow.point (y (σ _)) = _
    rw [FieldUltraproduct.iterate_ultralimit (M := fun _ _ => L)]; simp [y, ValuedLimit.lim]

@[reducible] def toFar : Far W where
  I := ℕ × Φ.I
  𝒰 := Φ.both
  p i := Φ.p i.2
  v i := Φ.v i.2
  tendsto := Φ.tendsto_prime.comp Φ.tendsto_snd
  limit.K := Φ.Star
  limit.point := Φ.exists_bothPoint.choose
  limit.surjective := Φ.exists_bothPoint.choose_spec.1
  limit.tendsto_test f X _ θ p := by
    have := HasLim.inner (M := fun _ _ => L) X
    have := HasLim.outer (M := fun _ _ => L) (fun _ => Φ.𝒰) X
    have : HasLim (K := fun _ => Φ.K) fun n => Φ.limit.lim fun i => X (n, i) := by unfold ValuedLimit.lim; infer_instance
    rw [Φ.exists_bothPoint.choose_spec.2]
    exact tendsto_uiter (fun n => Φ.limit.tendsto_test f (X ⟨n, ·⟩) p) (by simpa [Tests.of, ValuedLimit.lim] using Φ.pow.tendsto_test f (fun n => Φ.limit.lim fun i => X (n, i)) p)

instance : Φ.toFar.Principal := ⟨fun _ => Φ.principal _⟩

theorem toFar_lim (X : ℕ × Φ.I → L.Sub ι) [HasLim X] : Φ.toFar.limit.lim X = Φ.pow.lim fun n => Φ.limit.lim fun i => X (n, i) :=
  Φ.exists_bothPoint.choose_spec.2 X

theorem toFar_diag (X : Φ.I → L.Sub ι) [h : HasLim X] : Φ.toFar.limit.lim (fun i => X i.2) = Φ.diag (Φ.limit.lim X) := by
  obtain ⟨S, c, o⟩ := h.out
  have : HasLim fun i : ℕ × Φ.I => X i.2 := .of_on c fun _ => o _
  exact (Φ.toFar_lim _).trans (Φ.pow.diag_apply one_pos (Φ.limit.lim X)).symm

theorem toFar_limit_lim_eq (A : RayPrime → L.Sub ι) : Φ.toFar.limit.lim (fun i => A (Φ.toFar.p i)) = Φ.named A := by
  obtain ⟨S, c, o⟩ := HasLim.out (K := fun _ => L) (X := A)
  have : HasLim fun i => A (Φ.p i) := .of_on c fun _ => o _
  exact Φ.toFar_diag fun i => A (Φ.p i)

theorem toFar_huge : Tendsto (fun i => (Φ.toFar.p i, Φ.toFar.v i)) Φ.toFar.𝒰 Q.huge := Φ.huge.comp Φ.tendsto_snd

end RankTwoForms.Integers.HugePrime
