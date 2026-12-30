import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.Main
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.Matrices
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.Marks.Bits
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.NumberFields.Model.Defs
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.FaithfulCode
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.MarkedLine.Main
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.LocalSolutions.Main
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.Marks.Main

noncomputable section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields
namespace LanglandsGroupTheory.AnyScale.Fields
open NumberField Module Filter Topology Fields.NumberFieldEmbedding
open GaussianFoundations.Theta (ratPrimes)
open GaussianFoundations.Theta.Marks (HasCharges)
variable {L L' : Lin} [World L] [World L'] {K : Type} [Field K] [NumberField K]

variable (L) in
structure Base extends Splitting L where
  charges : ∃ C, HasCharges L C
  rat : LargeMatrices ℚ L
  div_rat (p) : rat.div (some (ratPrimes p).1) = div p

theorem Base.eventually_theta (B : Base L) : ∀ᶠ c in atTop, ∀ {𝒰} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 (fun _ => L) c L'),
    ∃ (S : Splitting L') (Θ : Integers.Theta L'), S.toPrimeDivisors = Θ.primes ∧ ∀ n k 𝔭, Λ.term n (S.part k 𝔭) = c n • B.part k 𝔭 := by
  obtain ⟨_, bubbles⟩ := AnyScale.exists_bubbles B.rat
  have := Marks.marksSeparate B.rat bubbles B.charges.choose_spec
  filter_upwards [AnyScale.exists_faithful bubbles one_ne_zero ratPrimes] with c h 𝒰 L' _ Λ
  obtain ⟨Z, q, A, lie, lip, -, term, -⟩ := h Λ
  have := Theta.finite_ker q lie
  obtain ⟨X, u, h, ne⟩ := Integers.exists_invariant A lip
  have sup n (U V : L.Div) : c n • (U ⊔ V) = c n • U ⊔ c n • V := Subtype.ext (funext fun _ => mul_max_of_nonneg _ _ (Λ.pos n).le)
  have inf n (U V : L.Div) : c n • (U ⊓ V) = c n • U ⊓ c n • V := Subtype.ext (funext fun _ => mul_min_of_nonneg _ _ (Λ.pos n).le)
  choose d e using fun V : L.Div => Λ.exists_div (C := ddeg |V|) (c · • V) (.of_forall fun n => by
    rw [abs, ← smul_neg (c n) V, ← sup]; simp [abs, (Λ.pos n).ne'])
  let S := B.push ⟨⟨d, fun _ _ => Λ.div_ext (by simp [e])⟩, fun a _ => Λ.div_ext (by simp [e, smul_comm a])⟩ (fun _ _ => Λ.div_ext (by simp [e, inf]))
    fun V => tendsto_nhds_unique (Λ.tendsto_divisorDegree _) (by simp [e, (Λ.pos _).ne'])
  refine ⟨S, ⟨S.toPrimeDivisors, X, u, h.ht_le.imp fun _ k t => by simpa using And.intro (h.bdl (Z.real t)) (k (Z.real t)),
    h.congruent.imp fun _ k h p => (k h p).mono fun p k t j l => ?_, _, _, ne⟩, rfl, fun n _ _ => e _ n⟩
  rw [show S.div p = A.div p from Λ.div_ext fun n => by rw [term, B.div_rat]; exact e _ n]
  have e := Theta.pos_ratPrimes q p
  dsimp only at e
  simpa only [Z.pos_mul, Z.pos_pow, e, Z.pos_real, Z.exp_real] using k (Z.real t) j l

end LanglandsGroupTheory.AnyScale.Fields
