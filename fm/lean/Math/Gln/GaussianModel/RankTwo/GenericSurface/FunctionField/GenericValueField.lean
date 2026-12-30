import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRealisation
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.CountablyGeneratedField
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.LetterSymmetries
import Gln.GaussianModel.RankTwo.Planes.FactorExchange

noncomputable section
namespace RankTwoForms.Generic
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) (Ω : Lin) [Tensor Ω]

structure Model where
  base : SubField Ω
  emb : PartialFieldEmb base L
  neutral {ι : Type} [Finite ι] {X : Ω.Sub ι} : base X → Neutral (emb X)
  packings : base.HasPackings
  swaps : base.Swaps ⊤
  separable : IsSeparable base
  letter : Letter → Ω.Sub Unit
  on (x) : On Y.sites (letter x)
  generate : base.adjoin letter = ⊤
  moving (B) : TendsToType (genericLimit B) (fun _ => emb) Y.letter letter

variable {Y Ω}

theorem IsSeparable.range {k : SubField L} (h : IsSeparable k) (j : SitedFieldEmbedding k.lin Ω) : IsSeparable j.range := by
  obtain ⟨I, _, s, _, A, e⟩ := h
  refine ⟨I, ‹_›, s, ‹_›, fun i => j (k.toLin (A i)), le_antisymm (j.range_le.2 fun ι _ X => ?_) (SubField.gen_le.2 fun _ => j.range_self _)⟩
  have a (i) : k (A i) := e ▸ SubField.gen_self A i
  obtain ⟨Z, z, e⟩ := e.le.trans (SubField.gen_le (F := .image k.incl (.preimage j (.gen fun i => j (k.toLin (A i))))).2
    fun i => ⟨_, SubField.gen_self (fun i => j (k.toLin (A i))) i, k.incl_toLin (a i)⟩) (k.incl_mem X)
  exact k.incl.eq_iff.1 e ▸ z

theorem exists_model [HasCopies L] (h : Y.HasLimits) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω), Nonempty (Model Y Ω) := by
  obtain ⟨p, d⟩ := Site.exists_disjoint Y.countable Y.countable
  obtain ⟨Θ, n, t⟩ := Y.exists_swap p
  obtain ⟨k, m, l, s, r⟩ := (IsSeparable.single Θ).exists_separable_rich_field (SubField.single_le.2 n)
  have := r.isRich_lin
  obtain ⟨Ω, _, _, j, A, lim, gen, on, sw⟩ := exists_realisation (l := genericLimit 1) (c := fun _ => k.incl) (B := Y.letter)
    fun _ _ p x K => (h.tests p x (l (k.incl_mem K))).imp fun _ h => h 1
  refine ⟨Ω, ‹_›, ‹_›, j.range, j.transfer k.incl, ?_, j.rich_range.packings, (sw fun x => ⟨_, p, Y.countable, fun _ => Y.on _, d, fun ε e => ?_⟩).1, s.range j, A,
    fun x => on x _ (.of_forall fun _ => Y.on _), gen, ?_⟩
  · rintro _ _ _ ⟨X, -, rfl⟩
    rw [j.transfer_apply]; exact l (k.incl_mem X)
  · exact ⟨k.toLin Θ, (GenericLegs.limit_pos 1).mono fun P p => by simpa [k.incl_toLin (m (SubField.single_self Θ)), Rules.letter, t]⟩
  · rintro B α _ p x _ ⟨K, -, rfl⟩
    obtain ⟨t, e⟩ := h.tests p x (l (k.incl_mem K))
    simpa only [j.transfer_apply, tendsto_nhds_unique (lim p x K) (e 1)] using e B

namespace Model
variable (M : Model Y Ω) {f f' : Letter → Letter} {x y : Letter}

theorem rk_letter (x) : rk (M.letter x) = 1 / 2 := tendsto_nhds_unique ((M.moving 1).tendsto_rk (.gen x)) (by simp only [Rules.letter, Y.rk_val, tendsto_const_nhds])

theorem dist_letter {h} (n : ∀ P : Problem, P.α = 0 → Near h (x.problem P) (y.problem P)) : dist (M.letter x) (M.letter y) ^ 2 ≤ Y.C * h :=
  le_of_tendsto (((M.moving 1).tendsto_dist (.gen x) (.gen y)).pow 2) ((GenericLegs.limit_pos 1).mono fun P p => Y.dist_near (n P p))

theorem letter_eq (n : ∀ P : Problem, P.α = 0 → Near 0 (x.problem P) (y.problem P)) : M.letter x = M.letter y := by simpa using M.dist_letter n

theorem letter_congr (e : ∀ P : Problem, x.problem P = y.problem P) : M.letter x = M.letter y :=
  M.letter_eq fun P _ => e P ▸ .refl

theorem continuous_letter {T : Type*} [TopologicalSpace T] {m : T → Member} (a : Continuous (m · |>.g)) (b : ∀ i, Continuous (m · |>.leg i)) (o) :
    Continuous fun t => M.letter (o, m t) := by
  refine continuous_iff_continuousAt.2 fun u => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun t => Real.le_sqrt_of_sq_le (M.dist_letter fun _ _ => near_letter ..)) (Continuous.tendsto' ?_ _ _ (by simp [Member.move])))
  simp only [Member.move, Member.mul_g, Member.mul_leg]
  exact (((continuous_move.comp (a.mul_const _)).add (((b 0).mul_const _).norm'.add ((b 1).mul_const _).norm')).const_mul _).sqrt

theorem test_le (h : Y.HasLimits) {α : Type} [Finite α] (p : α → Equiv.Perm Site) (x : α → Letter) {K} (k : M.base K) (c : Covers f f')
    (e : ∀ x, Y.least (f' x) = Y.least (f x)) : rk (blockOf M.letter p (f ∘ x) ⊓ K) ≤ rk (blockOf M.letter p (f' ∘ x) ⊓ K) := by
  refine le_of_forall_pos_le_add fun ε pos => ge_of_tendsto ((M.moving 1 p (f' ∘ x) K k).add_const ε) ?_
  obtain ⟨ξ, pos, le⟩ := h.le α ε pos
  filter_upwards [GenericLegs.limit_pos 1, eventually_all.2 fun a => (h.ex 1 (f' (x a))).eventually_le_const (lt_add_of_pos_right _ pos)] with P o l
  obtain ⟨Q, o, n⟩ := c P o
  simpa only [blockOf, Rules.letter, Function.comp, Y.val_eq (n _)] using
    le p (f ∘ x) _ _ Q (M.neutral k) (M.moving 1 p (f ∘ x) K k) o fun a => (Y.ex_eq (n _)).trans_le (e _ ▸ l a)

theorem sameType (h : Y.HasLimits) (s : IsSymmetry f) : SameType (.refl M.base) M.letter fun x => M.letter (f x) := fun _ _ p x _ k =>
  (M.test_le h p x k s.2 fun x => (s.least_eq x).symm).antisymm (M.test_le h p x k s.1 s.least_eq)

theorem letter_some (a m) : M.letter (some a, m) = M.letter (some ⟨1, a.sheet⟩, m * .translate a.g) :=
  M.letter_congr fun _ => by simp [Letter.problem, Member.problem, mul_assoc]

variable [Complete Ω] (h : Y.HasLimits)
include h

theorem exists_act : ∃ ρ : Action Member Ω, (∀ {ι : Type} [Finite ι] (u) {X : Ω.Sub ι}, M.base X → ρ u X = X) ∧ ∀ u x, ρ u (M.letter x) = M.letter (actOn u x) := by
  have a : Continuous Member.g := continuous_induced_dom (f := fun m : Member => (m.g, m.leg)).fst
  have b (i) : Continuous (Member.leg · i) := (continuous_apply i).comp (continuous_induced_dom (f := fun m : Member => (m.g, m.leg))).snd
  have d : Continuous fun u : Member => dil (u.leg 0 / u.leg 1) := continuous_dil.comp ((b 0).div' (b 1))
  obtain ⟨ρ, c, g⟩ := (PAction.trivial Member M.base).exists_adjoin (A := M.letter) actOn (fun x => M.letter_congr fun P => by simp [problem_actOn])
    (fun u v x => M.letter_congr fun P => by simp [problem_actOn, problem_mul])
    (by
      rintro ⟨_ | g, m⟩
      · exact M.continuous_letter (m := (m * ·)) (continuous_const.mul a) (fun i => continuous_const.mul (b i)) none
      · have : Continuous fun z : Cls × Member => M.letter (some ⟨z.2.g⁻¹ * g.g * (dil (z.2.leg 0 / z.2.leg 1))⁻¹, z.1⟩, m * z.2) := by
          refine continuous_prod_of_discrete_left.2 fun e => (M.continuous_letter ?_ (fun i => ?_) (some ⟨1, e⟩)).congr fun u => (M.letter_some ⟨_, e⟩ _).symm
          exacts [(continuous_const.mul a).mul ((a.inv.mul continuous_const).mul d.inv), (continuous_const.mul (b i)).mul continuous_const]
        have c : Continuous fun u : Member => g.sheet - (u.leg 0 / u.leg 1).cls := continuous_const.sub (Leg.continuous_log.comp ((b 0).div' (b 1))).snd.snd
        exact (this.comp (c.prodMk continuous_id)).congr fun _ => rfl)
    fun u => M.sameType h (isSymmetry_act u)
  have m ⦃ι : Type⦄ [Finite ι] (X : Ω.Sub ι) : M.base.adjoin M.letter X := M.generate.ge trivial
  exact ⟨⟨fun u => (ρ u).after (.id Ω) m, fun X => ρ.one_apply (m X), fun u v X => ρ.mul_apply u v (m X), fun X => ρ.continuous (m X)⟩, c, g⟩

theorem exists_mirror : ∃ σ : SitedFieldEmbedding Ω Ω, (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, M.base X → σ X = X) ∧ ∀ x, σ (M.letter x) = M.letter (mirrorOf x) :=
  let ⟨σ, a, b⟩ := (M.sameType h isSymmetry_mirror).exists_emb
  ⟨σ.after (.id Ω) fun _ _ _ => M.generate.ge trivial, a _, b⟩

end Model
end RankTwoForms.Generic
