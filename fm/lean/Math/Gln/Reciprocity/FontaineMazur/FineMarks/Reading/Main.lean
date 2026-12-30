import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.ReadingErrorDescent

noncomputable section

open Real Filter NumberField CatZeroCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped BigOperators RealInnerProductSpace

namespace FontaineMazurTheory.Fine.HalfLevelBoxReading

theorem exists_small_isApproxSubgroupUpTo {I : Type*} {S : Scale I} {P : I → Points} {A C : I → Type} [∀ i, AddCommGroup (A i)]
    [∀ i, Finite (A i)] [∀ i, AddCommGroup (C i)] [∀ i, Finite (C i)] [m : S.Moderate A] {f : ∀ i, A i →+ C i}
    {x : ∀ i, (P i).Point (A i)} {y : ∀ i, (P i).Point (C i)} {d : I → ℝ} (h : S.IsCrudeSubgroupOn f y)
    (inj : ∀ i, (f i : A i → C i).Injective) (arrow : S.Arrow (fun i a => f i a) x y)
    (mass : S.Small fun i => |(P i).mass (x i) + d i|) :
    ∃ E, S.Small E ∧ ∀ i e, E i ≤ e → IsCrudeSubgroupUpTo e (d i) (f i) (y i) := by
  refine ⟨_, h.zero.short.small.max (h.self.short.small.max (h.neg.short.small.max
    (mass.add (arrow.short.mul_sqrt m.bounded)))), fun i e le => ?_⟩
  simp only [max_le_iff] at le
  have := pair_range_le (P i).innerPairing (.id _) (f i) (inj i) (fun a => f i a) (by simp) (x i) (y i)
  rw [AddMonoidHom.range_eq_top.2 (Function.surjective_id : Function.Surjective (AddMonoidHom.id (A i)))] at this
  simp only [Points.innerPairing_pair, Points.subgroupPointNoise_top, Points.neg_inner, AddMonoidHom.comp_id] at this
  exact ⟨le.1, le.2.1, le.2.2.1, by linarith [le_abs_self ((P i).mass (x i) + d i)]⟩

theorem formPole_eq_pole {P : Points} {A R : Type} [AddCommGroup A] [Finite A] [AddCommGroup R] [Finite R] (β : P.Pairing)
    (l : P.Point (A × R)) : formPole β l = pole β l := by
  have : (AddMonoidHom.inr A R).range = (AddMonoidHom.fst A R).ker := by
    ext ⟨x, z⟩; simp [-AddMonoidHom.ker_fst, eq_comm]
  rw [formPole, this, P.subgroupPointNoise_ker, AddMonoidHom.coe_fst, pole]

end FontaineMazurTheory.Fine.HalfLevelBoxReading

namespace FontaineMazurTheory.Fine.Member

open HalfLevelBoxReading

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W) (ι : InfinitePlace B.E)

structure ReadsAt (S : W.Stage) (e : ℝ) {t n : ℕ} (x : ℝ → S.Point (T.Reg n × B.Digits t)) (q i : ℕ) (θ X : ℝ) :
    Prop where
  vector : IsVectorUpTo e (B.shift (M := T.M) t n) (x X)
  form : IsFormUpTo e (T.valueForm S t X)
  vectorPole : 𝔼 v : S.Place q, vectorPole (S.atDepth v (θ * X)) (B.shift (M := T.M) t n) (x X) ≤ e
  formPole : 𝔼 v : S.Place q, formPole (S.atDepth v (θ * X)) (T.valueForm S t X) ≤ e
  agrees : 𝔼 v : S.Place q, miss (S.atDepth v X) ((B.shift (M := T.M) t n).comp (T.rep t (S.frob v ^ i)).toAddMonoidHom)
    (x (q ^ i * X)) (T.valueForm S t X) (seedMul B ι t (B.emb (T.trace (S.frob v ^ i)) ι / (√q : ℝ) ^ (i * T.w))) ≤ e

theorem exists_readsAt : ∃ a C : ℝ, a < 1 ∧ ∀ {t n : ℕ}, 1 ≤ t → t ≤ n → ∀ {q : ℕ}, q.Prime → q ∉ W.bad →
    ∀ (i : ℕ) {θ : ℝ}, 0 < θ → ∀ᶠ X : ℝ in atTop, ∀ S, T.Sees S (q ^ i * X) →
    T.ReadsAt ι S (C * (t : ℝ) ^ a) (fun X => fineMark T.reader ι T.w T.trace S t n X 1 ∔ S.neg _) q i θ X := by
  have tight := isTightFor_valueForm T
  obtain ⟨E, small, vec⟩ := exists_small_isApproxSubgroupUpTo (isApproxSubgroupOn_markVector T ι)
    (fun c => (B.shift_injective (M := T.M) c.k_le_n).prodMap Function.injective_id)
    (arrow_vector ι Case.n Case.k_le_n) (isTightFor_vector T ι).mass
  obtain ⟨E', small', form⟩ := exists_small_isApproxSubgroupUpTo (tight.isCrudeSubgroup.on fun _ => .id _) (fun _ => Function.injective_id)
    tight.self tight.mass
  obtain ⟨a, C, -, lt, nonneg, h⟩ := (small.max small').max
    ((small_vectorPole ι Case.n Case.k_le_n fun _ => le_rfl).max (small_pole_valueForm T))
  obtain ⟨a', C', -, lt', -, h'⟩ := Pair.small_meanError T ι
  refine ⟨max a a', max C C', max_lt lt lt', fun {t n} one le q prime good i θ pos => ?_⟩
  have one' : (1 : ℝ) ≤ t := mod_cast one
  have weak : C * (t : ℝ) ^ a ≤ max C C' * (t : ℝ) ^ max a a' := by gcongr <;> simp
  have weak' : C' * (t : ℝ) ^ a' ≤ max C C' * (t : ℝ) ^ max a a' := by gcongr <;> simp
  filter_upwards [Case.eventually_iff.1 h q prime good θ pos, Pair.eventually_iff.1 h' q prime good i,
    ((tendsto_pow_atTop three_ne_zero).comp tendsto_log_atTop).eventually_ge_atTop ((2 * n : ℕ) : ℝ),
    FibrePointBoxesNoise.eventually_isLarge W] with X h h' cube large S sees
  let p : Pair T := ⟨S, t, n, q, i, X, one, le, cube, prime, good, large, sees⟩
  let c : Case T := { p.low (Pair.single T) with δ := θ * X }
  have h := (h c rfl rfl le_rfl).trans weak
  simp only [max_le_iff, ← formPole_eq_pole] at h
  exact ⟨vec c _ h.1.1, form c _ h.1.2, h.2.1, h.2.2, (h' p rfl rfl rfl).trans weak'⟩

end FontaineMazurTheory.Fine.Member
