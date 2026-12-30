import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.SubmoduleInequality
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.PositiveFlagPairings
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Limit

noncomputable section
namespace GaussianFoundations.Nullstellensatz.DeFinettiTheory
open Galois Equiv Filter Topology GaussianFoundations.Flag Set MeasureTheory

structure Shape extends Spins where
  (lo hi : Option ℕ → ℝ)
  pos (o) : 0 < lo o
  Rel : Option ℕ → Option ℕ → ℝ → Prop

structure Model (P : Shape) (K : Lin) [Tensor K] where
  N : Lin
  [sited : Sited N]
  [complete : Complete N]
  i : SitedFieldEmbedding K N
  flat : FlatExt i
  y : Option ℕ → RankOneConstantFlag N
  Y : Option ℕ → ℝ → N.Sub Unit
  near (o) : Near (y o) (Y o)
  «on» (o t) : On (P.sites (Iio (o.getD 0))) (Y o t)
  modelLawSupportedInIcc (o) : (y o).LawSupportedIn (Icc (P.lo o) (P.hi o))
  rel {o o' c} : P.Rel o o' c → y o ≤ c • y o'
  thin : Thin (P.sites {0}) (y (some 1))

attribute [instance] Model.sited Model.complete

variable {P : Shape} {K : Lin} [Tensor K]

variable (K) in
inductive FlagTerm
  | var (o : Option ℕ)
  | step (t : ℝ)
  | const (C : RankOneConstantFlag K) (h : ∃ a b, C.LawSupportedIn (Icc a b))
  | copy (g : Perm Site) (x : FlagTerm)

@[simp] def FlagTerm.eval (M : Model P K) : FlagTerm K → RankOneConstantFlag M.N
  | var o => M.y o
  | step t => ind (M.Y (some 1) t)
  | const C _ => img M.i.toEmb C
  | copy g x => img (perm g) (x.eval M)

namespace Model
variable (M : Model P K)

theorem on_y (o t) : On (P.sites (Iio (o.getD 0))) (M.y o t) := (M.near o).isIn (On.closed _ _) (M.on o) t
theorem on_one (t) : On (P.sites {0}) (M.y (some 1) t) := P.on_mono (M.on_y (some 1) t)
theorem pos (o) : Pos (M.y o) := ⟨_, P.pos o, _, M.modelLawSupportedInIcc o⟩

def norm : Model P K := { M with Y o := M.y o, near o _ _ l := ⟨(M.y o).antitone l.le, (M.y o).antitone l.le⟩, «on» := M.on_y }

def family : Family (fun _ => Option ℕ × ℝ) M.N := fun n a => (M.Y a.1 a.2).pow (Fin n)

def type := (typeOver M.i M.family, fun (x x' : FlagTerm K) (f : C(ℝ × ℝ, ℝ)) => ∫ p, f p ∂joint (x.eval M) (x'.eval M))

instance instTopologicalSpace : TopologicalSpace (Model P K) := .induced type inferInstance

theorem inducing : IsInducing (type (P := P) (K := K)) := ⟨rfl⟩

theorem exists_limit [FlatTheory] {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (M : I → Model P K) :
    ∃ M' : Model P K, Tendsto (fun i => (M i).type) 𝒰 (𝓝 M'.type) := by
  obtain ⟨N, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 (.supported fun i => (M i).N)
  have := Λ.complete Families.closed_supported
  choose y h using fun o => SitedUltraproduct.exists_flagLim Λ (P.countable_sites _) (fun i => (M i).on_y o) fun i => (M i).modelLawSupportedInIcc o
  have s o t := supported_of_on (P.countable_sites _) fun i => (M i).on o t
  let M' : Model P K := by
    refine ⟨N, SitedUltraproduct.into Λ fun i => (M i).i, FlatTheory.ultra Λ fun i => (M i).flat, y, fun o t => Λ.lim fun i => (M i).Y o t, fun o a b l => ?_,
      fun o t => Λ.on_lim (s o t) (.of_forall fun i => (M i).on o t), fun o => (h o).lawSupportedIn_limit (.of_forall fun i => (M i).modelLawSupportedInIcc o),
      fun r => (h _).le ((h _).smul _) (.of_forall fun i => (M i).rel r), fun X o => ?_⟩
    · obtain ⟨c, l, l'⟩ := exists_between l
      exact ⟨((h o).near l').1.trans (Λ.lim_mono ((h o).mem c) (s o a) (.of_forall fun i => ((M i).near o l).1)),
        (Λ.lim_mono (s o b) ((h o).mem c) (.of_forall fun i => ((M i).near o l').2)).trans ((h o).near l).2⟩
    obtain ⟨X, p, rfl⟩ := Λ.surjective X
    obtain ⟨S, l, c, o⟩ := On.exists_countable o
    obtain ⟨T, t, x⟩ := id p
    obtain ⟨g, f, d⟩ := Site.exists_move_off c t (P.countable_sites {0}) (disjoint_compl_left.mono_left l)
    have q := Families.perm_mem _ g p
    rw [← On.fixed o f, ← Λ.lim_perm g p]
    exact le_of_tendsto_of_tendsto' ((h _).meanOn q) (Λ.tendsto_rk q) fun i => (M i).thin _ (On.compl (On.image (x i) g) d)
  have k (x : FlagTerm K) : SitedUltraproduct.FlagLim Λ (fun i => x.eval (M i)) (x.eval M') := by
    induction x with
    | var o => exact h o
    | step t => exact SitedUltraproduct.flagLim_ind Λ (s _ t)
    | const C b => exact SitedUltraproduct.flagLim_into Λ (fun i => (M i).i) b.choose_spec.choose_spec
    | copy g x ih => exact ih.perm g
  refine ⟨M', .prodMk_nhds (SitedUltraproduct.tendsto_typeOver Λ (B := fun i => (M i).family) (fun _ _ => Families.pow _ (s _ _)) (fun i => (M i).i) |>.trans_eq ?_)
    (tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun x' => tendsto_pi_nhds.2 fun f => (k x).integral_joint (k x') f.2)⟩
  exact congrArg (fun B => 𝓝 (typeOver M'.i B)) (funext₂ fun _ _ => Λ.lim_pow (s _ _))

instance [FlatTheory] : CompactSpace (Model P K) := by
  refine ⟨inducing.isCompact_iff.2 (isCompact_iff_isCompact_univ.2 (isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_))⟩
  choose M _ e using fun x : type (P := P) (K := K) '' univ => x.2
  have l := Ultrafilter.of_le (𝒰 ×ˢ atTop : Filter (type (P := P) (K := K) '' univ × ℕ))
  have := Unbounded.of_tendsto (tendsto_snd.mono_left l)
  obtain ⟨M', t⟩ := exists_limit (.of (𝒰 ×ˢ atTop : Filter (type (P := P) (K := K) '' univ × ℕ))) (M ·.1)
  refine ⟨⟨_, M', trivial, rfl⟩, trivial, (𝒰.unique (tendsto_fst.mono_left l)).ge.trans (tendsto_subtype_rng.2 ?_)⟩
  simpa only [e] using t

theorem continuous_joint (x x' : FlagTerm K) {f : ℝ × ℝ → ℝ} (c : Continuous f) : Continuous fun M : Model P K => ∫ p, f p ∂joint (x.eval M) (x'.eval M) :=
  continuous_pi_iff.1 (continuous_pi_iff.1 (continuous_pi_iff.1 inducing.continuous.snd x) x') ⟨f, c⟩

structure Cut where
  Q : Bool → Model P K
  w : Bool → ℝ
  ψ (b) : Lax M.N (Q b).N
  pos (b) : 0 < w b
  rk_eq {ι : Type} [Finite ι] (X : M.N.Sub ι) : ∑ b, w b * rk (ψ b X) = rk X
  map_perm {ι : Type} [Finite ι] (b g) (X : M.N.Sub ι) : ψ b (perm g X) = perm g (ψ b X)
  const {ι : Type} [Finite ι] (b) (X : K.Sub ι) : ψ b (M.i X) = (Q b).i X
  y (b o t) : ψ b (M.y o t) = (Q b).y o t
  Y (b o t) : ψ b (M.Y o t) = (Q b).Y o t

namespace Cut
variable {M} (c : M.Cut)

theorem sum : ∑ b, c.w b = 1 := by simpa using c.rk_eq (ι := Unit) ⊤

def map (b) : Flag.Map (M.N.Sub Unit) ((c.Q b).N.Sub Unit) :=
  ⟨fun X => c.ψ b X, fun _ _ => (c.ψ b).mono, by simp, by simp, (c.w b)⁻¹, fun X Y l => by
    rw [le_inv_mul_iff₀ (c.pos b), ← c.rk_eq X, ← c.rk_eq Y, ← Finset.sum_sub_distrib]; simp only [← mul_sub]
    exact Finset.single_le_sum (fun b _ => mul_nonneg (c.pos b).le (sub_nonneg.2 (rk_mono ((c.ψ b).mono l)))) (Finset.mem_univ b)⟩

theorem grades : Grades .univ c.w c.map := ⟨fun b => (c.pos b).le, c.rk_eq⟩

theorem map_eval (b) (x : FlagTerm K) : (x.eval M).map (c.map b) = x.eval (c.Q b) := by
  induction x with
  | var o => exact Flag.ext (c.y b o)
  | step t => exact (map_ind ..).trans (congrArg ind (c.Y b _ t))
  | const C _ => exact Flag.ext fun _ => c.const ..
  | copy g x ih => rw [FlagTerm.eval, FlagTerm.eval, ← ih]; exact Flag.ext fun _ => c.map_perm ..

end Cut
end Model

structure Rising (f : Model P K → ℝ) : Prop where
  continuous : Continuous f
  le {M} (c : M.Cut) : f M ≤ ∑ b, c.w b * f (c.Q b)

namespace Rising
variable {f g : Model P K → ℝ}

theorem const (a : ℝ) : Rising fun _ : Model P K => a := ⟨continuous_const, fun c => by rw [← Finset.sum_mul, c.sum, one_mul]⟩

theorem add (h : Rising f) (k : Rising g) : Rising fun M => f M + g M :=
  ⟨h.1.add k.1, fun c => by simpa only [mul_add, Finset.sum_add_distrib] using add_le_add (h.le c) (k.le c)⟩

theorem mul (h : Rising f) {a : ℝ} (l : 0 ≤ a) : Rising fun M => a * f M :=
  ⟨continuous_const.mul h.1, fun c => by simpa only [Finset.mul_sum, mul_left_comm a] using mul_le_mul_of_nonneg_left (h.le c) l⟩

theorem sum {f : ℕ → Model P K → ℝ} (h : ∀ v, Rising (f v)) (n) : Rising fun M => ∑ v ∈ .range n, f v M := by
  induction n with
  | zero => exact const 0
  | succ n ih => simpa only [Finset.sum_range_succ] using ih.add (h n)

theorem integral (x : FlagTerm K) {f : ℝ → ℝ} (h : Continuous f) (i : ∀ M : Model P K, Integrable f (x.eval M).law) :
    Rising fun M : Model P K => ∫ t, f t ∂(x.eval M).law :=
  ⟨(Model.continuous_joint x x (h.comp continuous_fst)).congr fun _ => integral_fst _ _ f,
    fun c => by simpa only [c.map_eval] using (c.grades.integral _ (i _)).ge⟩

theorem mean (x : FlagTerm K) : Rising fun M : Model P K => (x.eval M).mean := integral x continuous_id fun _ => Flag.integrable _

theorem neg_mean (x : FlagTerm K) : Rising fun M : Model P K => -(x.eval M).mean := by
  exact (congrArg Rising (funext fun _ => integral_neg fun t : ℝ => t)).mp (integral (P := P) x continuous_neg fun _ => (Flag.integrable _).neg)

theorem entropy (o) : Rising fun M : Model P K => entropy (M.y o) :=
  integral (.var o) Real.continuous_negMulLog fun M => (M.modelLawSupportedInIcc o).integrable Real.continuous_negMulLog

theorem pair (x x' : FlagTerm K) : Rising fun M : Model P K => pair (x.eval M) (x'.eval M) :=
  ⟨Model.continuous_joint x x' continuous_mul, fun {M} c => by simpa only [c.map_eval] using c.grades.pair_le (x.eval M) (x'.eval M)⟩

theorem cross (o o' g) : Rising fun M : Model P K => cross (M.y o) (img (perm g) (M.y o')) := by
  refine ⟨(Model.continuous_joint (.var o) (.copy g (.var o')) (f := fun p => p.1 * (max p.2 (P.lo o')).log)
    (continuous_fst.mul (.log (by fun_prop) fun _ => (lt_max_of_lt_right (P.pos o')).ne'))).congr fun M => ?_, fun {M} c => ?_⟩
  · exact integral_congr_ae ((ae_snd _ _ ((M.modelLawSupportedInIcc o').map _)).mono fun p m => by simp [m.1])
  have p (M : Model P K) := (M.pos o').map (.ofEmb (perm g))
  have e b := c.map_eval b (.var o); have e' b := c.map_eval b (.copy g (.var o'))
  simp only [FlagTerm.eval] at e e'
  simpa only [← (p M).logFlag_map, e, e', (p _).cross_eq] using c.grades.pair_le (M.y o) (lg (img (perm g) (M.y o')))

end Rising
end GaussianFoundations.Nullstellensatz.DeFinettiTheory
