import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.CommonUnit
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.UnitPreimages
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.ValuedPlaces

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology ValuedField Square Planes Cells HugePrime
open Maass.Reduction.ValuationRanks.Valuations (ord pol HasValue)
open Frobenius (IsProj)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  {R : Set Site} {ε x c : ℝ} {b : Fld} {M : Width τ}

namespace Cells

def projection {L : Lin} (A : Option Fld → ℝ → L.Sub Unit) (b : Fld) (x c : ℝ) : L.Sub (Unit ⊕ Unit) :=
  (A none (x + c) ⊓ A (some b) x).comap .snd ⊓ (A (some (b + 1)) c).comap (.fst - .snd)

theorem projection_mem {L : Lin} {P : Class L} {A : _ → _ → L.Sub Unit} (h : ∀ b t, P (A b t)) : P (projection A b x c) :=
  P.inf (P.comap (P.inf (h ..) (h ..))) (P.comap (h ..))

omit [Sheaves L] [Places L] in
theorem graph_conj [M.Linear] {F : Frame W M} {f} (h : IsProj F b x c f) (z : 0 ≤ x) (z' : 0 ≤ c) (l : x + c ≤ 1) (U : (L.Map Unit Unit)ˣ) :
    (U.1 * f * U⁻¹.1).graph = projection (fun b t => U.1.image (Pascal.step F b t)) b x c := by
  have e : U.1.image (F.polys Unit (x + c)) ⊓ U.1.image (F.kernel Unit 1 (datum.emb b) x) = U.1.image (F.kernel Unit (x + c) (datum.emb b) x) := by
    simp only [← Lin.Map.preimage_inv _ _ (Lin.Map.isUnit_iff.1 U.isUnit), ← Lin.Map.preimage_inf]
    simp [Acts.kernel, F.polys_eq_top (κ := Unit) (v := 1) (by simp)]
  simp only [projection, Pascal.step, e]
  refine eq_of_le_of_rk_le (rel_le_iff.2 fun y w k => ?_) ?_
  · obtain ⟨y, rfl⟩ := (Lin.Map.isUnit_iff.1 U.isUnit).2 y
    obtain rfl : U.1 (f y) = w := by simpa [show U⁻¹.1 (U.1 y) = y from congr($U.inv_mul y)] using k
    exact ⟨rel_comap_snd.2 (Lin.Map.mem_image.2 ⟨_, (h y).1, rfl⟩), mem_comap.2 (Lin.Map.mem_image.2 ⟨_, by simpa using (h y).2, by rw [map_sub]; simp⟩)⟩
  have le (X Y : L.Sub Unit) : rk (X.comap .snd ⊓ Y.comap (.fst - .snd) : L.Sub (Unit ⊕ Unit)) ≤ rk X + rk Y := by
    rw [← rk_map_snd_add]; gcongr
    exacts [map_le_iff.2 inf_le_left, fun _ m => by simpa [Pi.sub_def] using m]
  grw [le, Lin.Map.rk_image_le, Lin.Map.rk_image_le, F.rk_kernel (.adm _) z (by linarith) (by simpa), F.rk_kernel (.adm _) z' (by linarith) (by simp)]; simp

variable (models : ∀ s, Q.Models W s) (r : R.Countable)
include models r

theorem exists_projections (s : Finset Fld) (e : 0 < ε) : ∃ (T : _) (J : Fld → ℝ → ℝ → L.Sub (Unit ⊕ Unit)), T.Countable ∧ Disjoint R T ∧
    (∀ b x c, Θ.field (J b x c) ∧ On T (J b x c)) ∧ ∀ (M : Width τ) [M.Linear] (F : Frame W M), 0 < M.scale → F.sites ⊆ R → ∀ p v (ξ : Posn), ξ.1 = Real.log M.scale →
      ∃ U : (L.Map Unit Unit)ˣ, (On (F.sites ∪ T)).HasMap U.1 ∧ (0 < Q.unit (p, v) ∧ 0 < ord (power W p 1) v → NoPole v U.1 ∧ NoPole v U⁻¹.1 ∧
        ∀ b ∈ s, ∀ x c f, 0 ≤ x → 0 ≤ c → x + c ≤ 1 → IsProj F b x c f → dist (U.1 * f * U⁻¹.1).graph (Θ.tr ξ (J b x c)) ≤ ε) := by
  classical
  obtain ⟨A, T, d, t, o, h⟩ := Pascal.Intrinsic.exists_fresh (models (insert none ((s ∪ s.image (· + 1)).image some))) (div_pos e three_pos) r
  obtain ⟨T', t', i, d'⟩ := exists_infinite_off (r.union t)
  refine ⟨T ∪ T', projection A, t.union t', by sites, fun _ _ _ => ⟨projection_mem (o · · |>.1), projection_mem fun b t => On.inl (o b t).2⟩, fun M _ F z l p v ξ norm => ?_⟩
  by_cases k : 0 < Q.unit (p, v) ∧ 0 < ord (power W p 1) v; swap
  · exact ⟨1, .one, (absurd · k)⟩
  obtain ⟨U, on, ⟨u, val⟩, near⟩ := h M F T' z i (by simp; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> sites) p v k.1 k.2 ξ norm
  refine ⟨U, On.mono on (by sites), fun _ => ⟨.of_pol (HasValue.pol_eq val).le, .of_pol (HasValue.pol_eq (a' := u⁻¹.1) ?_).le, fun b m x c f z z' l k => ?_⟩⟩
  · rw [HasValue, graph_inv, graph_inv, Spec.map_relSymm, val]
  have near b m t i := (Pascal.Intrinsic.dist_image (U := U)).trans_le (near b m t i)
  have a b t := (o b t).1
  rw [graph_conj k z z' l, show Θ.tr _ (projection A b x c) = projection (fun b t => Θ.tr ξ (A b t)) b x c by
    have i := Θ.field.inf (a none (x + c)) (a (some b) x)
    rw [projection, PHom.map_inf _ (Θ.field.comap i) (Θ.field.comap (a _ _)), PHom.map_comap _ _ i, PHom.map_comap _ _ (a _ _), PHom.map_inf _ (a _ _) (a _ _)]; rfl]
  grw [projection, projection, dist_inf_inf, dist_comap_le, dist_comap_le, dist_inf_inf, near none (by simp) _ ⟨by positivity, l⟩,
    near (some b) (by simp [m]) _ ⟨z, by linarith⟩, near (some (b + 1)) (by simp [m]) _ ⟨z', by linarith⟩, add_thirds]

end Cells

namespace HugePrime
variable (Φ : HugePrime Q W)

theorem eventually_places : ∀ᶠ i in Φ.𝒰, 0 < Q.unit (Φ.p i, Φ.v i) ∧ 0 < ord (power W (Φ.p i) 1) (Φ.v i) := by
  filter_upwards [Φ.eventually_unit, Φ.tendsto_unit.eventually_const_lt Φ.unit_pos] with i a b using ⟨a, (div_pos_iff_of_pos_left a).1 b⟩

theorem tendsto_primes : Tendsto (fun i => (Φ.p i : ℕ)) Φ.𝒰 atTop := by
  simpa [Function.comp_def, fun i => Real.exp_log (Nat.cast_pos.2 (Φ.p i).2.pos), tendsto_natCast_atTop_iff] using Real.tendsto_exp_atTop.comp (Posn.tendsto_atTop.1 (Φ.tendsto_leg_atTop 0))

theorem exists_model [Q.Saturated] [Q.Interpolation] [HasCopies L] [Φ.Bounds] (models : ∀ s, Q.Models W s) (r : R.Countable) [M.Linear] (pos : 0 < M.scale)
    (P : Frame W M) (hP : P.sites ⊆ R) {N : RayPrime → Width τ} (level : ∀ q, ∀ᶠ i in τ.𝒰, N q i = q.1 * M i) (F : ∀ q, Frame W (N q)) {Λ : Set Site}
    (line : ∀ q, (F q).sites ⊆ Λ) (le : Λ ⊆ R) : ∃ (T : _) (w : ℕ → (Φ.K.Map Unit Unit)ˣ), T.Countable ∧ Disjoint R T ∧ (∀ n, UnitOn (Λ ∪ T) (w n)) ∧
      ∀ ⦃p : RayPrime⦄ ⦃b : Fld⦄ ⦃x c f⦄, p.abv b ≤ 1 → 0 ≤ x → 0 ≤ c → x + c ≤ 1 → (∀ i, IsProj (F (Φ.p i)) b x c (f i)) →
        ∃ g, Tends Φ.limit f g ∧ g.act (ball 0) ≤ ball 0 ∧ (On Λ).HasMap g ∧ Φ.Tame T p fun n => w n * g * (w n)⁻¹.1 := by
  have : Countable Fld := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨s, all⟩ := exists_seq_tendsto (atTop : Filter (Finset Fld))
  choose T J t d j h using fun n : ℕ => exists_projections models r (s n) (Nat.one_div_pos_of_nat (n := n))
  have linear q : (N q).Linear := ⟨((Width.Linear.short (Q := M)).mul q.1).mono ((level q).mono fun _ => Eq.le)⟩
  have scale q : (N q).scale = (q : ℕ) * M.scale :=
    (congrArg lim (Filter.map_congr ((level q).mono fun i e => congrArg (fun n : ℕ => (n / τ.N i : ℝ)) e))).trans (M.scale_times ⟨q.1, q.2.pos⟩)
  have q₀ i : (0 : ℝ) < (Φ.p i : ℕ) := Nat.cast_pos.2 (Φ.p i).2.pos
  choose U o u using fun n i => h n _ (F (Φ.p i)) (scale _ ▸ mul_pos (q₀ i) pos) ((line _).trans le) (Φ.p i) (Φ.v i)
    ((Real.log M.scale, 0) + (Φ.p i).frob) (by rw [scale, Real.log_mul (q₀ i).ne' pos.ne', add_comm]; rfl)
  replace o n i := On.mono (o n i) (Set.union_subset_union (line _) (Set.subset_iUnion T n))
  replace u n := Φ.eventually_places.mono fun i k => And.intro k.2 (u n i k)
  have cT := Set.countable_iUnion t
  choose w w₁ w₂ unit using fun n => exists_tends_unit Φ.limit ((r.mono le).union cT) (U n) (o n) ((u n).mono fun _ h _ => h.2.1.le_testAt h.1)
    ((u n).mono fun _ h _ => h.2.2.1.le_testAt h.1)
  refine ⟨_, w, cT, by simpa, fun n => ⟨(w₁ n).on (o n), (unit n).1, (unit n).2⟩, fun p b x c f int z z' l proj => ?_⟩
  have on i : (On Λ).HasMap (f i) := by
    have e := graph_conj (proj i) z z' l 1
    simp only [inv_one, Units.val_one, one_mul, mul_one, Lin.Map.image_one] at e
    exact On.mono (e ▸ projection_mem fun | none, _ => Frame.on_polys _ | some _, _ => Frame.on_kernel _) (line (Φ.p i))
  obtain ⟨g, tends, act⟩ := exists_tends Φ.limit f (.of_on (r.mono le) on) (by
    filter_upwards [Φ.eventually_places, Φ.tendsto_primes.eventually (Frobenius.eventually_mem_integers_atTop b)] with i k big θ
    obtain ⟨f', a, b⟩ := Frobenius.exists_isProj (F (Φ.p i)) k.2 (Frobenius.mem_integers_iff_abv_le_one.1 big) z z' l
    rw [show (f i).graph = f'.graph by simpa using (graph_conj (proj i) z z' l 1).trans (graph_conj a z z' l 1).symm]
    exact NoPole.le_testAt (by simpa [NoPole] using b) k.2)
  have fn n := IsFn.tr (Q := Q) (j n b x c).1 le_top
  have near : Tendsto (fun n => dist ((w n).1 * g * (w n)⁻¹.1).graph (Φ.far (fun t => Θ.tr t (J n b x c)) (Real.log M.scale, 0))) (hyperfilter ℕ) (𝓝 0) := by
    refine (squeeze_zero' (.of_forall fun _ => dist_nonneg) ((all.eventually_ge_atTop {b}).mono fun n m => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left Nat.hyperfilter_le_atTop
    obtain ⟨_, e⟩ := ((w₁ n).mul tends).mul (w₂ n)
    have := Φ.hasLim (fn n) (Real.log M.scale, 0)
    refine e ▸ Φ.limit.dist_lim_le ((u n).mono fun i h => ?_)
    exact h.2.2.2 b (by simpa using m) x c _ z z' l (proj i)
  obtain ⟨B, e, i⟩ := Φ.exists_tends_pow (fun n => (w n).1 * g * (w n)⁻¹.1) fun n => by grw [act_mul, act_mul, (unit n).2, act, (unit n).1]
  refine ⟨g, tends, act, tends.on on, ⟨B, e, integralOn_far cT i (fun n => (j n b x c).1) (fun n => On.mono (j n b x c).2 (Set.subset_iUnion T n))
    (e.2.symm.trans (Φ.pow.lim_eq_of_tendsto near)) fun ε e => .filter_mono Nat.hyperfilter_le_atTop ?_⟩,
    _, inferInstance, fun n => Bounds.far _ (fn n), (ultralimit_eq_iff.2 near).symm⟩
  filter_upwards [all.eventually_ge_atTop {b}, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e] with n m e y
  obtain ⟨U, -, k⟩ := h n M P pos hP p y.v (_, 0) rfl
  obtain ⟨u, u', k⟩ := k ⟨y.unit_pos, y.ord_pos⟩
  obtain ⟨f, proj, i⟩ := Frobenius.exists_isProj P y.ord_pos int z z' l
  refine ⟨_, fun θ t => ?_, ((excess_le_dist₂ ..).trans_eq (dist_comm ..)).trans ((k b (by simpa using m) x c f z z' l proj).trans e)⟩
  simp only [Lin.Map.mul_eq_comp]
  grw [Reduction.ValuationRanks.Valuations.pol_comp, Reduction.ValuationRanks.Valuations.pol_comp, u.pol_le t, u'.pol_le t, NoPole.pol_le (by simpa [NoPole] using i) t]; simp

end HugePrime
end RankTwoForms.Integers
