import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.LeavesAtPlaces
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.FarLatticeSides
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.FarSubsystemPairs
import Gln.GaussianModel.RankTwo.Lattices.Hecke

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Leaf Leaf.Column RankTwoForms.Congruence.Count
open RankTwoForms.Lattices (G Form)
open RankTwoForms.Integers (Model DegreeLe)

theorem eventually_avg (f : Form) {I : Type} {l : Filter I} {p : I → RayPrime} {q : I → ℝ} {a b η : ℝ} (tp : Tendsto (fun i => ((p i : ℕ) : ℝ)) l atTop)
    (ta : Tendsto (fun i => f.a (p i)) l (𝓝 a)) (tq : Tendsto (fun i => q i / √(p i : ℕ)) l (𝓝 b)) (e : 0 < η) :
    ∀ᶠ i in l, ∀ g, |avg (p i) (fun g => q i * f.f g) g - b * a * f.f (Rows.neighbour (p i) g)| ≤ η := by
  obtain ⟨⟨C, column⟩, D, lip⟩ := And.intro f.column f.lipschitz
  filter_upwards [((tq.abs.mul ((Real.tendsto_sqrt_atTop.comp tp).const_div_atTop C)).add (((tq.mul ta).sub_const (b * a)).abs.mul_const D)).eventually_le_const
    (u := η) (by simpa)] with i h g
  have := prime_pos (p i)
  grw [← h, Function.comp, ← column (p i) g, ← lip.abs_le (Rows.neighbour (p i) g), ← abs_mul, ← abs_mul, ← abs_add_le]
  refine le_of_eq (congrArg _ ?_)
  simp only [avg, ← Finset.mul_sum, Rows.neighbour]; field_simp; ring

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {Φ F : Far W} {𝓜 : Model S Y Φ} {f : Form} {c ν l : ℝ} {ξ : LogLeg} {u : LegTurn} {𝒦 : Kinds fun Λ => -c * f.f Λ} {y : ℕ → Heights.Complete.Frame Φ.K Φ.Pt × Φ.K.Mod Unit}
  (𝒵 : Pairs 𝓜 𝒦 y c) {s : F.I → ℝ} (𝒱 : Visit 𝓜 F fun i => .real (s i) * .exp (0, u) / .exp ξ) {k : F.I → ℕ}

theorem Visit.mirrored_eq {i} : 𝒱.tubes.mirrored i ξ = fun z m => (𝒱.T i).V.tube (𝓜.member (m * .of 1 (s i) * nearTurn u)) z := by
  funext z m
  refine congrArg (fun m => (𝒱.T i).V.tube (𝓜.member m) z) ?_
  ext : 1 <;> simp [funext_iff, mul_assoc, nearTurn]

namespace Pairs

abbrev sub (k : F.I → ℕ) (i) (b : Bool) : (𝒱.K i).Sub Unit := (𝒱.T i).V.emb (𝓜.down (𝒵.Z (k i) b))

variable (tk : Tendsto k F.𝒰 atTop)
include tk

theorem exists_flat (tn : Tendsto (fun i => 𝒦.n (k i)) F.𝒰 (𝓝 ν)) (ν0 : 0 < ν) (b) : ∃ M : ∀ i, (𝒱.K i).Mod Unit,
    (∀ i, M i ≤ lat (𝒵.sub 𝒱 k i b) ∧ lat (𝒵.sub 𝒱 k i b) ≲ M i) ∧ (∃ T : Set Site, T.Countable ∧ ∀ i, Lies T (M i)) ∧
    ∀ θ > 0, ∀ η > 0, ∀ᶠ i in F.𝒰, letI κ := ν ^ 2 * (𝒦.r (k i) ^ 2 * (y (k i)).1.κ)
      (1 - (cond b (4 * c ^ 2) 0 + η)) * (κ * (y (k i)).1.rank) ≤ (𝒱.tubes.w i).hullAt θ κ (M i) ((𝒱.T i).V.tube (𝒵.X (k i))) := by
  have κ0 k := (𝒵.valid k).κ_pos
  have : ∀ᶠ i in F.𝒰, ∃ θ, 0 < θ ∧ letI κ := ν ^ 2 * (𝒦.r (k i) ^ 2 * (y (k i)).1.κ)
      (Φ.gauss.hull κ (𝓜.up (𝒵.Z (k i) b)) fun z => ValuedField.red (𝒵.A (k i) z)) ≤
        (𝒱.tubes.w i).hullAt θ κ (lat (𝒵.sub 𝒱 k i b)) ((𝒱.T i).V.tube (𝒵.X (k i))) + κ * (2 * (y (k i)).1.rank / (F.p i : ℕ)) := by
    filter_upwards [tk.eventually (𝒵.has.and 𝒵.degree), 𝒱.deep, 𝒱.prime] with i ⟨⟨has, rank⟩, da, db, o⟩ deep prime
    have := κ0 (k i)
    rw [← hull_tube (T := 𝒱.T i) rfl has _ (by positivity), ← rank, ← prime]
    simpa only [span_lat] using ((eventually_gt_atTop 0).and (Place.eventually_hull_le (𝒱.sheets i) (𝒱.linked i) (𝒱.T i).le deep.1 o.pos (mean_r has (𝒱.T i).le)
      ((𝓜.reduction _).algebraic has o.pos da db 1 one_pos) (𝒱.inside i) (M := lat (𝒵.sub 𝒱 k i b)) (Λ := ν ^ 2 * (𝒦.r (k i) ^ 2 * (y (k i)).1.κ))
      (by within) (by positivity))).exists
  obtain ⟨θ, deep⟩ := this.choice
  choose M le ge flat lies using fun i => (𝒱.tubes.w i).exists_flat (θ i).log.exp (ν ^ 2 * (𝒦.r (k i) ^ 2 * (y (k i)).1.κ)) (lat (𝒵.sub 𝒱 k i b))
    ((𝒱.T i).V.tube (𝒵.X (k i))) (l := by have := κ0 (k i); positivity)
  choose T cT on using fun k => Site.exists_large (eventually_on (𝒵.Z k b))
  refine ⟨M, fun i => ⟨le i, _, ge i⟩, ⟨_, Set.countable_iUnion fun k => (cT k).union (𝒵.X k).countable, fun i => Lies.mono (lies i _ ((cT _).union (𝒵.X (k i)).countable)
    (by simpa using On.inl ((𝒱.T i).V.emb.on (𝓜.down.on (on (k i))))) fun z => On.inr (Place.on_tube ..)) (Set.subset_iUnion_of_subset (k i) le_rfl)⟩, fun t t0 η η0 => ?_⟩
  filter_upwards [deep, tk.eventually (𝒵.le_hull b _ (half_pos η0)),
    (((F.tendsto_real.const_div_atTop 2).const_add (1 - (cond b (4 * c ^ 2) 0 + η))).const_mul (ν ^ 2)).eventually_lt
      ((tendsto_const_nhds (x := 1).min ((tendsto_const_nhds (x := ν ^ 2)).div (tn.pow 2) (by positivity))).mul ((tn.pow 2).const_mul (1 - (cond b (4 * c ^ 2) 0 + η / 2))))
      (by rw [div_self (by positivity), min_self]; field_simp; linarith)] with i ⟨θ0, deep⟩ hull lt
  have := κ0 (k i); have := (𝒵.valid (k i)).rank_pos
  have n0 : 0 < 𝒦.n (k i) := by linarith [(𝒦.n_mem (k i)).1]
  grw [← flat i t t0, Real.exp_log θ0, ← sub_le_iff_le_add.2 deep, ← Φ.gauss.hull_mono_left (Λ := min 1 (ν ^ 2 / 𝒦.n (k i) ^ 2) *
    (𝒦.n (k i) ^ 2 * (𝒦.r (k i) ^ 2 * (y (k i)).1.κ))) _ (by grw [min_le_right]; apply le_of_eq; field_simp) le_rfl, ← Φ.gauss.mul_hull_le _ _ _ (min_le_left ..), ← hull]
  dsimp at lt
  linear_combination 𝒦.r (k i) ^ 2 * (y (k i)).1.κ * (y (k i)).1.rank * lt.le

theorem absorbs (ts : Tendsto (fun i => s i / 𝒦.r (k i) ^ 2) F.𝒰 (𝓝 1)) (n₁ n₂) : (𝒱.leaves.primes n₁ n₂).Absorbs (𝒱.tubes.mirrored · ξ)
    (fun i b => sampledSystem₂ (𝒵.sub 𝒱 k i b) ((𝒱.T i).V.tube (𝒵.X (k i)))) (fun i => 𝒦.r (k i) ^ 2 * (y (k i)).1.κ) fun i => (y (k i)).1.rank := fun η Λ η0 Λ0 => by
  obtain ⟨γ, γ0, h⟩ := 𝒵.hull_le u η0 Λ0
  refine ⟨γ, γ0, fun a la b lb => (h a la b lb).mono fun p h m d d' => ?_⟩
  filter_upwards [(tk.prodMk ts).eventually (h m d d'), tk.eventually 𝒵.has] with i h ⟨has, _⟩ j
  have := (inv_pos.2 γ0).trans_le la; have := (inv_pos.2 γ0).trans_le lb; have := (𝒵.valid (k i)).κ_pos; have := 𝒦.one_le (k i)
  refine le_of_eq_of_le ?_ (h j)
  rw [𝒱.mirrored_eq, div_mul_cancel₀ _ (by positivity)]
  simpa only [Descent.plain, Multiset.map_map, Function.comp_def] using hull_tube_mul (T := 𝒱.T i) (Λ := Λ * (a * b * (𝒦.r (k i) ^ 2 * (y (k i)).1.κ))) rfl has (𝒵.Z (k i) j)
    (by positivity) ((Descent.blocksOf p 0 a + m).map (· * .of 1 (s i) * nearTurn u))

variable (tr : Tendsto (fun i => 𝒦.r (k i) ^ 2 / (F.p i : ℕ)) F.𝒰 (𝓝 ξ.1.exp))
include tr

omit tk in
theorem _root_.RankTwoForms.Congruence.Kinds.tendsto_root : Tendsto (fun i => 𝒦.r (k i) / √(F.p i : ℕ)) F.𝒰 (𝓝 (ξ.1 / 2).exp) := by
  simpa [Real.exp_half, Real.sqrt_sq (zero_le_one.trans (𝒦.one_le _))] using tr.sqrt

theorem rule (tn : Tendsto (fun i => 𝒦.n (k i)) F.𝒰 (𝓝 ν)) (slow : ∀ᶠ k in atTop, 𝒦.C k ≤ √(𝒦.r k)) :
    ∃ h, (𝒱.leaves.primes (ν * ξ.1.exp) ν).Rule (fun i => 𝒵.X (k i)) (fun i => (y (k i)).1.rank) h ∧ ∀ i, (𝒱.T i).κ * 𝒦.r (k i) ≤ h i := by
  obtain ⟨A, degree⟩ := 𝒵.hasDegree
  have root := Real.tendsto_sqrt_atTop.comp (𝒦.tendsto_r.comp tk)
  have r1 i := 𝒦.one_le (k i); have s1 i := Real.one_le_sqrt.2 (r1 i)
  refine ⟨_, 𝒱.rule (O := (𝒵.O <| k ·)) (A := (𝒵.A <| k ·)) (a := fun i => 𝒦.n (k i) * 𝒦.r (k i) ^ 2 + 1) (b := fun i => (|A| + 2) * (√(𝒦.r (k i)) * 𝒦.r (k i))) ?_
    (by simpa [add_div, mul_div_assoc] using (tn.mul tr).add (F.tendsto_real.const_div_atTop 1))
    (((tr.const_mul (|A| + 2)).div_atTop root).congr fun i => by have := r1 i; dsimp; field_simp; simp [zero_le_one.trans this])
    ((((𝒦.tendsto_root tr).const_mul (|A| + 2)).pos_mul_atTop (by positivity) root).congr fun i => by dsimp; ring),
    fun i => mul_le_mul_of_nonneg_left (by have := r1 i; grw [← s1, ← abs_nonneg A]; linarith) (sub_nonneg.2 (𝒱.inside i).le)⟩
  filter_upwards [tk.eventually ((𝒵.has.and 𝒵.degree).and (degree.and slow))] with i ⟨⟨⟨has, rank⟩, da, db, o⟩, degree, slow⟩
  have := r1 i; have := 𝒦.le_C (k i)
  exact ⟨has, rank, o, da, fun Λ l => (db Λ l).trans (by grw [slow, ← abs_nonneg A]; nlinarith [s1 i]),
    (degree.sharp _).mono (.of_forall fun _ => by gcongr; linarith [le_abs_self A])⟩

theorem exists_isTyped (ts : Tendsto (fun i => s i / 𝒦.r (k i) ^ 2) F.𝒰 (𝓝 1)) (ta : Tendsto (fun i => f.a (F.p i)) F.𝒰 (𝓝 l)) (slow : 𝒦.Slow (c ^ 3) Real.sqrt)
    (blocks : ∀ ν > 0, (𝒱.leaves.primes (ν * ξ.1.exp) ν).HasBlocks (𝒱.tubes.mirrored · ξ)) (c0 : 0 < c) (c1 : c ≤ 1 / 4)
    (small : ∀ x, |c * f.f x| ≤ 1 ∧ |c * (l / (2 * (ξ.1 / 2).cosh) * f.f x)| ≤ 1) : ∃ ν > 0, ∃ M : ∀ i, Bool → (𝒱.K i).Mod Unit,
      (∀ i, M i true ≋ lat (𝒵.sub 𝒱 k i true)) ∧ (∃ T : Set Site, T.Countable ∧ ∀ i, Lies T (M i true)) ∧
      (𝒱.leaves.primes (ν * ξ.1.exp) ν).IsTyped (𝒱.tubes.mirrored · ξ) (fun i => 𝒵.X (k i)) M (fun i => 𝒦.r (k i) ^ 2 * (y (k i)).1.κ) (fun i => (y (k i)).1.rank)
        (fun x => c * (l / (2 * (ξ.1 / 2).cosh) * f.f x)) (4 * c ^ 2) := by
  have compact {u : F.I → ℝ} {a b} (h : ∀ᶠ i in F.𝒰, u i ∈ Set.Icc a b) : ∃ x ∈ Set.Icc a b, Tendsto u F.𝒰 (𝓝 x) := isCompact_Icc.ultrafilter_le_nhds' (F.𝒰.map u) h
  obtain ⟨ν, ⟨lo, hi⟩, tn⟩ := compact (.of_forall fun i => ⟨slow.le_n (k i), (𝒦.n_mem _).2⟩)
  obtain ⟨t, ⟨t0, t1⟩, tt⟩ := compact (tk.eventually 𝒵.factor_mem)
  have c2 : c ^ 2 ≤ 1 / 16 := by nlinarith
  replace lo : 1 - 4 * c ^ 2 ≤ ν := by nlinarith
  have ν0 : 0 < ν := by linarith
  choose M comm lies flat using 𝒵.exists_flat 𝒱 tk tn ν0
  have eq i b : span (M b i) = 𝒵.sub 𝒱 k i b := by simpa using le_antisymm (span.mono (comm b i).1) (comm b i).2.span_le
  have κ0 i : 0 < 𝒦.r (k i) ^ 2 * (y (k i)).1.κ := by have := 𝒦.one_le (k i); have := (𝒵.valid (k i)).κ_pos; positivity
  have r0 i := (𝒵.valid (k i)).rank_pos
  obtain ⟨C, lip⟩ := f.lipschitz
  have m := lip.continuous.measurable
  obtain ⟨h, rule, big⟩ := 𝒵.rule 𝒱 tk tr tn slow.C_le
  refine ⟨ν, ν0, fun i b => M b i, fun i => ⟨.of_le (comm _ i).1, (comm _ i).2⟩, lies true, ⟨by positivity, by linarith⟩, ⟨lo, hi⟩, κ0, r0, by fun_prop,
    fun x => (small x).2, fun i => .of_le ((comm _ i).1.trans (lat_le_ball _)), ?_, blocks ν ν0, by simpa only [eq] using 𝒵.absorbs 𝒱 tk ts _ _,
    fun i x => 𝒵.factor (k i) * 𝒦.r (k i) * (-c * f.f x), 2 + |t / ν * (ν * ξ.1.exp + ν)|, by positivity, t, ⟨by nlinarith, t1⟩,
    by positivity, .of_forall fun i => mul_pos (by positivity) (κ0 i), by fun_prop, fun η η0 => ?_, ⟨h, rule, ?_⟩, ?_, flat,
    by simpa only [eq] using (𝒵.absorbs 𝒱 tk ts _ _).blocks (blocks ν ν0) ν0 κ0 r0⟩
  · filter_upwards [tk.eventually 𝒵.rk_le] with i h
    simp only [eq, Emb.rk_eq]; nlinarith [mul_pos (κ0 i) (r0 i)]
  · filter_upwards [tk.eventually (𝒵.typed (ξ.1.exp + 1) _ (half_pos η0.1)), tn.eventually_le_const (lt_add_of_pos_right ν (half_pos η0.1)), 𝒱.prime,
      𝒱.deep, tr.eventually_le_const (lt_add_one _),
      eventually_avg f F.tendsto_real ta (q := fun i => 𝒵.factor (k i) * 𝒦.r (k i) * -c) (((tt.mul (𝒦.tendsto_root tr)).mul_const (-c)).congr fun i => by ring) η0.1]
      with i typed hn prime deep le near
    obtain ⟨n, o, tame, sized, a, b, mean⟩ := typed _ (𝒱.T i) rfl (𝒱.linked i) deep.1 (prime ▸ (div_le_iff₀ (prime_pos _)).1 le)
    have mono {o b} (h : (𝒱.T i).Typed (𝒵.X (k i)) (y (k i)).1.rank o (η / 2) (lat (𝒵.sub 𝒱 k i b))) : (𝒱.T i).Typed (𝒵.X (k i)) (y (k i)).1.rank o η (M b i) :=
      have le := mul_le_mul_of_nonneg_right (half_le_self η0.1.le) (r0 i).le
      have ⟨p, q, Z, m, m0, e, h, k, h'⟩ := Spread.typed_of_within h (comm _ i).1 (comm _ i).2
      ⟨p, q, Z, m, m0, e, h.trans le, k, h'.trans le⟩
    refine ⟨⟨n, o, tame, sized, mono a, mono b, mean.trans (by linarith)⟩,
      by linarith [η0.2, abs_nonneg (t / ν * (ν * ξ.1.exp + ν))], fun g => by grw [abs_mul, abs_neg, (small _).2]; linarith, fun g => ?_⟩
    refine le_of_eq_of_le ?_ (near g)
    simp only [show (𝓜.reduction (𝒱.x i)).place.p = _ from prime, mul_assoc, Real.cosh_eq, Real.exp_neg]
    rw [show ξ.1.exp = (ξ.1 / 2).exp * (ξ.1 / 2).exp by simp [← Real.exp_add]]
    congr 2; field_simp
  · filter_upwards [tk.eventually 𝒵.factor_mem] with i ⟨a, b⟩ x
    have := 𝒦.one_le (k i); have κ : 0 < (𝒱.T i).κ := sub_pos.2 (𝒱.inside i)
    grw [← big, abs_mul, abs_mul, neg_mul, abs_neg, (small x).1, abs_mul, abs_le.2 ⟨by linarith, b⟩, abs_of_pos κ, abs_of_pos (by positivity)]; simp
  · simp [Rows.mean_neighbour (𝒱.passes.le _) _ f.f m ⟨C, lip.abs_le⟩, f.mean]

end Pairs
end RankTwoForms.Congruence
