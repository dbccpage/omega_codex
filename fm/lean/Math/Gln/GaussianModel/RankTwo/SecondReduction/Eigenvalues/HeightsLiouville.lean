import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.Reading
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.LiouvilleInequality
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.PrimePowers
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic
import Gln.GaussianModel.RankTwo.Planes.Basic

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Topology RankTwoForms.Integers MeasureTheory Planes
open scoped ENNReal

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] (ρ : LayerReading L Ω) {Y : Ω.Sub ι} {Z : ρ.I → L.Sub ι}

variable (ι) in
theorem exists_le_ht : ∃ C, ∀ᶠ i in ρ.l, ∀ X, Bdl X → (ρ.layer i).N.pow ι ≤ X → X ≤ (ρ.layer i).M.pow ι →
    ht ((ρ.layer i).N.pow ι) ≤ ht X + C * (ρ.layer i).size := by
  obtain ⟨C, h⟩ := ρ.slopes
  refine ⟨Nat.card ι * (C + |C|), h.mono fun i ⟨h, top⟩ X x lo hi => ?_⟩
  generalize ρ.layer i = Λ at *
  have := Fintype.ofFinite ι
  have s : IsSubbundlePair Λ.N Λ.M := ⟨Λ.isBundle_layer, Λ.bundle_M, Λ.lt.le⟩
  have e (Y : L.Sub Unit) : (pi fun _ : ι => Y).reindex (.prodPUnit ι) = Y.pow ι := by ext; simp
  have : SlopesGe 0 (Λ.N.pow ι) (Λ.M.pow ι) (-C) := by
    rw [← step_eq_right ⟨Bdl.pow s.1, Bdl.pow s.2, pow_mono s.3⟩, ← e, ← e, step_reindex ⟨Bdl.pi fun _ => s.1, Bdl.pi fun _ => s.2, by simp [s.3]⟩,
      step_pi fun _ => s, (step_eq_right s).2 h]
  have k := slopesGe_zero.1 this X x lo hi
  have a := mul_le_mul (le_abs_self C) (sub_le_sub_left (rk_mono lo) _) (sub_nonneg.2 (rk_mono hi)) (abs_nonneg C)
  rw [Layer.height, le_div_iff₀ (show 0 < Λ.size from sub_pos.2 (RankLattice.rk_strictMono Λ.lt)), Layer.cut, top_inf_eq, sup_eq_left.2 (pow_mono s.3)] at top
  simp only [ht_pow s.1, ht_pow s.2, rk_pow, Layer.size, Nat.card_unique, Nat.cast_one] at top k a ⊢
  linear_combination k + a + (Nat.card ι : ℝ) * top

theorem ht_pair {X : L.Sub ι} {Z : L.Sub κ} (f : Mat ι κ) (x : Bdl X) (z : Bdl Z) :
    ht (X ⊓ Z.comap f) + ht (X.map f ⊔ Z) ≤ ht (X.prod Z ⊓ ker (f.comp .fst + .snd)) + ht ((X.prod Z).map (f.comp .fst + .snd)) := by
  rw [map_prod_comp_add]
  refine add_le_add (le_trans (le_of_eq ?_) (ht_map_le .fst (by in_class))) le_rfl
  congr 1; ext v; rw [mem_map_fst]; simp [Lin.Sub.Rel, add_eq_zero_iff_eq_neg']

structure Low (Z : ρ.I → L.Sub ι) : Prop where
  between (i) : (ρ.layer i).N.pow ι ≤ Z i ∧ Z i ≤ (ρ.layer i).M.pow ι
  le : ∃ C, ∀ᶠ i in ρ.l, Bdl (Z i) ∧ ht (Z i) - ht ((ρ.layer i).N.pow ι) ≤ C * (ρ.layer i).size

theorem bounded_iff : ρ.Bounded Y ↔ On ρ.sitesᶜ Y ∧ ∃ Z, ρ.Rel Y Z ∧ Low ρ Z := by
  simp only [LayerReading.Bounded, exists_and_left]
  refine and_congr_right' (exists_congr fun Z => and_congr_right fun h => ?_)
  have p i : 0 < (ρ.layer i).size := sub_pos.2 (RankLattice.rk_strictMono (ρ.layer i).lt)
  simp only [Layer.height, ρ.cut_eq h, div_le_iff₀ (p _)]
  exact ⟨.mk fun i => ρ.cut_eq h i ▸ ⟨le_sup_right, sup_le inf_le_right (pow_mono (ρ.layer i).lt.le)⟩, Low.le⟩

theorem low_bot : Low ρ fun i => (ρ.layer i).N.pow ι := ⟨fun i => ⟨le_rfl, pow_mono (ρ.layer i).lt.le⟩, 0, .of_forall fun i => ⟨Bdl.pow (ρ.layer i).isBundle_layer, by simp⟩⟩

variable {ρ} in
theorem Low.exact {Z' : ρ.I → L.Sub κ} (h : Low ρ Z) (k : Low ρ Z') (f : Mat ι κ) : (Low ρ fun i => Z i ⊓ (Z' i).comap f) ∧ (Low ρ fun i => (Z i).map f ⊔ Z' i) ∧
    ∃ C, ∀ᶠ i in ρ.l, Bdl ((Z i).prod (Z' i)) ∧ ht ((Z i).prod (Z' i)) - ht ((Z i).prod (Z' i) ⊓ ker (f.comp .fst + .snd)) -
      ht (((Z i).prod (Z' i)).map (f.comp .fst + .snd)) ≤ C * (ρ.layer i).size := by
  obtain ⟨p, A, a⟩ := h; obtain ⟨q, B, b⟩ := k; obtain ⟨C, c⟩ := exists_le_ht ι ρ; obtain ⟨D, d⟩ := exists_le_ht κ ρ
  have u i := And.intro (le_inf (p i).1 ((pow_le_comap _ f).trans (comap_mono f (q i).1))) (inf_le_of_left_le (b := (Z' i).comap f) (p i).2)
  have v i := And.intro (le_sup_of_le_right (a := (Z i).map f) (q i).1) (sup_le (map_le_iff.2 ((p i).2.trans (pow_le_comap _ f))) (q i).2)
  refine ⟨⟨u, A + B + D, ?_⟩, ⟨v, A + B + C, ?_⟩, A + B + C + D, ?_⟩
  all_goals
    filter_upwards [a, b, c, d] with i ⟨x, a⟩ ⟨y, b⟩ c d
    refine ⟨by in_class, ?_⟩
    linarith [c _ (by in_class) (u i).1 (u i).2, d _ (by in_class) (v i).1 (v i).2, ht_pair f x y, ht_prod x y,
      ht_exact (f.comp .fst + .snd) (Bdl.prod x y)]

def bounded : Class Ω :=
  have key {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y} (x : ρ.Bounded X) (y : ρ.Bounded Y) : ρ.Bounded (X ⊓ comap f Y) := by
    obtain ⟨o, Z, r, l⟩ := (bounded_iff ρ).1 x; obtain ⟨o', Z', r', l'⟩ := (bounded_iff ρ).1 y
    refine (bounded_iff ρ).2 ⟨by in_class, _, ρ.inf r (ρ.comap f r'), ?_⟩
    convert (l.exact l' f).1 using 2 with i
    have := (pow_le_comap _ f).trans (comap_mono f (l'.between i).1); obtain ⟨a, b⟩ := l.between i
    unfold Layer.cut; order
  have top {ι : Type} [Finite ι] : ρ.Bounded (⊤ : Ω.Sub ι) := by
    obtain ⟨C, h⟩ := ρ.slopes
    have l i : (ρ.layer i).N.pow ι ≤ (ρ.layer i).M.pow ι := pow_mono (ρ.layer i).lt.le
    refine (bounded_iff ρ).2 ⟨Class.top _, _, ρ.top, ?_⟩
    simp only [Layer.cut, top_inf_eq, sup_eq_left.2 (l _)]
    refine ⟨fun i => ⟨l i, le_rfl⟩, Nat.card ι * C, h.mono fun i h => ⟨Bdl.pow (ρ.layer i).bundle_M, ?_⟩⟩
    rw [ht_pow (ρ.layer i).bundle_M, ht_pow (ρ.layer i).isBundle_layer, Layer.size]
    linear_combination (Nat.card ι : ℝ) * slopesGe_zero.1 h.1 _ (ρ.layer i).isBundle_layer le_rfl (ρ.layer i).lt.le
  ⟨ρ.Bounded, top, fun x y => by simpa using key 1 x y, fun {_ _ _ _ f _} x => by
    obtain ⟨o, Z, r, l⟩ := (bounded_iff ρ).1 x
    refine (bounded_iff ρ).2 ⟨by in_class, _, ρ.map f r, ?_⟩
    simpa only [Layer.cut, inf_eq_left.2 (map_le_iff.2 ((l.between _).2.trans (pow_le_comap _ f)))] using (l.exact (low_bot ρ) f).2.1,
    fun x => by simpa using key _ top x⟩

variable {ρ}

theorem bounded_perm {g : Equiv.Perm Site} (f : ∀ s ∈ ρ.sites, g s = s) (y : ρ.Bounded Y) : ρ.Bounded (perm g Y) := by
  obtain ⟨o, Z, C, r, h⟩ := y
  refine ⟨by simpa only [g.image_compl, Site.image_of_fix f] using On.image o g, _, C, ρ.perm f r, h.mono fun i h => ⟨Invariant.bdl_perm g h.1, ?_⟩⟩
  simpa only [Layer.height, ρ.cut_eq (ρ.perm f r), ρ.cut_eq r, Invariant.ht_perm g h.1] using h.2

theorem exists_losses [Sheaves L] [Places L] (W : AllFields τ L) (y : ρ.Bounded Y) (f : Mat ι κ) :
    ∃ (Z : _) (b : ρ.I → RayPrime → L.Place → ℝ≥0∞) (C : ℝ), ρ.Rel Y Z ∧ (∀ i p, Measurable (b i p)) ∧
      (∀ i, ∑' p, ∫⁻ v, b i p v ∂placesOver W.primes p ≤ .ofReal C) ∧ ∀ᶠ i in ρ.l, ∀ p, ∀ᵐ v ∂placesOver W.primes p, ∀ θ,
        .ofReal (θ * ((ρ.layer i).rank ((ρ.layer i).cut ((Z i).map f)) - (ρ.layer i).test (power W p 1) v θ f (Z i))) ≤ b i p v := by
  classical
  obtain ⟨-, Z, r, l⟩ := (bounded_iff ρ).1 y
  obtain ⟨C, h⟩ := (l.exact (low_bot ρ) f).2.2
  obtain ⟨S, s, h⟩ := h.exists_mem
  have pos i : 0 < (ρ.layer i).size := sub_pos.2 (RankLattice.rk_strictMono (ρ.layer i).lt)
  have law p := placeLaw_power W p (θ := 1)
  have two : 0 < Real.log 2 / classDeg := div_pos (Real.log_pos one_lt_two) (mod_cast classDeg_pos)
  refine ⟨Z, fun i p v => if i ∈ S then .ofReal (lossAt (power W p 1) v (f.comp .fst + .snd) ((Z i).prod ((ρ.layer i).N.pow κ)) / (ρ.layer i).size) else 0,
    C / (Real.log 2 / classDeg), r, fun i p => by dsimp only; split <;> fun_prop, fun i => ?_, Filter.eventually_of_mem s fun i m p => ?_⟩ <;> have := pos i
  · by_cases m : i ∈ S; swap; · simp [m]
    simp only [m, ↓reduceIte, ← ofReal_integral_eq_lintegral_ofReal (((law _).integrable_lossAt _ _).div_const _)
      (.of_forall fun _ => div_nonneg (lossAt_nonneg ..) this.le), integral_div]
    refine ENNReal.summable.tsum_le_of_sum_le fun F => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => div_nonneg (integral_nonneg fun _ => lossAt_nonneg ..) this.le, ← Finset.sum_div]
    refine ENNReal.ofReal_le_ofReal ((div_le_div_iff₀ this two).2 (le_trans ?_
      ((sum_integral_lossAt_le _ (S := F) (fun p _ => law p) (fun _ _ _ _ n => power_inf (W := W) zero_le_one zero_le_one n) (h i m).1).trans (h i m).2)))
    rw [mul_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => lossAt_nonneg ..)
    rw [divisorDegree_power, one_mul]; gcongr; exact mod_cast p.2.two_le
  · filter_upwards [(law p).ae_mul_loss_le (f.comp .fst + .snd) (h i m).1] with v k θ
    simp only [m, ↓reduceIte]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (k θ) this.le))
    rw [Layer.rank, ρ.cut_eq (ρ.map f r), Layer.test, ρ.cut_eq r, map_prod_comp_add, Layer.cut,
      inf_eq_left.2 (map_le_iff.2 ((l.between _).2.trans (pow_le_comap _ f)))]; ring

end RankTwoForms.Eigen
