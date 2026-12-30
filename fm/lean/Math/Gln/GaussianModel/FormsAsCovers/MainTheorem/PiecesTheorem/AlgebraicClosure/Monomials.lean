import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Factor
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Factor
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Cover

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count FormsAsCovers.Powers Filter Topology
open Grand.Volume (Exact IsUnits Rep Apt vol counter sp single)
open Grand.Variety (late)
open Grand.Toric (points)
open scoped Pointwise Grand.Volume

def Divides {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (k : SubField Ω) [Exact k] (ε : ℝ) (N V W : Finset (Op Ω)) : Prop :=
  ∃ σ ∈ sp (Op k.lin) V, ∃ y, ‖y‖ ≤ ε ∧ IsDenominator (Op k.lin) σ y N W

section

variable (𝓕 : Factor) {ε : ℝ} {Q : Val 𝓕.E → ℝ}

theorem exists_divides (e : 0 < ε) : ∃ θ > 0, ∀ {N V W v w}, (counter 𝓕.stable).HasMult W v → (counter 𝓕.stable).HasMult V w → 0 < w → 1 ≤ V →
    Apt N V → Apt N W → (v + w) * (counter 𝓕.stable).tail (N * V ⊔ W) (v + w) < v + θ * w →
      ∀ R, ∃ Z, 𝓕.IsBase Z ∧ Apt R Z ∧ ∀ᶠ n in late, Divides 𝓕.k ε (N n) (V n * Z n) (W n * Z n) := by
  refine (Volume.exists_move (K := Op 𝓕.k.lin) (F := Op 𝓕.F) (𝒰 := late) e).imp fun θ => .imp_right fun move N V W v w hw hv p one a b near R => ?_
  obtain ⟨Y, κ, Z, r, o, neg, reads⟩ := Volume.exists_base 𝓕.stable ![V, W, N * V ⊔ W, N, R]
  have c : Apt N Z := (reads 3).apart
  refine ⟨Z, ⟨Y, r, o, neg⟩, (reads 4).apart, ?_⟩
  filter_upwards [move _ N V W Z κ v w hw hv p (one.trans (Volume.le_mul_of_one o V)) ((a.symm.sup b.symm).sup c.symm).symm (reads 0) (reads 1) (reads 2) near]
  rintro n ⟨σ, mem, unit, sep, y, small, le⟩
  refine ⟨σ, mem, y, small, unit, sep, fun s m => ?_⟩
  obtain ⟨x, i, t, d, e⟩ := Submodule.mem_sup.1 (le (Submodule.subset_span (Finset.mul_mem_mul m (Finset.mem_singleton_self σ))))
  exact ⟨x, i, by rwa [← e, add_sub_cancel_left]⟩

theorem exists_below (q : IsPolytope Q) (z : 0 ≤ Q) (pos : 0 < vol 𝓕.numbers Q) (e : 0 < ε) : ∃ δ > 0, ∀ a : ℤ, ∃ b, ∀ {Y S}, Rep 𝓕.k Y S → 1 ∈ S →
    𝓕.H.Size Y (2 ^ a * δ) → ∃ (X : ℕ → Sys 𝓕.F) (V : ℕ → _), (∀ T > 0, 𝓕.H.Within late X T b) ∧ (∀ n, Rep 𝓕.k (X n) (V n)) ∧ 1 ≤ V ∧
      (𝓕.isUnits.monos 𝓕.stable).Below V ((2 : ℚ) ^ a • points Q) ∧ ∀ᶠ n in late, Divides 𝓕.k ε S (V n) (V n) := by
  obtain ⟨θ, t, move⟩ := exists_divides 𝓕 e
  obtain ⟨X, f, b, bd⟩ := 𝓕.isUnits.exists_fills 𝓕.stable q z
  have eq Λ l := f.hull_eq (Λ := Λ) q l
  change 0 < vol (𝓕.isUnits.numbers 𝓕.stable) Q at pos
  generalize vol (𝓕.isUnits.numbers 𝓕.stable) Q = v at pos eq
  refine (𝓕.stable.small f.systems (Λ := v + v) (by positivity) (half_pos (mul_pos t pos))).imp fun δ => .imp_right fun small a =>
    ⟨2 ^ a * b + 2 * 1, fun {Y S} r unit size => ?_⟩
  have a0 := zpow_pos (two_pos (α := ℝ)) a
  have w : 𝓕.H.Within late (fun _ => Y) (2 ^ a) (2 ^ a * δ) := .of_forall fun _ => ⟨size.over, size.le a0.le⟩
  obtain ⟨W, s, one, fill, c⟩ : ∃ W, (∀ n, Rep 𝓕.k (𝓕.φ.dyadic X a n) (W n)) ∧ 1 ≤ W ∧ (𝓕.isUnits.monos 𝓕.stable).Fills W ((2 : ℚ) ^ a • points Q) ∧ Apt (fun _ => S) W :=
    have ⟨W, r, o, f⟩ := f (2 ^ a) (by positivity)
    have ⟨j, c⟩ := Volume.exists_separatedFamilies_smul W fun _ => S
    ⟨j • W, fun n => by simpa [Scaling.dyadic] using (r n).copy _, Volume.one_le_copy o j, f.copy j, c.symm⟩
  have mult : (counter 𝓕.stable).HasMult W ((2 ^ a) ^ 𝓕.d * v) := fun Λ l => (Volume.tail_eq _ s one l).trans (𝓕.stable.hull_dyadic_min f.systems eq a l.le)
  obtain ⟨Z, ⟨Y', r', i, neg⟩, off, h⟩ := move mult mult (by positivity) one c c (by
    have sub : W ≤ (fun _ => S) * W := c.commute ▸ Volume.le_mul_of_one (fun _ => Finset.one_subset.2 unit) W
    replace small := small (𝓕.φ.dyadic (fun _ => Y) (-a))
      (by simpa +unfoldPartialApp [Scaling.dyadic, zpow_ne_zero] using w.flow 𝓕.stable.scales (zpow_pos two_pos (-a)) (by positivity))
    rw [sup_eq_left.2 sub, Volume.tail_eq 𝓕.stable (X := 𝓕.φ.dyadic (𝓕.φ.dyadic (fun _ => Y) (-a) * X) a)
      (fun n => by simpa [𝓕.φ.dyadic_mul, 𝓕.φ.dyadic_dyadic] using r.mul (s n) (c.1 n)) (one.trans sub) (by positivity), ← mul_add,
      𝓕.stable.hull_dyadic ((w.systems.dyadic ..).mul f.systems) a (by positivity), mul_left_comm, ← mul_add]
    gcongr; linarith [eq (v + v) (by positivity), min_le_left v (v + v), mul_pos t pos]) W
  refine ⟨𝓕.φ.dyadic X a * Y', W * Z, fun T p => .mul ?_ (neg.within p.le one_pos) p.le, fun n => (s n).mul (r' n) (off.1 n), one.trans (Volume.le_mul_of_one i W),
    fill.below.of_sub (.of_small ((Volume.tendsto_small 𝓕.stable (l := pure ()) (fun _ => r') (fun _ => i) neg).frequently
      (.of_forall fun _ => ⟨1, by simpa, by rw [one_smul]⟩))), h⟩
  simpa +unfoldPartialApp [Scaling.dyadic, mul_div_cancel₀ _ a0.ne'] using (bd _ (div_pos p a0)).flow 𝓕.stable.scales a0 (by positivity)

end

def halves (G : Val (Fin 2 → ℚ)) : ℝ := ∑ j, max (G (-Pi.single j 1)) 0

theorem isPolytope_halves : IsPolytope halves := by unfold halves; fun_prop

theorem le_halves {r : Fin 2 → ℚ} {t : ℚ} (h : ∀ j, r j ∈ Set.Icc (-t) 0) (G : Val (Fin 2 → ℚ)) : G r ≤ t * halves G := by
  rw [show r = ∑ j, (-r j) • -Pi.single j 1 by ext j; fin_cases j <;> simp, map_sum, halves, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have : (0 : ℝ) ≤ (-r j : ℚ) := mod_cast neg_nonneg.2 (h j).2
  rw [Val.map_rat]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) this).trans (mul_le_mul_of_nonneg_right (mod_cast neg_le.1 (h j).1) le_sup_right)

theorem mem_halves {t : ℚ} (p : 0 < t) {r} : r ∈ t • points halves ↔ ∀ j, r j ∈ Set.Icc (-t) 0 := by
  rw [← Volume.points_smul p, Toric.mem_points]
  refine ⟨fun h j => ?_, le_halves⟩
  let G : Val (Fin 2 → ℚ) := .mk' (fun r => r j) (by simp)
  have a : G r ≤ t * halves G := h G; have b : (-G) r ≤ t * halves (-G) := h (-G)
  rw [Set.mem_Icc, ← Rat.cast_le (K := ℝ), Rat.cast_neg, neg_le]
  fin_cases j <;> simpa [G, halves] using And.intro b a

variable {L : Lin} [World L] [Arith L] {F : CoverField L} (𝓜 : F.Moderate) (𝓣 : F.Two)

theorem vol_halves : vol (𝓜.sqFactor 𝓣).numbers halves = 1 := by
  have : halves = Lower.cube (Pi.single · 1) + Toric.lin (-∑ j, Pi.single j 1) := funext fun G => by
    simp only [halves, Lower.cube, Fin.sum_univ_two]; simp [Toric.seg, Toric.lin]; grind
  refine .trans ?_ (𝓜.vol_cube 𝓣)
  rw [this, Volume.vol, Volume.vol, Chow.of_add (by unfold Lower.cube; fun_prop) (by fun_prop), show Chow.of (Toric.lin _) = 0 from Chow.of_unit _, add_zero]

local notation "𝐌" => 𝓣.isUnits_sq.monos (𝓜.sqStable 𝓣)

theorem exists_monomials {t : ℚ} {δ : ℝ} {N} (p : 0 < t) (b : Volume.Monos.Below 𝐌 N (t • points halves)) (z : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → _) (a : ι → _) (T : ℕ → Finset (Op F.Sq)) (g : ℕ → Laurent.Sym), (∀ i, r i ∈ t • points halves ∧ Volume.Monos.Mono 𝐌 (r i) (a i)) ∧
      ∀ᶠ n in late, Variety.Cover.Tiny F.sqSizes δ (T n) ∧ Sep (.image (a · n) .univ) (T n) ∧ Divides F.sqConsts δ (g n • N n) (T n) (.image (a · n) .univ * T n) := by
  obtain ⟨θ, θ0, move⟩ := exists_divides (𝓜.sqFactor 𝓣) z
  obtain ⟨X, f, bd⟩ := 𝓣.isUnits_sq.exists_fills (𝓜.sqStable 𝓣) isPolytope_halves fun _ => by unfold halves; positivity
  obtain ⟨u, u0 : 0 < u, low⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (bd.eventually_flow (𝓜.sqStable 𝓣).scales one_pos (half_pos z))
  obtain ⟨m, big⟩ := exists_nat_gt (t / u)
  obtain ⟨η, η0, rfl⟩ : ∃ η > 0, t = (m + 1) * η := ⟨t / (m + 1), by positivity, by field_simp⟩
  have η1 : (0 : ℝ) < η := mod_cast η0
  replace low : F.sqSizes.Within late _ _ _ := low (a := η) ⟨η1, by rw [div_lt_iff₀ u0] at big; push_cast at big; nlinarith [m.cast_nonneg (α := ℝ)]⟩
  let r (i : Fin 2 → Fin (m + 2)) (j) : ℚ := -(i j * η)
  choose a mono using fun i => Volume.Monos.exists_mono 𝐌 (r i)
  let G (n) : Finset (Op F.Sq) := .image (a · n) .univ
  have grid : Volume.Monos.Fills 𝐌 G (.range r) := by
    convert Volume.Monos.Fills.finsetSup (s := .univ) fun i _ => .of_mono (mono i) <;> ext <;> simp [G, eq_comm]
  obtain ⟨V, s, one, fill, c⟩ : ∃ V, (∀ n, Rep F.sqConsts (F.sqScaling.flow η (X n)) (V n)) ∧ 1 ≤ V ∧ Volume.Monos.Fills 𝐌 V (η • points halves) ∧ Apt V G :=
    have ⟨V, r, o, f⟩ := f η η0
    have ⟨g, c⟩ := Volume.exists_separatedFamilies_smul V G
    ⟨g • V, fun n => (r n).copy _, Volume.one_le_copy o g, f.copy g, c⟩
  have sum : ((m + 1) * η) • points halves + η • points halves ⊆ ((m + 2) * η) • points halves := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp (disch := positivity) only [mem_halves, Set.mem_Icc, Pi.add_apply] at hx hy ⊢
    exact fun j => by constructor <;> linarith [hx j, hy j]
  have mem i : r i ∈ ((m + 1) * η) • points halves := (mem_halves p).2 fun j =>
    ⟨neg_le_neg (by gcongr; exact_mod_cast (i j).is_le), neg_nonpos.2 (by positivity)⟩
  have both : Volume.Monos.Fills 𝐌 (G * V) (((m + 2) * η) • points halves) := by
    convert grid.mul fill c.symm
    refine subset_antisymm (fun x h => ?_) ((Set.add_subset_add_right (Set.range_subset_iff.2 mem)).trans sum)
    rw [mem_halves (by positivity)] at h
    have : ∀ j, ∃ i : Fin (m + 2), x j + i * η ∈ Set.Icc (-η) 0 := fun j => by
      obtain ⟨lo, hi⟩ := h j
      obtain e | lt := lo.eq_or_lt
      · exact ⟨.last _, by constructor <;> simp <;> linarith⟩
      have z : 0 ≤ -x j / η := div_nonneg (by linarith) η0.le
      exact ⟨⟨⌊-x j / η⌋₊, (Nat.floor_lt z).2 ((div_lt_iff₀ η0).2 (by push_cast; linarith))⟩,
        by linarith [(div_lt_iff₀ η0).1 (Nat.lt_floor_add_one (-x j / η))], by linarith [(le_div_iff₀ η0).1 (Nat.floor_le z)]⟩
    choose i near using this
    exact ⟨r i, ⟨i, rfl⟩, _, (mem_halves η0).2 near, by ext; simp [r]⟩
  have mult {W} {t : ℚ} (p : 0 < t) (f : Volume.Monos.Fills 𝐌 W (t • points halves)) :=
    𝓣.isUnits_sq.hasMult (𝓜.sqStable 𝓣) (P := (t : ℝ) • halves) (isPolytope_halves.smul p.le) (Volume.points_smul p halves ▸ f)
  have pos : 0 < vol (𝓜.sqFactor 𝓣).numbers ((η : ℝ) • halves) := by rw [Vol.vol_smul _ isPolytope_halves, vol_halves]; positivity
  have whole := mult (by positivity) both
  obtain ⟨g, off⟩ := Volume.exists_separatedFamilies_smul N (G ⊔ V)
  rw [Volume.separatedFamilies_sup_right] at off
  obtain ⟨Z, ⟨Y, rep, o, neg⟩, apart, div⟩ := move whole (mult η0 fill) pos one off.2 (off.1.symm.mul off.2.symm).symm (by
    have z := add_pos_of_nonneg_of_pos whole.nonneg pos
    have := mul_le_mul_of_nonneg_left ((((((b.copy g).mul fill.1 off.2).mono sum).sup both.1).sub both.2).le.tail_le z) z.le
    rw [whole _ z] at this
    exact (this.trans (min_le_left ..)).trans_lt (lt_add_of_pos_right _ (mul_pos θ0 pos))) (G ⊔ V)
  rw [Volume.separatedFamilies_sup_left] at apart
  refine ⟨_, inferInstance, r, a, V * Z, g, fun i => ⟨mem i, mono i⟩, ?_⟩
  filter_upwards [div, (low.mul (neg (δ / 4) (by positivity)) zero_le_one).mono (s' := δ) (by linarith)] with n div tiny
  exact ⟨⟨_, _, .of_rep ((s n).mul (rep n) (apart.2.1 n)) (one.trans (Volume.le_mul_of_one o V) n), le_rfl, tiny⟩, (c.mul apart.1.symm).symm.1 n,
    (congrArg (Divides _ _ _ _) (mul_assoc (G n) (V n) (Z n))).mp div⟩

end FormsAsCovers.Summit.Closed
