import Gln.GaussianModel.Foundations.Motives.PolynomialValues.ThinProfiles

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values Sheaf
open Integers (placesOver)
open Rules (IsOpenProfile mass comass Within)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {φ φ' : Z → ℝ} {ε η : ℝ}

namespace Values
variable {X Y K : L.Sub Unit} {v : L.Place} {a b : ℝ}

omit [Places L] in
theorem sheaf_sup_indep (i : Indep X Y) (b : Bdl X) (b' : Bdl Y) : sheaf (X ⊔ Y) = sheaf X ⊔ sheaf Y := by
  have := sheaf_sat_eq_iff (F := sheaf X ⊔ sheaf Y)
  rw [Hom.map_sup, sat_sheaf b, sat_sheaf b', height_sheaf_sup b b', i.ht_inf b b', i.ht_sup b b'] at this
  exact this.2 (by linarith)

theorem le_tail_of_reductionLE (bX : Bdl X) (bK : Bdl K) (h : ReductionLE v a X K) (p : 0 ≤ b) (l : b < a) : 1 - rk K ≤ tail (sheaf X ⊔ sheaf K) v b := by
  have h1 := le_lenTo_sub (sheaf X ⊔ sheaf K) v p l.le
  have h2 := lenTo_mono (le_sup_right (a := sheaf X) (b := sheaf K)) v (le_refl b)
  rw [lenTo_of_reductionLE bX bK (p.trans_lt l) h, Nat.card_unique, Nat.cast_one] at h1
  rw [lenTo_sheaf bK v p] at h2
  nlinarith

omit [Sheaves L] [Places L] in
theorem Jets.mono {ι : Type*} [Fintype ι] {K : ι → L.Sub Unit} {σ R} (h : Jets K σ R ε) (l : ε ≤ η) (l' : η ≤ 1) : Jets K σ R η :=
  have ⟨_, _⟩ := And.intro h.slope_pos h.rank_pos
  { h with
    rank_le := h.rank_le.trans l
    le_one := l'
    ht_le := h.ht_le.trans (by gcongr)
    slopes g V b k := le_trans (by have := sub_nonneg.2 (rk_le_one V); gcongr) (h.slopes g b k) }

end Values

namespace Background
variable (S : Background C w)

theorem lenTo_le {K : L.Sub Unit} {v : L.Place} {a : ℝ} (i) (b : Bdl K) (o : On C.sites K) (p : 0 < a) (q : 0 < η)
    (h : ∀ t ∈ Icc η (2 * S.bound), ReductionLE v (t * a) (C.K w (t • S.ψ i)) K) :
    lenTo (sheaf S.sections ⊔ sheaf K) v (2 * S.bound * a) ≤ (2 * S.bound - (S.bound - η) * (1 - rk K)) * a := by
  have hB := S.bound_pos
  have r := sub_nonneg.2 (rk_le_one K)
  rw [lenTo_eq _ _ (by positivity), ← intervalIntegral.integral_of_le (by positivity), Nat.card_unique, Nat.cast_one]
  suffices (S.bound - η) * (1 - rk K) ≤ ∫ x in 0..2 * S.bound, tail (sheaf S.sections ⊔ sheaf K) v (x * a) by
    rw [intervalIntegral.integral_comp_mul_right _ p.ne', zero_mul, smul_eq_mul, le_inv_mul_iff₀ p] at this; linarith
  have I : IntervalIntegrable (fun x => rk (S.mark i (S.bound - η - x))) volume 0 (2 * S.bound) :=
    Monotone.intervalIntegrable fun _ _ l => antitone_rk _ (by linarith)
  refine le_trans ?_ (intervalIntegral.integral_mono_on (by positivity) ((intervalIntegrable_const (c := 1)).sub I |>.mul_const (1 - rk K))
    (Antitone.intervalIntegrable fun _ _ l => antitone_tail _ v (by gcongr)) fun x m => ?_)
  · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub intervalIntegrable_const I,
      intervalIntegral.integral_comp_sub_left fun x => rk (S.mark i x), integral_rk,
      surplus_of_le ((S.isMark i).1.mono fun x m => show _ ≤ x by linarith [m.1]), (S.isMark i).2, intervalIntegral.integral_const, smul_eq_mul]
    gcongr ?_ * _; linarith [surplus_nonneg (S.mark i) (S.bound - η - 0)]
  rcases le_total (2 * S.bound) (x + η) with l | l
  · simp [Flag.lawSupportedIn_Ici_iff.1 ((S.isMark i).1.mono fun y m => show S.bound - η - x ≤ y by linarith [m.1])]
  have s := S.isSections.le i (S.bound - η - x) ⟨by linarith, by linarith [m.1]⟩
  rw [show S.bound - (S.bound - η - x) = x + η by ring] at s
  have bK := (C.K_smul (S.profiles.1 i) (S.profiles.2 i) ⟨by linarith [m.1], l⟩ (S.mass_lt i)).1
  have bm := (S.ht_mark i (S.bound - η - x)).1
  have om := (S.isMark i).3 (S.bound - η - x)
  refine le_trans ?_ (tail_anti (sup_le_sup_right (sheaf_mono (Bdl.sup bm bK) s) _) v _)
  rw [sheaf_sup_indep (On.indep_compl (C.on_K ..) om).symm bm bK, sup_assoc,
    tail_sup (Lies.apart_compl ((Lies _).sup (lies_sheaf (C.on_K ..)) (lies_sheaf o)) (lies_sheaf om)).symm, tail_sheaf, sheafCorank_unit, sat_sheaf bm]
  exact mul_le_mul_of_nonneg_left (le_tail_of_reductionLE bK b (h _ ⟨by linarith [m.1], l⟩) (mul_nonneg m.1 p.le) (by nlinarith)) (sub_nonneg.2 (rk_le_one _))

theorem eventually_reduces (p : 0 < η) : ∃ m ρ : ℝ, m ∈ Icc (0 : ℝ) w ∧ S.top ≤ m * ρ + η ∧ ∀ᶠ ε in 𝓝[>] 0, ∀ α, C.IsPoint ε α → ∀ᶠ t in atTop,
    Reduces D {p | ∃ i z, 0 < S.ψ i z ∧ Real.log p = t - Z.pos z} (m * Real.exp (-ε / 2 + t)) (1 - ρ * (1 - rk (C.K w (Z.shift (Z.real t) α))))
      (sheaf S.sections ⊔ sheaf (C.K w (Z.shift (Z.real t) α))) := by
  have ⟨hB, hw⟩ := And.intro S.bound_pos S.width_pos
  rcases le_or_gt S.top η with l | l
  · exact ⟨0, 0, by simp, by simpa, .of_forall fun _ _ _ => .of_forall fun _ => .zero (by simp)⟩
  obtain ⟨e, e0, le⟩ := exists_pos_mul_lt p (S.bound + ∑ i, mass (S.ψ i))
  have M : 0 < ∑ i, mass (S.ψ i) := pos_of_mul_pos_right (p.trans l) hB.le
  obtain ⟨f, pf, c, m, κ, q, k⟩ := S.profiles.exists_inner e0
  unfold top at *
  refine ⟨(∑ i, mass (S.ψ i) - e) * (2 * S.bound), (S.bound - e) / (2 * S.bound), ⟨by nlinarith, by nlinarith [S.wide]⟩, by
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]; nlinarith, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT q, Ioc_mem_nhdsGT (mul_pos e0 q)] with ε h h' α P
  filter_upwards [C.eventually_reduces pf c m] with t r
  have Pt := P.1.shift (Z.real t)
  rw [Z.pos_real] at Pt
  rw [mul_assoc]
  refine r (by positivity) (fun p u x e => (k u x).imp fun i k => ⟨_, (add_pos x q).trans_le (k 1 (by simpa using q.le)), by simp [e]⟩) fun p good => ?_
  filter_upwards [C.crossing_above good] with v cr u eq x y
  obtain ⟨i, k⟩ := k u x
  convert S.lenTo_le (v := v) (a := f u * Real.exp (-ε / 2 + t) * (Real.log p / p) * D.ord p v) i (Pt.bundle_kernel_jets (Pt.mass_lt (w := w) (mod_cast hw)) ())
    (C.on_K ..) (by nlinarith) e0 fun a ha => ?_ using 1
  · congr 1; ring
  · field_simp
  have a0 := e0.trans_le ha.1
  simp only [← mul_assoc]
  refine cr ((S.profiles.1 i).smul a0.le) (Pt.isOpen ()) (Pt.isShort ()) (S.mass_smul_lt i ha.2) (mul_pos a0 x) fun z n => ⟨(Pt.pos_mem (g := ()) n).1, ?_⟩
  rw [eq, mul_inv_rev, ← mul_assoc, Pi.smul_apply, smul_eq_mul]
  nlinarith [k _ ((P.near n).trans h.2), Pt.thin () z, h'.2, ha.1]

variable {S}

theorem Free.mono (h : S.Free φ) (l : ∀ z, 0 < φ' z → 0 < φ z) : S.Free φ' := fun i z z' p q => h i z z' p (l z' q)

variable [PrimeWeights]

theorem rk_free_of_finite (o : IsOpenProfile φ) (o' : IsOpenProfile φ') (e : C.energy φ ≠ ∞) (e' : C.energy φ' ≠ ∞) (f : S.Free φ) (f' : S.Free φ')
    (l : mass φ ≤ mass φ') (m : mass φ' < w) : rk (S.sections ⊓ C.K w φ') ≤ rk (S.sections ⊓ C.K w φ) := by
  have hw := S.width_pos
  have n : 0 < w := mod_cast hw
  obtain z | μ := (Rules.mass_nonneg o.profile).eq_or_lt
  · rw [eq_of_le_of_rk_le (a := C.K w φ) le_top (by simp [C.rk_K o (l.trans_lt m), ← z])]; gcongr; exact le_top
  suffices ∀ δ ∈ Ioc (0 : ℝ) 1, rk (S.sections ⊓ C.K w φ') ≤ rk (S.sections ⊓ C.K w φ) + 20 * δ by
    simpa using ge_of_tendsto (x := 𝓝[>] 0) (ContinuousAt.continuousWithinAt (by fun_prop)) (eventually_of_mem (Ioc_mem_nhdsGT one_pos) this)
  intro δ hδ
  have ⟨δ0, δ1⟩ := hδ
  have η0 : 0 < δ ^ 2 * w / 2 := by positivity
  obtain ⟨u, l1, l2⟩ := exists_between (max_lt (l.trans_lt m) (sub_lt_self (w : ℝ) η0))
  rw [max_lt_iff] at l1
  have u0 := μ.trans l1.1
  have A := div_pos u0 μ
  have o₁ := o.smul A.le
  have e₁ : C.energy ((u / mass φ) • φ) ≠ ∞ := by rw [C.energy_const_smul o A]; finiteness
  have m₁ : mass ((u / mass φ) • φ) = u := by simp [μ.ne']
  have f₁ : S.Free ((u / mass φ) • φ) := f.mono fun z p => pos_of_mul_pos_right p A.le
  have eφ : (mass φ / u * w / w) • (u / mass φ) • φ = φ := by rw [smul_smul]; convert one_smul ℝ φ; field_simp
  generalize (u / mass φ) • φ = ψ at *
  obtain ⟨d, ρ, hd, loss, E0⟩ := S.eventually_reduces (by positivity : 0 < δ ^ 2 * w)
  obtain ⟨ε, ⟨E0, E1, E2⟩, hε, -, small⟩ := ((E0.and ((C.eventually_vanishes o₁ e₁ (m₁.trans_lt l2) η0).and (C.eventually_vanishes o' e' m η0))).and
    (inter_mem (Ioc_mem_nhdsGT (b := 0) (a := 1 / 4) (by norm_num)) (Ioc_mem_nhdsGT (by positivity : 0 < δ ^ 2 / 3)))).exists
  obtain ⟨α, -, P, -⟩ := C.exists_points hε
  have α0 : 0 < mass α := by simpa using P.1.mass_pos
  set c := 1 * comass ψ + 1 ^ 2 * (C.energy ψ).toReal / w
  have c0 : 0 ≤ c := by have := Rules.comass_nonneg o₁.profile; positivity
  have T := (((Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ (-ε / 2) tendsto_id)).const_mul_atTop hw).atTop_mul_const
    (div_pos α0 hw)).const_mul_atTop (pow_pos δ0 2)
  obtain ⟨t, ⟨E0, E1, E2⟩, T1, T2, T3⟩ := (((E0 α P).and ((E1 α P).and (E2 α P))).and ((T.eventually_ge_atTop c).and
    ((T.eventually_ge_atTop (ht (S.sections ⊓ C.K w φ'))).and ((T.atTop_mul_const (pow_pos δ0 2)).eventually_ge_atTop (ht S.sections + c))))).exists
  dsimp only [Function.comp_apply, id] at T1 T2 T3
  set H := δ ^ 2 * (w * Real.exp (-ε / 2 + t) * (mass α / w))
  let M := {p : Nat.Primes | ∃ i z, 0 < S.ψ i z ∧ Real.log p = t - Z.pos z}
  have free {φ} (f : S.Free φ) : {p : Nat.Primes | ∃ z, 0 < φ z ∧ Real.log p = t - Z.pos z} ⊆ Mᶜ :=
    fun p ⟨z, a, b⟩ ⟨i, y, c, d⟩ => f i y z c a (by linarith)
  have mem {τ} (h : τ ∈ Icc (0 : ℝ) w) : τ / w ∈ Icc 0 1 := ⟨div_nonneg h.1 hw.le, (div_le_one hw).2 h.2⟩
  have K {τ} (h : τ ∈ Icc (0 : ℝ) w) := C.K_smul (w := w) o₁ e₁ (mem h) (by linarith)
  have bS := S.isSections.bdl
  have lad : Ladder D Mᶜ (fun _ : Unit => C.K w (Z.shift (Z.real t) α)) S.sections (fun τ => C.K w ((τ / w) • ψ))
      (fun τ => trim H (S.sections ⊓ C.K w ((τ / w) • ψ))) w (Real.exp (-ε / 2 + t)) (mass α / w) (δ ^ 2) 0 w := by
    refine ⟨by simpa [Z.pos_real] using ((P.1.shift (Z.real t)).jets n).mono (η := δ ^ 2) (by linarith) (by nlinarith), hw, by simp,
      fun a ha b hb l => C.K_anti (o₁.smul (mem ha).1) (o₁.smul (mem hb).1) (by rw [Rules.mass_smul]; nlinarith [(mem hb).2])
        (smul_le_smul_of_nonneg_right (by gcongr) o₁.1), fun τ h => (K h).2.1.trans T1, fun τ h => ?_,
      fun τ h _ => (E1 _ (mem h)).mono (free f₁) ?_, fun τ h => trim_le (Bdl.inf bS (K h).1) _, fun τ h => trimmed_trim (Bdl.inf bS (K h).1) _, fun τ h => ?_⟩
    · rw [(K h).2.2, m₁]; field_simp; nlinarith [h.1]
    · gcongr ?_ * _; rw [m₁]; nlinarith [(mem h).1, (mem h).2, div_mul_cancel₀ τ hw.ne']
    · refine le_of_mul_le_mul_left ?_ (by positivity : 0 < H)
      linarith [rk_sub_trim_le (Bdl.inf bS (K h).1) H, ht_inf_le bS (K h).1, show _ ≤ c from (K h).2.1]
  have r : mass φ / u ≤ 1 := (div_le_one u0).2 l1.1.le
  have hτ : mass φ / u * w ∈ Icc (0 : ℝ) w := ⟨by positivity, mul_le_of_le_one_left hw.le r⟩
  refine (lad.optimal (M := M) bS disjoint_compl_left (by simpa using hd) (fun _ => E0) (by linarith [S.isSections.le_rk]) hδ le_rfl hτ inf_le_left
    (fun _ => ?_) T2).trans (add_le_add_left (rk_mono ((trim_le (Bdl.inf bS (K hτ).1) H).trans_eq (by rw [eφ]))) _)
  have z := E2 1 (by simp)
  rw [one_smul] at z
  refine (z.of_le (Bdl.inf bS z.1) inf_le_right).mono (free f') ?_
  gcongr ?_ * _; nlinarith [div_mul_cancel₀ (mass φ) u0.ne']

theorem rk_free (o : IsOpenProfile φ) (o' : IsOpenProfile φ') (f : S.Free φ) (f' : S.Free φ') (l : mass φ ≤ mass φ') (m : mass φ' < w) :
    rk (S.sections ⊓ C.K w φ') ≤ rk (S.sections ⊓ C.K w φ) := by
  have hw := S.width_pos
  refine le_of_forall_pos_le_add fun η p => ?_
  obtain ⟨ψ, a, e, k⟩ := C.exists_within o (mul_pos p hw)
  obtain ⟨ψ', a', e', k'⟩ := C.exists_within o' (mul_pos p hw)
  obtain ⟨t, t1, et⟩ := intermediate_value_Icc zero_le_one (f := (· * mass ψ)) (by fun_prop) (a := 0)
    (show min (mass ψ) (mass ψ') ∈ _ by simp [Rules.mass_nonneg, a.1, a'.1])
  have o₁ := a.isOpen.smul t1.1
  have le : t • ψ ≤ φ := fun z => (mul_le_of_le_one_left (a.1.1 z) t1.2).trans (a.le o z)
  replace et : mass (t • ψ) = _ := Rules.mass_smul.trans et
  have m' := (Rules.mass_mono a'.1 o'.profile (a'.le o')).trans_lt m
  have h1 := rk_free_of_finite (S := S) o₁ a'.isOpen ((C.bdl_K o₁ (et.trans_lt (min_lt_of_right_lt m'))).1
    (C.K_smul a.isOpen e t1 (by linarith [Rules.mass_mono a.1 o.profile (a.le o)])).1) e' (f.mono fun z p => p.trans_le (le z))
    (f'.mono fun z p => p.trans_le (a'.le o' z)) (et.trans_le (min_le_right ..)) m'
  have h2 := (le_abs_self _).trans ((abs_rk_sub_le ..).trans (dist_inf_inf S.sections (C.K w (t • ψ)) S.sections (C.K w φ)))
  rw [dist_self, dist_comm, C.dist_K_of_le o₁ o (l.trans_lt m) le, et] at h2
  have h3 : (mass φ - min (mass ψ) (mass ψ')) / w ≤ η := by rw [div_le_iff₀ hw, sub_le_comm]; exact le_min k.le (by linarith)
  linarith [rk_mono (inf_le_inf_left S.sections (C.K_anti a'.isOpen o' m (a'.le o')))]

end Background
end GaussianFoundations.Motives
