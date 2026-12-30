import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Product
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SectionRatio

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open Set hiding mul_union
open Submodule (span subset_span)
open scoped Pointwise

variable {K F Φ I ι : Type} [OpField K] [OpField F] [OpField Φ] [Consts K F] [Consts K Φ] [Fintype ι] {d : ℕ} {Λ ε : ℝ}

theorem excess_halves {A B : Set F} {s : F} {S} (a : A.Finite) (b : B.Finite) (h : Lies Sᶜ s) (k : ∀ x ∈ A ∪ B, Lies S x) :
    excess K Λ ({s} * A) B = excess K Λ (tens {s} A) (od '' B) := by
  obtain ⟨g, p, q⟩ := exists_halves (countable_singleton s) (a.union b).countable 1 (by simpa using h) k
  rw [← excess_copy g, tens, image_singleton, ← p s rfl, one_smul, ← image_congr fun x m => q x (.inl m), ← image_congr fun x m => q x (.inr m)]
  simp only [singleton_mul, image_image, smul_mul']

theorem Graded.exists_common [Countable I] (X : Graded K F I) {𝓐 : Set F} (copy : ∀ g : 𝔖, ∀ a ∈ 𝓐, g • a ∈ 𝓐) {w : ℝ}
    (h : ∀ j, ∃ τ ∈ X.sec w, IsUnit τ ∧ ∃ a ∈ 𝓐, ∃ σ ∈ X.sec w, ∀ᶠ q in X.l, ‖X.u j q * τ q - a * σ q‖ ≤ ε) (J : Finset X.ι) :
    ∃ τ ∈ X.sec (J.card * w), IsUnit τ ∧ ∀ j ∈ J, ∃ a ∈ 𝓐, ∃ σ ∈ X.sec (J.card * w), ∀ᶠ q in X.l, ‖X.u j q * τ q - a * σ q‖ ≤ ε := by
  induction J using Finset.cons_induction with
  | empty => exact ⟨1, by simpa using X.one_mem, isUnit_one, by simp⟩
  | cons j J _ ih =>
    obtain ⟨T, mT, uT, ih⟩ := ih
    obtain ⟨τ, mτ, uτ, a, ma, σ, mσ, near⟩ := h j
    obtain ⟨g, ap⟩ := exists_apart_copy τ T
    rw [Finset.card_cons, Nat.cast_succ, add_mul, one_mul]
    refine ⟨T * g • τ, X.mul_mem mT (X.copy_mem g mτ), uT.mul (uτ.map (MulDistribMulAction.toMonoidHom _ g)), (Finset.forall_mem_cons ..).2
      ⟨⟨_, copy g a ma, g • σ * T, add_comm w _ ▸ X.mul_mem (X.copy_mem g mσ) mT, near.mono fun q l => ?_⟩, fun i m => ?_⟩⟩
    · refine le_trans (le_of_eq ?_) ((rank_mul_le_left (g • (X.u j q * τ q - a * σ q)) (T q)).trans (by generalize X.u j q * τ q - a * σ q = x at l; simpa))
      rw [smul_sub, smul_mul', smul_mul', show g • X.u j q = _ from congrFun (X.fixed j g) q, sub_mul, mul_assoc, mul_assoc]
      exact congrArg (‖_ * · - _‖) ((ap.apply q).symm.apply q).commute.eq
    obtain ⟨a, ma, σ, mσ, near⟩ := ih i m
    exact ⟨a, ma, _, X.mul_mem mσ (X.copy_mem g mτ), near.mono fun q l => by simpa only [Pi.mul_apply, sub_mul, mul_assoc] using (rank_mul_le_left _ ((g • τ) q)).trans l⟩

local notation "δ" => UltraPower.diag late

structure Origin (X : Tower K F late Unit d) where
  Θ : AddChar ℚ F
  scalar (a) : IsScalar (Θ a)
  mem {a} : 0 ≤ a → Θ a ∈ X.scalars fun _ => a

variable {X : Tower K F late Unit d} [NeZero d]

theorem tendsto_unit [Serves K F] (X : Tower K F late Unit d) : Tendsto (fun i => (X.κ i : ℝ)) late atTop := by
  refine (atTop_basis' 1).tendsto_right_iff.2 fun b b1 => ?_
  have b0 : 0 < b⁻¹ := by positivity
  obtain ⟨t, t0, lt⟩ := (ContinuousAt.eventually_lt (x₀ := 0) (f := fun t : ℚ => X.v * (t : ℝ) ^ d / b⁻¹) (g := fun _ => 1 / 2)
    (((Rat.continuous_coe_real.pow d).const_mul _).div_const _).continuousAt (by fun_prop) (by simp [NeZero.ne])).exists_gt
  have s := X.stable (t := fun _ => t) fun _ => t0
  rw [monomial, Fintype.prod_unique] at s
  filter_upwards [(s _ b0).eventually_lt_const (min_lt_of_right_lt lt), stable_lower s (mul_pos X.v_pos (by positivity)) le_rfl (by norm_num : (3 / 4 : ℝ) < 1)] with i hi lo
  refine mem_Ici.2 <| le_of_not_ge fun l => ?_
  obtain ⟨y, r, r0, h, small⟩ := exists_of_excess_lt ((excess_mono (mul_inv_le_one_of_le₀ l (by positivity)) subset_rfl subset_rfl).trans_lt hi)
  obtain ⟨z, m, dvd⟩ := exists_sample K (X.finite (fun _ => t) i)
  rw [Submodule.span_empty, bot_sup_eq] at h
  obtain ⟨a, na, w, e⟩ := exists_of_Rk_lt (r := r + 1 / 4) (((Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 m)).trans h).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  have := (lo.trans (excess_le_norm fun s m => Submodule.mem_sup_right (dvd s m))).trans (norm_le_norm_sub_add z (MulOpposite.op a • z))
  grw [e, smul_eq, rank_mul_le_left y, rank_mul_le_right, OpHom.rank_map, MulOpposite.unop_op] at this; linarith

theorem diag_mem {a : ℚ} {c} (h : c ∈ X.scalars fun _ => a) : δ c ∈ X.𝒜 fun _ => a :=
  X.scalar_mem (c := fun _ => c) (a := real fun _ => a) (.of_forall fun _ => by rwa [approx_rat])

theorem inside_of_le {s : ℕ → F} {s' : ι → F} {t t' : ℕ} (h : X.im (.mk late s) (fun _ => t) ≤ ⨆ j, X.im (δ (s' j)) fun _ => t') :
    Inside K iteratedPairUltrafilter (X.κ ·.2) (fun q : ℕ × ℕ => tens {s q.1} (X.pad (fun _ => t) q.2)) fun q => ⋃ j, tens {s' j} (X.pad (fun _ => t') q.2) := fun Λ z ε p => by
  have e (t n : ℕ) : approx (fun _ : Unit => (t : ℝ)) n = fun _ => (t : ℚ) := (congrArg (approx · n) (funext fun _ => (Rat.cast_natCast t).symm)).trans (approx_rat _ n)
  have := (X.Rk_le_iff (s := fun _ : Unit => s) (s' := fun j _ => s' j) (t := fun _ _ => t) (t' := fun _ _ => t') le_rfl).1
    (by rw [Tower.image_unit]; exact (Rk.mono_left h).trans (by simp [Tower.image]))
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt p (Λ⁻¹ + 1)
  refine eventually_pair_iff_eventually_eventually.2 ((this η η0).mono fun n k => k.mono fun i ⟨_, y, l, k⟩ => ?_)
  simp only [Tower.row, e, iUnion_const] at k
  exact (excess_le (r := Λ⁻¹ * η) (y := y) (by positivity) (k.trans_eq (by congr 1; field_simp; ring))).trans (by linarith)

namespace Origin
variable (O : Origin X)

def sec (a : ℚ) : AddSubgroup (UltraPower F late) := (X.𝒜 fun _ => a).comap (.mulLeft (δ (O.Θ a)))

structure Generates (u : ι → F) : Prop where
  scalar (j) : IsScalar (u j)
  mem (j) : O.Θ 1 * u j ∈ X.scalars fun _ => 1
  le {m : ℕ} : 0 < m → X.im (δ (O.Θ (-(8 * m : ℕ)))) (fun _ => (8 * m : ℕ)) ≤ ⨆ j, X.im (δ (u j ^ (8 * m) * O.Θ (-m))) fun _ => m

variable {O} {a b : ℚ} {s t : UltraPower F late} {u : ι → F}

omit [NeZero d] in
theorem comm (a) (s : UltraPower F late) : Commute (δ (O.Θ a)) s := ((O.scalar a).map δ).commute s

theorem mul_mem (h : s ∈ O.sec a) (k : t ∈ O.sec b) : s * t ∈ O.sec (a + b) := by
  show δ (O.Θ (a + b)) * (s * t) ∈ X.𝒜 _
  rw [AddChar.map_add_eq_mul, map_mul, (comm b s).mul_mul_mul_comm, Rat.cast_add]; exact X.mul_mem h k

theorem const_mem (z : 0 ≤ a) (c : UltraPower K late) : emb _ (UltraPower F late) c ∈ O.sec a := by
  have := X.mul_mem (diag_mem (O.mem z)) (X.const_mem c)
  rwa [add_zero] at this

theorem mono (h : s ∈ O.sec a) (l : a ≤ b) : s ∈ O.sec b := by simpa using mul_mem h (const_mem (sub_nonneg.2 l) 1)

theorem div_mem (h : s ∈ X.𝒜 fun _ => a) : δ (O.Θ (-a)) * s ∈ O.sec a := by
  show δ (O.Θ a) * _ ∈ X.𝒜 _
  rw [← mul_assoc, ← map_mul, ← AddChar.map_add_eq_mul]; simpa

variable [Serves K F]

theorem copy_mem (g : 𝔖) (h : s ∈ O.sec a) : g • s ∈ O.sec a := by
  obtain ⟨_, ⟨c, rfl⟩, -, e⟩ := Serves.out (K := UltraPower K late) g ∅ (fun _ => s) countable_empty nofun
  have := mul_mem (mul_mem (const_mem le_rfl c.1) h) (const_mem le_rfl c⁻¹.1)
  rw [show emb _ _ c.1 * s = g • s * emb _ _ c.1 from e 0, mul_assoc, ← map_mul] at this; simpa using this

@[reducible] def Generates.graded (h : O.Generates u) : Graded K F (ℕ × ℕ) :=
  have fin (t : ℕ) (q : ℕ × ℕ) : (tens {O.Θ (-t)} (X.pad (fun _ => t) q.2)).Finite := finite_tens (finite_singleton _) (X.finite ..)
  have ex := exists_stays (fun p : ℕ × ℕ × ℕ => fin p.1 p.2) countable_empty
  { l := iteratedPairUltrafilter, κ q := X.κ q.2, Γ t q := tens {O.Θ (-t)} (X.pad (fun _ => t) q.2), finite := fin, sites := ex.choose, countable := ex.choose_spec.2.1
    stays t q := ex.choose_spec.2.2 (t, q)
    sec a := {f | ∃ (b : ℚ) (s : ℕ → F), b ≤ a ∧ UltraPower.mk late s ∈ O.sec b ∧ (s ·.1) = f}
    mono := fun _ _ l _ ⟨b, s, k, m⟩ => ⟨b, s, k.trans l, m⟩
    one_mem := ⟨0, 1, by simp, by simpa using const_mem (O := O) le_rfl 1, rfl⟩
    mul_mem := by rintro _ _ _ _ ⟨a, s, l, m, rfl⟩ ⟨b, t, k, n, rfl⟩; exact ⟨a + b, s * t, by push_cast; linarith, map_mul (UltraPower.mk late) s t ▸ mul_mem m n, rfl⟩
    copy_mem := by rintro g _ _ ⟨a, s, l, m, rfl⟩; exact ⟨a, (g • s ·), l, UltraPower.smul_mk late g s ▸ copy_mem g m, rfl⟩
    smul := by
      rintro a t _ - ⟨b, s, l, m, rfl⟩ off Λ z ε p
      refine (inside_of_le (X := X) (s := s * fun _ => O.Θ (-t)) (t := t) (s' := fun _ : Unit => O.Θ (-(a + t : ℕ))) (t' := a + t) ?_ Λ z ε p).mono fun q k => le_of_eq_of_le ?_ k
      · rintro _ ⟨ξ, i, rfl⟩
        refine Submodule.mem_iSup_of_mem () ⟨(δ (O.Θ a) * .mk late s) • ξ, by simpa [Pi.add_def] using mono m (b := a) (mod_cast l) _ ξ i, (smul_smul ..).trans (congrArg (· • ξ) ?_)⟩
        rw [← mul_assoc, ← map_mul, ← AddChar.map_add_eq_mul, (comm ..).eq]; simp
      have odd : ∀ x ∈ tens {O.Θ (-t)} (X.pad (fun _ => t) q.2) ∪ tens {O.Θ (-(a + t : ℕ))} (X.pad (fun _ => (a + t : ℕ)) q.2), Lies (GaussianFoundations.TestsBoundedBy.odd '' univ) x := by
        rintro _ (m | m) <;> obtain ⟨_, rfl, x, -, rfl⟩ := mem_tens.1 m <;> rw [(O.scalar _).ev_eq] <;> exact lies_mul (.of_fixed (O.scalar _).fixed) (lies_move _ (Nominal.lies _))
      refine (excess_halves (fin t q) (fin _ q) (off.apply q) fun x m => m.elim (ex.choose_spec.2.2 (_, q) x) (ex.choose_spec.2.2 (_, q) x)).trans ?_
      rw [← excess_tens_ev (finite_singleton _), image_singleton, ← excess_halves (s := ev (s q.1)) (fin t q) (fin _ q) ((lies_move _ (Nominal.lies _)).mono ?_) odd]
      · simp only [iUnion_const, tens, image_singleton, Pi.mul_apply, map_mul, ← mul_assoc, singleton_mul_singleton]
      · rintro _ ⟨_, -, rfl⟩; simp [GaussianFoundations.TestsBoundedBy.even, GaussianFoundations.TestsBoundedBy.odd]
    ι := ι, u j _ := u j, u_mem j := ⟨1, fun _ => u j, by simp, by simpa [Origin.sec] using diag_mem (h.mem j), rfl⟩, fixed j g := funext fun _ => (h.scalar j).fixed g
    generate {m} p := by
      simpa only [tens, only, image_singleton, Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, (h.scalar _).ev_eq, ← mul_assoc, singleton_mul_singleton]
        using inside_of_le (s := fun _ => O.Θ (-(8 * m : ℕ))) (h.le p) }

theorem Generates.exists_near (h : O.Generates u) {𝓐 : Set F} (copy : ∀ g : 𝔖, ∀ a ∈ 𝓐, g • a ∈ 𝓐)
    (ratio : ∀ j, ∀ w > (0 : ℚ), ∀ ε > 0, ∃ b, IsUnit b ∧ u j * b ∈ 𝓐 ∧ X.IsRatio (fun _ => w) ε b) (p : 0 < ε) :
    ∃ τ ∈ h.graded.sec (1 / 8), IsUnit τ ∧ ∀ j, ∃ a ∈ 𝓐, ∃ σ ∈ h.graded.sec (1 / 8), ∀ᶠ q in iteratedPairUltrafilter, ‖u j * τ q - a * σ q‖ ≤ ε := by
  obtain ⟨w, w0, lt⟩ := exists_pos_mul_lt (by norm_num : (0 : ℚ) < 1 / 8) (Fintype.card ι)
  have le : Fintype.card ι * (w : ℝ) ≤ 1 / 8 := by simpa using Rat.cast_le (K := ℝ).2 lt.le
  suffices _ from (h.graded.exists_common (w := w) (ε := ε) copy this .univ).imp fun τ ⟨m, i, k⟩ =>
    ⟨h.graded.mono le m, i, fun j => let ⟨a, i, σ, m, l⟩ := k j (Finset.mem_univ _); ⟨a, i, σ, h.graded.mono le m, l⟩⟩
  intro j
  obtain ⟨b, ub, mb, s, ms, q, mq, us, near⟩ := ratio j w w0 (ε / 3) (by positivity)
  obtain ⟨g, (eg : od s = _)⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.odd s
  obtain ⟨g', (eg' : ev (u j * b) = _)⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even (u j * b)
  obtain ⟨τ, eτ⟩ := UltraPower.mk_surjective late (δ (O.Θ (-w)) * q)
  obtain ⟨σ, eσ⟩ := UltraPower.mk_surjective late (δ (O.Θ (-w)) * od s)
  choose c nc unit using fun n => exists_isUnit_add K (τ n)
  have one := UltraPower.tendsto_rank late ((fun _ => ev b) * σ)
  have two := UltraPower.tendsto_rank late ((fun _ => ev b) * σ - τ)
  rw [map_mul, UltraPower.mk_const, eσ, isUnit_iff_rank.1 (((ub.map ev).map δ).mul (((O.scalar _).isUnit.map δ).mul (us.map od)))] at one
  rw [map_sub, map_mul, UltraPower.mk_const, eσ, eτ, ← (comm ..).left_comm, ← mul_sub, map_ev] at two
  refine ⟨fun q => τ q.1 + emb K F (c q.1), ⟨w, τ + fun n => emb K F (c n), le_rfl, ?_, rfl⟩, Pi.isUnit_iff.2 fun _ => unit _, ev (u j * b), eg' ▸ copy g' _ mb, (σ ·.1), ⟨w, σ, le_rfl, ?_, rfl⟩, ?_⟩
  · rw [map_add, eτ, ← emb_mk]; exact add_mem (div_mem mq) (const_mem w0.le _)
  · rw [eσ, eg, ← ((O.scalar _).map δ).fixed g, ← smul_mul']; exact copy_mem g (div_mem ms)
  refine (tendsto_fst_pairFilter.eventually ((one.eventually_const_lt (by linarith : 1 - ε / 5 < 1)).and
    (two.eventually_lt_const (u := 2 * ε / 5) ((rank_mul_le_right ..).trans_lt (by linarith))))).mono fun q ⟨x, y⟩ => ?_
  dsimp only [Pi.mul_apply, Pi.sub_apply] at x y ⊢
  grw [map_mul, (h.scalar j).ev_eq, mul_assoc, ← mul_sub, rank_mul_le_right, add_sub_right_comm, norm_add_le, norm_sub_rev]
  linarith [nc q.1, OpHom.rank_map (emb K F) (c q.1), norm_le_norm_sub_add (ev b * σ q.1) (τ q.1)]

variable (X) in
def _root_.FormsAsCovers.Blur.Dense.Valuations.IsThick (𝓥 : Valuations K F Φ) : Prop := ∀ t > 0, ∃ γ > 0, ∃ μ > 0, ∀ t' > (0 : ℚ), ∀ᶠ i in late, ∀ Z w, Z.Finite → 𝓥.Vanishes γ Z → ‖w‖ ≤ γ →
  .ofReal (μ * t' ^ d * X.κ i ^ 2) ≤ Rk (span Kᵐᵒᵖ (tens (𝓥.y '' X.pad (fun _ => t) i) (𝓥.x '' X.pad (fun _ => t') i))) (span Kᵐᵒᵖ Z ⊔ ideal K w)

theorem Generates.isThick [Serves K Φ] (h : O.Generates u) {𝓥 : Valuations K F Φ} (𝒯 : h.graded.Tame 𝓥.contacts)
    (pairs : HasPairs h.graded 𝓥.contacts) : 𝓥.IsThick X := by
  have top := tendsto_unit X
  obtain ⟨m, m0, γ, γ0, μ, μ0, key⟩ := positive_rank (top.comp tendsto_snd_pairFilter) 𝒯 pairs
  intro t t0
  have pt : Pos fun _ : Unit => t := fun _ => t0
  have pm : Pos fun _ : Unit => (m : ℚ) := fun _ => Nat.cast_pos.2 m0
  obtain ⟨A, A0, sA⟩ : ∃ A > 0, IsStable K late X.κ (X.pad fun _ => t) A := ⟨_, mul_pos X.v_pos (pt.monomial d), X.stable pt⟩
  obtain ⟨V, V0, sV⟩ : ∃ V > 0, ∀ᶠ i in late, excess K (X.κ i * (V + 1)) (X.pad ((fun _ => t) + fun _ => (m : ℚ)) i) ∅ < γ / 2 :=
    ((eventually_gt_atTop 0).and (((tendsto_atTop_add_const_right _ 1 tendsto_id).const_div_atTop _).eventually_lt_const (half_pos γ0))).exists.imp fun V k =>
      ⟨k.1, (X.stable (pt.add pm) _ (add_pos k.1 one_pos)).eventually_lt_const (min_lt_of_right_lt k.2)⟩
  have v0 := X.v_pos
  obtain ⟨c, c0, eq⟩ : ∃ c > 0, ∀ κ : ℝ, μ * (κ * A) / (V + 1) = 2 * (κ * c) := ⟨μ * A / (V + 1) / 2, by positivity, fun _ => by ring⟩
  refine ⟨γ / 6, by positivity, c * X.v * (γ / 6), by positivity, fun t' z => ?_⟩
  have pos : 0 < X.v * (t' : ℝ) ^ d := by positivity
  filter_upwards [stable_lower sA A0 le_rfl (sub_lt_self 1 (half_pos γ0)), X.mul pt pm (half_pos γ0), (top.atTop_mul_const c0).eventually_ge_atTop 1,
    stable_lower (X.stable (t := fun _ => t') fun _ => z) pos (by simp [monomial]) (by linarith : 1 - γ / 6 < 1)] with n many mul big many' Z w fin thin nw
  have κ0 : (0 : ℝ) < X.κ n := Nat.cast_pos.2 (X.κ_pos n)
  by_contra! lt
  obtain ⟨e, r, card, holds⟩ := 𝓥.exists_equation (k := ⌈X.κ n * c⌉₊) (X.finite ..) (X.finite ..) fin (mul_pos κ0 pos) (by positivity) many' thin nw <| lt.trans_le <| by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (Nat.le_ceil (X.κ n * c)) (by positivity)))
  have := key e (by convert holds; ring) _ (mul_pos κ0 A0) (V + 1) (by positivity) (by rwa [r, ← image_empty ev, excess_ev (X.finite ..) finite_empty]) <|
    tendsto_snd_pairFilter.eventually (mul.and sV) |>.mono fun q k => by
      obtain ⟨g, a⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even (X.finite (fun _ => t) n).countable
      obtain ⟨g', b⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (X.finite (fun _ => m) q.2).countable
      have comm {Λ} (A B : Set F) : excess K Λ (tens A B) ∅ = excess K Λ (tens B A) ∅ := by simpa using excess_comm (K := K) (Λ := Λ) A B ∅ ∅
      rw [r, show h.graded.Γ m q = (O.Θ (-m) * ·) '' (od '' X.pad (fun _ => m) q.2) by simp only [tens, image_singleton, (O.scalar _).ev_eq, singleton_mul],
        (O.scalar _).tens_right, ← image_empty (O.Θ (-m) * ·), (O.scalar _).excess_eq, image_congr (f := ev) a, image_congr (f := od) b,
        excess_copy_tens (X.finite ..).countable ((X.finite ..).image _).countable, comm, excess_copy_tens (X.finite ..).countable (X.finite ..).countable, comm]
      refine (excess_triangle ..).trans_lt ((add_lt_add_of_le_of_lt ((excess_mono (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) subset_rfl subset_rfl).trans k.1) ?_).trans_eq (add_halves γ))
      rw [← image_empty od, excess_image_oddEmbedding (X.finite ..) finite_empty]; exact k.2
  rw [eq] at this
  linarith [Nat.cast_le (α := ℝ).2 card, Nat.ceil_lt_add_one (mul_pos κ0 c0).le]

end Origin
end FormsAsCovers.Blur.Dense
