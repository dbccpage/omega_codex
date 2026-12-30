import Gln.GaussianModel.LanglandsGroup.LowPoint.Basic
import Gln.GaussianModel.LanglandsGroup.Lattice.Basic
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

namespace LanglandsGroupTheory.Low
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Integers Lin.Sub Maass Filter Topology MeasureTheory

variable {L : Lin} {Z : Flow} {ι : Type} [Finite ι] {β χ ψ : Z → ℝ} {ε η : ℝ}

noncomputable def triples (R : L.Sub (Unit ⊕ ι)) (N K : L.Sub Unit) : L.Sub ((Unit ⊕ ι) ⊕ ι) :=
  R.prod (N.pow ι) ⊓ (K.pow ι).comap (Mat.snd.comp .fst - .snd)

theorem mem_triples {R : L.Sub (Unit ⊕ ι)} {N K x} : x ∈ triples R N K ↔
    ((fun i => x (.inl i)) ∈ R ∧ ∀ i, (fun _ => x (.inr i)) ∈ N) ∧ ∀ i, (fun _ => x (.inl (.inr i)) - x (.inr i)) ∈ K := by simp [triples]

variable [World L]

theorem nearIdeal_triples {R : L.Sub (Unit ⊕ ι)} {A N K : L.Sub Unit} {V V' : L.Div} (r : Neutral R) (iso : GraphIso R ⊥ ⊤ ⊥ (A.pow ι)) (n : Neutral N)
    (k : Bdl K) (le : A ≤ N ⊔ K) (p : 0 ≤ V) (l : V ≤ V') (zero : excessLength V N K = 0) (inj : excessLength V A K = ddeg V * rk A) (d : ddeg V' - ddeg V ≤ ε)
    (h : Nat.card ι * ht K ≤ ddeg V' + ε) : NearIdeal V' ε (Mat.fst.comp .fst) (triples R N K) := by
  have nn : Neutral (R.prod (N.pow ι)) := by in_class
  have kk : Bdl ((K.pow ι).comap (Mat.snd.comp (.fst : Mat ((Unit ⊕ ι) ⊕ ι) _) - .snd)) := by in_class
  have b : Bdl (triples R N K) := Bdl.inf nn.1 kk
  have onto : (triples R N K).map (Mat.fst.comp .fst) = ⊤ := top_unique fun x _ => by
    obtain ⟨y, m, rfl⟩ := mem_map.1 (iso.source.ge (mem_top (x := x)))
    choose a ha c hc e using fun i => mem_sup.1 (le (mem_pow.1 (iso.target.le (mem_map.2 ⟨y, m, rfl⟩)) i))
    refine mem_map.2 ⟨Sum.elim y (a · ()), mem_triples.2 ⟨⟨m, ha⟩, fun i => ?_⟩, by simp⟩
    convert hc i using 2
    simpa [sub_eq_iff_eq_add'] using (congrFun (e i) ()).symm
  have short : lenAt V (Mat.fst.comp .fst) (triples R N K) = 0 := by
    rw [← mul_rk_map_red p, mul_eq_zero, or_iff_not_imp_left, rk_eq_zero, eq_bot_iff, map_le_iff]
    intro z x m
    rw [excessLength_eq_red p, mul_eq_zero, or_iff_right z, excess_eq_zero₂] at zero
    rw [excessLength_eq_red p, mul_right_inj' z, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, sub_eq_self, rk_eq_zero] at inj
    have : red V (triples R N K) ≤ triples (red V R) (red V N) (red V K) := (Reduction.inf_comap_le _).trans (by simp [triples])
    obtain ⟨⟨m, a⟩, c⟩ := mem_triples.1 (this m)
    have target : (red V R).map .snd ≤ (red V A).pow ι := by rw [← red_map _ r, iso.target, Lax.map_pow]
    have kernel : (red V R).comap .inl = ⊥ := by rw [← red_comap _ r, iso.kernel, Lax.map_bot]
    have e i : x (.inl (.inr i)) = 0 := congrFun (mem_bot.1 (inj.le (mem_inf (x := fun _ => x (.inl (.inr i))) |>.2
      ⟨by simpa using mem_pow.1 (target (mem_map.2 ⟨_, m, rfl⟩)) i, by simpa [Pi.add_def] using add_mem (c i) (zero (a i))⟩))) ()
    refine mem_comap.2 (kernel.le (mem_comap.2 ?_))
    convert m using 1
    ext (i | i) <;> simp [e]
  refine ⟨b, by simpa [onto] using (sub_nonneg.2 (divisor_degree_mono l)).trans d, ?_, ?_⟩
  · have := lenAt_sub_le (Mat.fst.comp .fst) (triples R N K) p l
    simp only [short, onto, rk_top, Nat.card_unique, Nat.cast_one] at this; linarith
  · have : ht (triples R N K) ≤ _ := ht_inf_le nn.1 kk
    grw [nn.2, ht_comap_le _ (Bdl.pow k), ht_pow k] at this
    linarith [Degrees.ht_nonneg (show Bdl (triples R N K ⊓ ker (Mat.fst.comp .fst)) by in_class)]

theorem exists_margin (𝓔 : Zeros.Energy Z) (h : IsBump ψ) (p : 0 < η) : ∃ (β χ : Z → ℝ) (m : ℕ), IsBump β ∧ 𝓔.Fin β ∧ IsBump χ ∧ χ ≤ ψ ∧
    Composes β χ ψ ∧ m * mass β = 1 ∧ mass ψ - mass χ ≤ η ∧ m * (mass ψ * comass β + 𝓔.E β) ≤ mass ψ + η := by
  let χ (a : ℝ) z := max (ψ z - a) 0
  have le {a} (q : 0 < a) : χ a ≤ ψ := fun z => max_le (by linarith) (h.nonneg z)
  have bump {a} (q : 0 < a) : IsBump (χ a) := ⟨fun _ => le_max_right .., by have := h.continuous; fun_prop,
    h.compact.mono fun z n e => n (by simp [χ, e, q.le])⟩
  have T : Tendsto (fun a => mass (χ a)) (𝓝[>] 0) (𝓝 (mass ψ)) := by
    refine tendsto_integral_filter_of_dominated_convergence ψ (eventually_mem_nhdsWithin.mono fun _ q => (bump q).continuous.aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun a q => .of_forall fun z => (abs_of_nonneg ((bump q).nonneg z)).trans_le (le q z)) h.profile.integrable
      (.of_forall fun z => (Continuous.tendsto' (by fun_prop) _ _ (by simpa [χ] using h.nonneg z)).mono_left nhdsWithin_le_nhds)
  obtain ⟨a, near, q : 0 < a⟩ := ((T.eventually_const_le (sub_lt_self _ p)).and eventually_mem_nhdsWithin).exists
  obtain ⟨δ, d, uniform⟩ := Metric.uniformContinuous_iff.1 (h.compact.uniformContinuous_of_continuous h.continuous) (a / 3) (by positivity)
  obtain ⟨B, bound⟩ := (bump q).compact.exists_bound_of_continuous (bump q).continuous
  have small : ∀ᶠ σ : Z in 𝓝 1, dist σ 1 < δ ∧ B * |Z.exp σ⁻¹ - 1| < a / 3 ∧ mass ψ * Z.exp σ < mass ψ + η / 2 := by
    refine .and ?_ (.and ?_ ?_) <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  obtain ⟨A, fin, co, one, supp⟩ := 𝓔.bump small
  have b : IsBump A := ⟨(𝓔.profile fin).nonneg, co, (𝓔.profile fin).compact⟩
  have pos : 0 < mass A := co.integral_pos_of_hasCompactSupport_nonneg_nonzero b.compact b.nonneg one.ne'
  obtain ⟨C, high⟩ := b.compact.exists_bound_of_continuous co
  obtain ⟨m, m0, thin, cheap⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat (C / mass A)).eventually_le_const
    (show 0 < a / 3 by positivity)).and ((tendsto_const_div_atTop_nhds_zero_nat (𝓔.E A / mass A ^ 2)).eventually_le_const (half_pos p)))).exists
  have t : 0 < (m * mass A)⁻¹ := by positivity
  refine ⟨(m * mass A)⁻¹ • A, χ a, m, b.smul t.le, (𝓔.smul fin t.le).1, bump q, le q, fun σ τ s x => ?_, by rw [mass_smul]; field_simp, by linarith, ?_⟩
  · obtain ⟨u, v, -⟩ := supp (subset_tsupport _ (right_ne_zero_of_mul s.ne'))
    have e : χ a τ = ψ τ - a := max_eq_left (by simpa [χ] using x : 0 < ψ τ - a).le
    have h1 := (abs_lt.1 (@uniform (σ * τ) (1 * τ) (by rwa [dist_mul_right]))).1
    have h2 : χ a τ * (Z.exp σ⁻¹ - 1) ≤ B * |Z.exp σ⁻¹ - 1| := (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact bound τ)
    have h3 : (m * mass A)⁻¹ * A σ ≤ C / mass A / m := by grw [le_of_abs_le (high σ)]; apply le_of_eq; field_simp
    rw [one_mul] at h1; rw [Z.exp_inv] at h2 v
    rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; linarith
  · have : mass ψ * comass A ≤ (mass ψ + η / 2) * mass A := by
      rw [comass, ← integral_const_mul, mass.eq_1 A, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (integral_nonneg h.nonneg) (mul_nonneg (Z.exp_pos z).le (b.nonneg z)))
        (b.profile.integrable.const_mul _) (.of_forall fun z => ?_)
      by_cases n : A z = 0
      · simp [n]
      · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (supp (subset_tsupport _ n)).2.2.le (b.nonneg z)
    rw [← div_le_iff₀ pos] at this
    calc _ = mass ψ * comass A / mass A + 𝓔.E A / mass A ^ 2 / m := by rw [comass_smul, (𝓔.smul fin t.le).2]; field_simp
      _ ≤ _ := by linarith

theorem composes_pullback (h : Composes β χ ψ) (u : Z) : Composes (Z.shift u β) (Z.pullback u χ) ψ := fun σ τ p q => by
  have := h (σ * u⁻¹) (u * τ) p ((mul_pos_iff_of_pos_left (Z.exp_pos u)).1 q)
  rw [mul_assoc, inv_mul_cancel_left, Z.exp_mul, Z.exp_inv] at this
  refine le_of_eq_of_le ?_ this
  simp only [Flow.shift, Flow.pullback]; field_simp

variable [HasCopies L] {Θ : Integers.Theta L} {M : Cover Θ Z}

theorem divMap (S : Low M) (h : IsBump ψ) (u : Z) : DivMap (M.act u) (S.J ψ) (S.J (Z.pullback u ψ)) := by
  intro ε p
  have m0 : 0 ≤ mass ψ := integral_nonneg h.nonneg
  obtain z | m1 := m0.eq_or_lt
  · have top {φ} (h : IsBump φ) (e : mass φ = 0) : NearIdeal (S.J φ) ε 1 (⊤ : L.Sub Unit) := by
      have := lenAt_le (1 : Mat Unit Unit) (⊤ : L.Sub Unit) (S.J_nonneg h)
      rw [S.degree_eq_mass h, e, zero_mul] at this
      refine ⟨Bdl.top, by simpa using p.le, this.trans p.le, ?_⟩
      rw [S.degree_eq_mass h, e, Degrees.ht_top, (show Neutral (⊤ ⊓ ker 1 : L.Sub Unit) by in_class).2]; linarith
    exact ⟨Unit, inferInstance, 1, ⊤, Class.top _, top h z.symm, by
      rw [M.act.const u Neutral.top]; exact top (bump_pullback h u) (by rw [mass_pullback, ← z, mul_zero])⟩
  obtain ⟨k, wide⟩ := exists_nat_ge (mass ψ + 1)
  have k0 : (0 : ℝ) < k := by linarith
  obtain ⟨F, -⟩ := S.frames (Nat.cast_pos.1 k0) one_pos
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (1 + Z.exp u)
  have e0 := Z.exp_pos u
  obtain ⟨β, χ, m, b, fin, x, le, co, one, near, error⟩ := exists_margin S.𝓔 h q
  have b0 : 0 ≤ mass β := integral_nonneg b.nonneg
  have b1 : mass β ≤ 1 := one ▸ le_mul_of_one_le_left b0 (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun z => by simp [z] at one))
  have rank := F.rk_T b0 (by linarith)
  obtain ⟨R, r, iso⟩ := (Integers.rich (L := L) le_rfl).exists_graphIso (E' := (⊥ : L.Sub Unit)) (E := ⊤) (F' := ⊥) (F := (F.T (mass β)).pow (Fin (m * k)))
    (Class.bot _) (Class.top _) (Class.bot _) (Neutral.pow (F.neutral_T _)) bot_le bot_le (by simp [mul_assoc, rank, one])
  let w := mass ψ + mass β
  have wk : w ≤ k := by linarith
  have n : Neutral (F.N ψ ⊓ F.T w) := Neutral.inf (F.neutral_N _) (F.neutral_T _)
  have main {β' χ φ} (b : IsBump β') (fin : S.𝓔.Fin β') (e : mass β' = mass β) (x : IsBump χ) (y : IsBump φ) (le : χ ≤ φ) (co : Composes β' χ ψ)
      (near : mass φ - mass χ ≤ ε) (error : m * (mass ψ * comass β' + S.𝓔.E β') ≤ mass φ + ε) :
      NearIdeal (S.J φ) ε (Mat.fst.comp .fst) (triples R (F.N ψ ⊓ F.T w) (F.K β' ⊓ F.T w)) := by
    obtain ⟨bdl, height⟩ := F.ht_K (w := w) fin (by linarith) wk
    have full : F.N ψ ⊓ F.T w ⊔ F.K β' ⊓ F.T w = F.T w := by
      refine eq_of_le_of_rk_le (by simp) (le_of_mul_le_mul_left ?_ k0)
      have := rk_sup_add_inf (F.N ψ ⊓ F.T w) (F.K β' ⊓ F.T w)
      rw [← inf_inf_distrib_right, F.inf_eq h.profile b.profile (by linarith) wk, rk_bot, add_zero] at this
      rw [this, mul_add, F.rk_N h.profile (by linarith) wk, F.rk_K b.profile (by linarith) wk, F.rk_T (by linarith) wk]; linarith
    have apart : F.K β' ⊓ F.T (mass β) = ⊥ := by simpa [e, k0.ne'] using F.rk_K b.profile e.le (by linarith)
    refine nearIdeal_triples r iso n bdl ((F.T_mono (le_add_of_nonneg_left m0)).trans full.ge) (S.J_nonneg x) (S.J_mono x y le) (F.vanishes b x h co (by linarith) w) ?_
      (by rwa [S.degree_eq_mass x, S.degree_eq_mass y]) ?_
    · rw [F.excessLength_T x, S.degree_eq_mass x, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_comm (F.T _), apart]; simp
    · rwa [Nat.card_fin, Nat.cast_mul, mul_assoc, height, S.degree_eq_mass y, e, add_sub_cancel_right]
  have mem {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : M.field X := M.act.constants_le n
  have nn : Neutral (R.prod ((F.N ψ ⊓ F.T w).pow (Fin (m * k)))) := Neutral.prod r (Neutral.pow n)
  have kk : M.field (F.K β ⊓ F.T w) := Class.inf _ (F.mem_K _) (mem (F.neutral_T _))
  refine ⟨_, inferInstance, _, _, Class.inf _ (mem nn) (Class.comap _ (Class.pow _ kk)), main b fin rfl x h le co (by nlinarith) (by nlinarith), ?_⟩
  rw [PHom.map_inf _ (mem nn) (Class.comap _ (Class.pow _ kk)), PHom.map_comap _ _ (Class.pow _ kk), PHom.map_pow _ kk,
    PHom.map_inf _ (F.mem_K _) (mem (F.neutral_T _)), M.act.const u nn, M.act.const u (F.neutral_T _), F.act_K b.profile]
  refine main (b.shift u) (S.𝓔.shift u fin).1 (mass_shift u) (bump_pullback x u) (bump_pullback h u) (fun z => mul_le_mul_of_nonneg_left (le _) e0.le)
    (composes_pullback co u) (by rw [mass_pullback, mass_pullback]; nlinarith) ?_
  rw [mass_pullback, comass_shift, show S.𝓔.E (Z.shift u β) = _ from (S.𝓔.shift u fin).2]; nlinarith

end LanglandsGroupTheory.Low
