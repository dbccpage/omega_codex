import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.MatrixUpperBound

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms Submodule Topology
open scoped ENNReal

variable {R 𝔾 ι κ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Fintype ι] [Fintype κ] {Y : Geometry R} {C a t T r ρ δ δ' ε : ℝ} {s s' τ b : R}

theorem Space.Quotient.syzygy (M : Y.Quotient) {F τ' z : ι → R} (π : ι → R) {W : ι → ℝ} (sτ : τ ∈ sec R δ) (sz : ∀ i, z i ∈ sec R (W i + δ' - δ))
    (sb : b ∈ sec R (a + δ)) (ore : ∀ i, F i * τ' i = τ * z i) {K : Submodule M.Λ M.Amb}
    (h : ∀ ζ ∈ K, ∃ ξ : ι → M.Amb, (∀ i, ξ i ∈ M.Γ (T - W i)) ∧ ∑ i, F i • ξ i ∈ M.Z T ∧ ∑ i, π i • ξ i = ζ) :
    M.G K ((⨆ i, M.im (π i * τ' i - b * z i) (T - W i - δ')) ⊔ M.Z (a + T)) + M.G (M.Γ T) (M.Z T) ≤
      ∑ i, M.G (M.Γ (T - W i)) (M.im (τ' i) (T - W i - δ')) + (M.G (M.Γ T) (M.im τ (T - δ)) + M.G (M.Γ (T - δ)) (M.Z (T - δ))) := by
  let row (F : ι → R) : (ι → M.Amb) →ₗ[M.Λ] M.Amb := ∑ i, M.act (F i) ∘ₗ .proj i
  have app (F ξ) : row F ξ = ∑ i, F i • ξ i := by simp [row]
  let P := Submodule.pi .univ fun i => M.Γ (T - W i - δ')
  let Z := M.Γ (T - δ) ⊓ (M.Z T).comap (M.act τ)
  have x : M.G K ((P ⊓ Z.comap (row z)).map (row (π * τ'))) ≤ ∑ i, M.G (M.Γ (T - W i)) (M.im (τ' i) (T - W i - δ')) := by
    rw [← M.G.pi]
    have this (A B) : M.G (A ⊓ (M.Z T).comap (row F)) (B ⊓ (M.Z T).comap (row F)) ≤ M.G A B := by grw [M.G.inf_inf, M.G.self, add_zero]
    refine (M.G.mono (fun ζ k => ?_) ?_).trans ((M.G.map_le (row π) ..).trans (this ..))
    · obtain ⟨ξ, x, y, e⟩ := h ζ k; exact ⟨ξ, ⟨fun i _ => x i, by simpa [app]⟩, by rwa [app]⟩
    · rintro _ ⟨ζ, ⟨x, y⟩, rfl⟩
      choose ξ m e using fun i => M.mem_times.1 (x i trivial)
      refine ⟨ξ, ⟨fun i _ => m i, mem_inf.2 ⟨?_, by simpa [app, ← e, ← mul_smul, ore, Finset.smul_sum] using y⟩⟩, by simp [app, mul_smul, e]⟩
      exact app z ξ ▸ sum_mem fun i _ => by convert M.smul_mem (sz i) (m i) using 2; ring
  have y : M.G ((P ⊓ Z.comap (row z)).map (row (π * τ'))) ((⨆ i, M.im (π i * τ' i - b * z i) (T - W i - δ')) ⊔ M.Z (a + T)) ≤ M.G Z (M.Z (T - δ)) := by
    refine (M.G.anti_right ?_).trans ((M.G.map_le _ _ (P ⊓ (M.Z (T - δ)).comap (row z))).trans (by grw [M.G.inf_inf, M.G.self, zero_add, M.G.comap_le]))
    rintro _ ⟨ξ, ⟨x, y⟩, rfl⟩
    refine mem_sup.2 ⟨∑ i, (π i * τ' i - b * z i) • ξ i, sum_mem fun i _ => mem_iSup_of_mem i ⟨_, x i trivial, rfl⟩, b • row z ξ, by simpa using M.stable sb y, ?_⟩
    simp [app, sub_smul, Finset.smul_sum, mul_smul]
  rw [← M.G.map_add_comap (M.act τ) (Y' := M.Z T) (Y := M.Z (T - δ)) (fun _ m => by simpa using M.stable sτ m) (M.Γ (T - δ))]
  grw [M.G.triangle K, x, y, M.G.triangle (M.Γ T) (M.im τ (T - δ))]
  exact le_of_eq (by simp only [Z, Space.im, Space.times]; ring)

theorem Mixture.eq_one {p q : ι → R} (h : Mixture 𝔾 p q) {i} (e : p i = 1) : q i = 1 := by
  induction h with
  | base g => simp [e]
  | mix _ _ u _ _ a b => simpa [a, b] using u.sum

theorem Space.mem_iSup_im (Y : Space R) {f : ι → R} {t : ι → ℝ} {ζ} (h : ζ ∈ ⨆ i, Y.im (f i) (t i)) : ∃ ξ : ι → Y.Amb, (∀ i, ξ i ∈ Y.Γ (t i)) ∧ ∑ i, f i • ξ i = ζ := by
  obtain ⟨μ, eq⟩ := (mem_iSup_finset_iff_exists_sum (s := .univ) (fun j => Y.im (f j) (t j)) ζ).1 (by simpa using h)
  choose ξ m k using fun j => Y.mem_times.1 (μ j).2
  exact ⟨ξ, m, by simp only [k, eq]⟩

theorem hasCopies : ∀ (g : 𝔖) {t : ℝ} {s : R}, s ∈ sec R t → g • s ∈ sec R t := fun g t s m => by
  obtain ⟨θ, c, u, -, e⟩ := CField.swaps_const g ∅ (fun _ => s) Set.countable_empty (by simp)
  obtain ⟨θ', inv⟩ := (Const.isUnit_coe (c := .mk θ c) |>.1 u).exists_right_inv
  simpa [e 0, mul_assoc, show θ * θ' = 1 from congrArg Const.val inv] using mul_const_mem (const_mul_mem c m) θ'.mem

theorem exists_commuting {e : QuaternionForms.Const R} (h : s ⫫ (e : R)) : ∃ j : QuaternionForms.Const R →+* R, j e = e ∧ (∀ c, j c ∈ consts R) ∧ ∀ c, Commute s (j c) := by
  obtain ⟨fr, l⟩ := exists_frame s
  have apart (c : R) : s ⫫ fresh fr 0 c := (l.of_frame (fresh_apart ..)).symm
  obtain ⟨g, eq⟩ := exists_fresh_eq fr 0 (e : R)
  obtain ⟨k, x, y⟩ := (apart e).exists_glue (g := 1) (h := g⁻¹) (by simpa [eq])
  exact ⟨(MulSemiringAction.toRingHom _ _ k).comp ((freshHom fr 0).comp (Const.incl R).toRingHom), y.trans (by simp [eq]),
    fun c => CField.smul_const k (CField.smul_const _ c.mem), fun c => (x.trans (one_smul ..) ▸ (apart c).smul k).comm⟩

variable (sym : Y.Symmetric 𝔾) (strong : Y.Strong 𝔾) (hom : Y.Uniform 𝔾 C) (ample : Y.Ample) (M : Y.Quotient)
include sym strong hom ample

set_option maxHeartbeats 500000 in
theorem exists_syzygies {W : Option κ → ℝ} (zero : W none = 0) (deg : ∀ i, W i ∈ Set.Ico 0 T) (pa : T < a) (mem : s ∈ sec R T) (mem' : s' ∈ sec R a)
    (cont : ContinuousAt M.size T) (pε : 0 < ε) : ∃ δ > 0, ∃ ε' > 0, ∀ (F : Option κ → R) (e : R), (∀ i, F i ∈ sec R (W i)) → e ∈ consts R →
      Y.G (Y.Γ (T + δ)) (⨆ i, Y.im (F i) (T + δ - W i)) ≤ .ofReal ε' → ∃ (γ : Type) (_ : Fintype γ) (k : γ → R) (h h' : 𝔖), (∀ j, k j ∈ sec R (T + a)) ∧
        (∀ j t, Y.im (F none * k j) t ≤ ⨆ i : κ, Y.im (F i) (T + a + t - W i)) ∧ h' • s' * h • s ⫫ e ∧ ∀ g : 𝔾,
          M.G (M.times (g • (h' • s' * h • s) * e) (M.Γ T ⊓ ((⨆ i : κ, M.im (g • F i) (T - W i)) ⊔ M.Z T).comap (M.act (g • F none))))
            ((⨆ j, M.im (g • (e * k j)) T) ⊔ M.Z (T + a + T)) ≤ .ofReal ε := by
  have pT : 0 < T := zero ▸ (deg none).2
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε (2 * Fintype.card (Option κ) + 2)
  obtain ⟨v, pv, d, vol⟩ := ample.volume
  have pos {t} (p : 0 < t) : 0 < Y.len (Y.Γ t) := by rw [vol t p]; positivity
  have vol' (t) (p : 0 < t) : M.len (M.Γ t) = M.mult * v * t ^ d := by rw [M.len_Γ, vol t p, mul_assoc]
  obtain ⟨δ', p', lt, onto'⟩ := ((eventually_lt_nhds (sub_pos.2 pa)).and (Filter.eventually_all.2 fun i => M.narrow vol' (sub_pos.2 (deg i).2) pη)).exists_gt
  obtain ⟨δ, p, onto, near, ontoY⟩ := ((M.narrow vol' pT pη).and <| ((cont.tendsto.comp ((continuous_sub_left T).tendsto' 0 T (sub_zero T))).eventually_le_const
    (lt_add_of_pos_right _ pη)).and <| Filter.eventually_all.2 fun i => Y.narrow vol (add_pos_of_nonneg_of_pos (deg i).1 p') (mul_pos p' (pos p'))).exists_gt
  refine ⟨δ, p, _, mul_pos p (pos p), fun F e sF const gen => ?_⟩
  obtain ⟨h, apart⟩ := exists_apart_copy s (F, e)
  have cF (i) : Commute (h • s) (F i) := ((apart_prod.1 apart).1.symm.apply i).comm.symm
  have ce : Commute (h • s) e := (apart_prod.1 apart).2.comm
  obtain ⟨τ, sτ, rank, b, sb, split⟩ := exists_factor strong (pos p) p.le ((Y.G.mono_left (Y.im_le (hasCopies h mem) δ)).trans gen)
  choose τ' sτ' rank' z sz ore using fun i => exists_factor (f := fun _ : Unit => τ) (t := fun _ => W i + δ' - δ) strong (pos p') p'.le
    ((Y.G.mono (Y.im_le (sF i) δ') iSup_const.ge).trans (ontoY i τ sτ rank))
  replace ore (i) : F i * τ' i = τ * z i () := (ore i).trans (Fintype.sum_unique _)
  let π (i : Option κ) := i.elim (h • s) 0
  let k (i) := π i * τ' i - b none * z i ()
  have sk (i) : k i ∈ sec R (T + W i + δ') := sub_mem (by cases i; exacts [by simpa [zero, π] using mul_mem_sec (hasCopies h mem) (sτ' none), by simp [π]])
    (by convert mul_mem_sec (sb none) (sz i ()) using 2; linarith)
  obtain ⟨h', apart'⟩ := exists_apart_copy s' (k, e)
  have ck (i) : Commute (h' • s') (e * k i) := (apart_prod.1 apart').2.comm.mul_right ((apart_prod.1 apart').1.symm.apply i).comm.symm
  choose S span using fun i => exists_generators sym strong hom M ample (a := a - W i - δ') (by linarith [(deg i).2]) pT pη
  refine ⟨Σ i, S i, inferInstance, fun j => k j.1 * j.2.1.1, h, h', fun j => by convert mul_mem_sec (sk j.1) j.2.1.2 using 2; ring, fun ⟨i, σ⟩ t => ?_,
    mul_apart (apart_prod.1 apart').2 (apart_prod.1 apart).2, fun g => ?_⟩
  · refine mul_assoc (F none) .. ▸ (Y.im_mul_le _ σ.1.2 t).trans (Y.times_le.2 fun ξ m => ?_)
    have this (j : κ) {x w} (sx : x ∈ sec R w) (e : w + W j = T + W i + δ') : (F j * x) • ξ ∈ ⨆ i : κ, Y.im (F i) (T + a + t - W i) :=
      mem_iSup_of_mem j (Y.mem_times.2 ⟨_, by convert Y.smul_mem sx m using 2; linarith, (mul_smul ..).symm⟩)
    have eq : F none * k i = F none * (π i * τ' i) - F i * (h • s * τ' i) + ∑ j : κ, F j * (b j * z i ()) := by
      rw [← (cF i).left_comm, ore, ← mul_assoc (h • s), split, Fintype.sum_option]
      simp only [k, mul_sub, add_mul, Finset.sum_mul, mul_assoc]; abel
    rw [eq, add_smul, Finset.sum_smul]
    refine add_mem ?_ (sum_mem fun j _ => this j (mul_mem_sec (sb j) (sz i ())) (by ring))
    cases i
    exacts [by simp [π], by simpa [π] using this _ (mul_mem_sec (hasCopies h mem) (sτ' _)) (add_right_comm ..)]
  have one := M.syzygy (F := (g • F ·)) (τ' := (g • τ' ·)) (z := (g • z · ())) (b := g • (e * b none)) (fun i => g • (e * π i)) (a := T) (T := T) (sym.sec g sτ)
    (fun i => sym.sec g (sz i ())) (sym.sec g (const_mul_mem const (by simpa [zero] using sb none))) (fun i => by simp only [← smul_mul', ore])
    (K := M.times (g • (e * h • s)) (M.Γ T ⊓ ((⨆ i : κ, M.im (g • F i) (T - W i)) ⊔ M.Z T).comap (M.act (g • F none)))) <| by
      rintro _ ⟨ξ, ⟨x, y⟩, rfl⟩
      obtain ⟨_, m, ζ, n, eq⟩ := mem_sup.1 (mem_comap.1 y)
      obtain ⟨μ, mμ, rfl⟩ := M.mem_iSup_im m
      exact ⟨(·.elim ξ (-μ)), Option.rec (by simpa [zero]) fun i => neg_mem (mμ i), by simpa [← show _ = (g • F none) • ξ from eq], by simp [π]⟩
  have size : M.G (M.Γ (T - δ)) (M.Z (T - δ)) ≤ .ofReal η + M.G (M.Γ T) (M.Z T) := by
    rw [← ENNReal.ofReal_toReal (M.ne_top le_rfl), add_comm]
    exact (ENNReal.ofReal_le_ofReal near).trans (ENNReal.ofReal_add_le.trans (add_le_add_left ENNReal.ofReal_toReal_le _))
  grw [size, onto _ (sym.sec g sτ) (rank.trans (Hall.norm_act (MulSemiringAction.toRingHom _ _ g) τ).ge), Finset.sum_le_card_nsmul _ _ _ fun i _ =>
    onto' i _ (sym.sec g (sτ' i)) ((rank' i).trans (Hall.norm_act (MulSemiringAction.toRingHom _ _ g) _).ge), ← add_assoc (ENNReal.ofReal η), ← add_assoc] at one
  replace one := (M.G.map_le (M.act (g • h' • s')) ..).trans ((ENNReal.add_le_add_iff_right (M.ne_top le_rfl)).1 one)
  rw [← Space.times, ← M.times_mul, ← smul_mul', ← ce.eq, ← mul_assoc, smul_mul' g _ e, sym.const g const] at one
  refine (M.G.triangle ..).trans ((add_le_add one (?_ : _ ≤ (Finset.univ : Finset (Option κ)).card • ENNReal.ofReal η)).trans ?_)
  · rw [Submodule.map_sup, Submodule.map_iSup]
    refine (M.G.sup_le_add ..).trans ((add_le_add ((M.G.iSup_le_sum ..).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_)) (M.G.eq_zero (le_sup_of_le_right
      (M.times_le.2 fun ξ m => by convert M.stable (sym.sec g (hasCopies h' mem')) m using 2; ring))).le).trans (add_zero _).le)
    refine (M.G.mono ?_ ?_).trans ((M.G.map_le (M.act (g • (e * k i))) ..).trans (span i g))
    · simp only [← smul_mul', ← smul_sub, mul_assoc, ← mul_sub]
      rw [← Space.times, ← M.times_mul, ← smul_mul', (ck i).eq, smul_mul' g (e * _)]
      exact (M.im_mul_le _ (sym.sec g (hasCopies h' mem')) _).trans (M.times_mono (le_of_eq (congrArg _ (by ring))))
    · exact (M.times_iSup ..).trans_le (iSup_le fun σ => le_sup_of_le_left (le_iSup_of_le ⟨i, σ⟩ (by simp only [← M.times_mul, ← smul_mul', mul_assoc, le_rfl])))
  · rw [← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add pη.le pη.le, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> try positivity
    exact ENNReal.ofReal_le_ofReal (by rw [Finset.card_univ, nsmul_eq_mul]; linarith)

set_option maxHeartbeats 400000 in
theorem exists_lower_row {f : κ → R} {w : κ → ℝ} {L : ℝ} (rel : ∀ k, f k ∈ sec R (w k)) (deg : ∀ k, w k ∈ Set.Ico 0 T) (pos : 0 < t) (le : C * t ≤ T) (pT : 0 < T)
    (pa : T < a) (hi : r ≤ 1) (pρ : 0 ≤ ρ) (count : (Y.G (Y.Γ t) (⨆ k, Y.im (f k) (t - w k))).toReal < r * Y.len (Y.Γ t))
    (long : r * Y.len (Y.Γ (T + a + t)) - ρ * Y.len (Y.Γ t) ≤ (Y.G (Y.Γ (T + a + t)) (⨆ k, Y.im (f k) (T + a + t - w k))).toReal) (mem : s ∈ sec R T) (mem' : s' ∈ sec R a)
    (inj : ∀ (g : 𝔾) (h h' : 𝔖), L ≤ (M.G (M.im (g • (h' • s' * h • s)) T) (M.Z (T + a + T))).toReal) (cont : ContinuousAt M.size T) (pε : 0 < ε) :
    ∃ g : 𝔾, r * L - ρ * M.size T - ε ≤ (M.G (M.Γ T) ((⨆ k, M.im (g • f k) (T - w k)) ⊔ M.Z T)).toReal := by
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε (M.size T + 2)
  have big := ENNReal.toReal_nonneg.trans_lt count
  obtain ⟨e, i, rfl⟩ := exists_idempotent (QuaternionForms.Const R) (pos_of_mul_pos_left big (Y.len_nonneg _)).le hi
  replace big := pos_of_mul_pos_right big (norm_nonneg _)
  replace i : (e : R) * e = e := congrArg Const.val i
  have sp : ∀ i : Option κ, i.elim 1 f ∈ sec R (i.elim 0 w) := Option.rec (const_mem (one_mem _)) rel
  obtain ⟨δ, pδ, ε', pε', syz⟩ := exists_syzygies sym strong hom ample M (W := (·.elim 0 w)) rfl (Option.rec ⟨le_rfl, pT⟩ deg) pa mem mem' cont pη
  obtain ⟨q, mix, c, const, near⟩ := exists_mixture (S := {T + δ, T + a + t}) (ε := min ε' (η * Y.len (Y.Γ t) / 2)) sym strong hom sp e.mem i pos
    (by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; constructor <;> linarith)
    (by rw [Y.len_const e.mem]; simpa [Space.rels] using count) (by positivity)
  have one : q none = 1 := mix.eq_one rfl
  have sq := mix.mem sym sp
  simp only [Space.reach, Space.rels, one, one_mul, Space.im.eq_1 _ (1 : R), Y.times_one, Option.elim_none, Option.elim_some, zero_add] at near
  obtain ⟨γ, _, k, h, h', sk, ker, apart, span⟩ := syz (·.elim (c * e) (q ·)) e (Option.rec (const_mem (mul_mem const e.mem)) (sq <| some ·)) e.mem
    (by simpa [iSup_option, sup_comm] using (near (T + δ) (by simp)).trans (ENNReal.ofReal_le_ofReal (min_le_left ..)))
  simp only [Option.elim_none, Option.elim_some] at ker span
  obtain ⟨g, up⟩ := exists_upper_span sym strong hom M (r := ρ + η) (fun j => const_mul_mem e.mem (sk j)) pos le (by
    have x := ENNReal.toReal_le_of_le_ofReal (by positivity) ((near (T + a + t) (by simp)).trans (ENNReal.ofReal_le_ofReal (min_le_right ..)))
    have sub : ⨆ j, Y.im (e * k j) t ≤ Y.im e (T + a + t) ⊓ (⨆ k : κ, Y.im (q k) (T + a + t - w k)).comap (Y.act c) := iSup_le fun j =>
      le_inf (Y.im_mul_le _ (sk j) t) (map_le_iff_le_comap.1 (by rw [← Space.times, ← Y.times_mul, ← mul_assoc]; exact ker j t))
    generalize T + a + t = u at x sub long
    have rq : ⨆ k : κ, Y.im (q k) (u - w k) ≤ Y.Γ u := (Y.sources_Γ w u).iSup_le (sq <| some ·)
    have lc {c} (h : c ∈ consts R) : Y.im c u ≤ Y.Γ u := Y.times_le.2 fun _ => Y.const_smul_mem h
    rw [Y.len_quot ((Y.sources_Γ w u).iSup_le rel)] at long
    rw [Y.len_quot (sup_le rq (lc (mul_mem const e.mem))), Y.len_sup rq (lc (mul_mem const e.mem)), Space.im.eq_1 _ (c * _), Y.times_mul, Space.times.eq_1 _ c, Y.G.map_left,
      ← Y.G.self_inf] at x
    have y := Y.len_sup (X := Y.im e u ⊓ (⨆ k : κ, Y.im (q k) (u - w k)).comap (Y.act c)) (inf_le_left.trans (lc e.mem)) (lc e.mem)
    rw [sup_eq_right.2 inf_le_left, Y.len_const e.mem, Const.rank_coe] at y
    have z : Y.len (⨆ k : κ, Y.im (q k) (u - w k)) = Y.len (⨆ k, Y.im (f k) (u - w k)) := (mix.comp some).len_eq sym strong rel u
    linarith [Y.len_mono sub (inf_le_left.trans (lc e.mem)), mul_pos pη big]) pη
  replace span := span g
  obtain ⟨j, je, cj, comm⟩ := exists_commuting apart
  replace comm (c) : Commute (g • (h' • s' * h • s)) (j c) := sym.const g (cj c) ▸ (comm c).map (MulSemiringAction.toRingHom _ _ g)
  obtain ⟨g', l⟩ := (mix.smul sym g).exists_le sym sp (Y' := M.toSpace) (T := T) (X := (·.elim (M.Z T) fun k => M.Γ (T - w k))) (X' := fun _ => ⊥)
    ⟨Option.rec (by simpa using M.le T) fun _ => le_rfl, Option.rec (fun u i j => M.times_le.2 fun _ m => M.const (u.const i j) m) fun _ u => M.kept_Γ u _⟩
    ⟨fun _ => bot_le, fun _ _ _ _ => (Submodule.map_bot _).le⟩
  refine ⟨g', le_trans (b := (M.G (M.Γ T) ((⨆ k : κ, M.im (g • q k) (T - w k)) ⊔ M.Z T)).toReal) ?_ ?_⟩; swap
  · rw [M.len_quot (sup_le ((M.sources_Γ w T).iSup_le fun k => sym.sec g (sq (some k))) (M.le T)),
      M.len_quot (sup_le ((M.sources_Γ w T).iSup_le fun k => sym.sec g' (rel k)) (M.le T))]
    exact sub_le_sub_left (by simpa [iSup_option, one, sup_comm, Space.times.eq_1 _ _ ⊥] using l) _
  replace inj := inj g h h'
  generalize g • (h' • s' * h • s) = σ, (⨆ k : κ, M.im (g • q k) (T - w k)) ⊔ M.Z T = J at span comm inj
  have rank := M.len_const_mod j e (X := M.Γ T) (Z := M.Γ T ⊓ (M.Z (T + a + T)).comap (M.act σ)) inf_le_left le_rfl
    (fun c ξ m => ⟨M.const_smul_mem (cj c) m.1, by simpa [← mul_smul, (comm c).eq] using M.const (cj c) m.2⟩) fun c _ => M.const_smul_mem (cj c)
  rw [M.G.self_inf, ← M.G.map_left, je] at rank
  have key : M.G (M.im e T) (M.times e (M.Γ T ⊓ (M.Z (T + a + T)).comap (M.act σ))) ≤ M.G (M.Γ T) J + .ofReal (η + ((ρ + η) * M.size T + η)) := by
    refine (M.G.anti_right (Y' := M.im e T ⊓ (M.Z (T + a + T)).comap (M.act σ)) ?_).trans ?_
    · rintro _ ⟨⟨ξ, x, rfl⟩, y⟩; exact ⟨_, ⟨M.const_smul_mem e.mem x, y⟩, by simp [← mul_smul, i]⟩
    rw [M.G.self_inf, ← M.G.map_left, ← Space.times, ← M.times_mul, ENNReal.ofReal_add pη.le (by unfold Space.Quotient.size; positivity)]
    refine (M.G.triangle ..).trans (add_le_add ((M.G.map_le ..).trans ?_) ((M.G.triangle ..).trans (add_le_add span (by rwa [M.G.sup_self]))))
    rw [M.G.self_inf, ← M.G.map_left]; exact M.G.mono_left (M.times_le.2 fun _ => M.const_smul_mem (by rw [sym.const] <;> exact mul_mem const e.mem))
  replace key := ENNReal.toReal_le_add key (M.ne_top le_rfl) (by simp)
  rw [rank, ENNReal.toReal_ofReal (by unfold Space.Quotient.size; positivity)] at key
  linarith [(mul_le_mul_of_nonneg_left inj (norm_nonneg e)).trans key]

end FormsAsCovers.Blur
