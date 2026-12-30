import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.MatrixAsOperator

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms Submodule Filter Topology
open scoped ENNReal

variable {R 𝔾 Ω γ κ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Fintype Ω] [Fintype γ] [Fintype κ] {Y : Geometry R} {C a w t T r ε : ℝ}

theorem exists_finset_near {Λ V ι : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] (G : Gauge Λ) {X : Submodule Λ V} {A : ι → Submodule Λ V} {c : ℝ≥0∞}
    (fin : G X ⊥ ≠ ∞) (h : G X (⨆ i, A i) < c) : ∃ S : Finset ι, G X (⨆ i : S, A i) < c := by
  have mono : Monotone fun S : Finset ι => S.sup A := fun _ _ => Finset.sup_mono
  rw [iSup_eq_iSup_finset] at h
  simp only [← Finset.sup_eq_iSup] at h
  rw [G.iSup_right (i := ∅) mono.directed_le (by rwa [Finset.sup_empty])] at h
  obtain ⟨S, l⟩ := iInf_lt_iff.1 h
  exact ⟨S, (G.anti_right (Finset.sup_le fun i m => le_iSup (fun i : S => A i) ⟨i, m⟩)).trans_lt l⟩

theorem Space.narrow (Y : Space R) {v : ℝ} {d : ℕ} (vol : ∀ t > 0, Y.len (Y.Γ t) = v * t ^ d) (p : 0 < t) (q : 0 < ε) :
    ∀ᶠ δ in 𝓝 0, ∀ τ ∈ sec R δ, 1 - δ ≤ ‖τ‖ → Y.G (Y.Γ t) (Y.im τ (t - δ)) ≤ .ofReal ε := by
  filter_upwards [eventually_lt_nhds p, (Continuous.tendsto (f := fun δ => v * t ^ d - (1 - δ) * (v * (t - δ) ^ d)) (by fun_prop) 0).eventually_lt_const (u := ε) (by simpa)]
    with δ lt small τ s rank
  have sub : Y.im τ (t - δ) ≤ Y.Γ t := by simpa using Y.im_le s (t - δ)
  have x := Y.len_sup sub le_rfl
  have y := (mul_le_mul_of_nonneg_right rank (Y.len_nonneg _)).trans (Y.le_len_im s (t - δ))
  rw [sup_eq_right.2 sub, vol t p] at x; rw [vol _ (sub_pos.2 lt)] at y
  exact (ENNReal.le_ofReal_iff_toReal_le (Y.ne_top le_rfl) q.le).2 (by linarith)

theorem Space.len_quot (Y : Space R) {X} (h : X ≤ Y.Γ t) : (Y.G (Y.Γ t) X).toReal = Y.len (Y.Γ t) - Y.len X := by
  rw [eq_sub_iff_add_eq', ← Y.len_sup h le_rfl, sup_eq_right.2 h]

theorem Space.Quotient.len_Γ {Y : Space R} (M : Y.Quotient) (t) : M.len (M.Γ t) = M.mult * Y.len (Y.Γ t) := by
  simpa using M.len_eq (s := fun _ : Unit => 1) (w := 0) t fun _ => const_mem (one_mem _)

theorem Space.Uniform.generate {Y : Space R} (hom : Y.Uniform 𝔾 C) (sym : Y.Symmetric 𝔾) (ample : Y.Ample) (pa : 0 < a) (p : 0 < t) :
    Y.G (Y.Γ (a + t)) (⨆ σ : sec R a, Y.im σ t) = 0 := by
  obtain ⟨n, pn, small⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat a).const_mul C).eventually_le_const (u := t) (by simpa))).exists
  have pw : 0 < a / n := by positivity
  rw [← mul_div_cancel₀ a (Nat.cast_ne_zero.2 pn.ne')]
  generalize a / n = w at small pw
  clear pn
  induction n with
  | zero => exact Y.G.eq_zero (le_iSup_of_le ⟨1, by simpa using const_mem (one_mem (consts R))⟩ (by simp))
  | succ n i =>
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε q _ => ?_)
    obtain ⟨N, h⟩ := hom (t := n * w + t) (ε := min 1 ε) pw (by nlinarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    obtain ⟨σ, s, u⟩ := ample.unit pw.le
    obtain ⟨g, c, h⟩ := h σ s ((min_le_left ..).trans (isUnit_iff_rank.1 u).ge)
    rw [show ((n + 1 : ℕ) : ℝ) * w = w + n * w by push_cast; ring, add_assoc, add_comm 0]
    refine (Y.G.triangle ..).trans (add_le_add (h.trans (by simp)) (Y.G.iSup_eq_zero.2 fun j => ?_).le)
    refine nonpos_iff_eq_zero.1 ((Y.G.anti_right ?_).trans ((Y.G.map_le ..).trans i.le))
    exact (Y.times_iSup ..).trans_le (iSup_le fun σ' => le_iSup_of_le ⟨_, mul_mem_sec (const_mul_mem (c j).2 (sym.sec (g j) s)) σ'.2⟩ (Y.times_mul ..).ge)

variable (sym : Y.Symmetric 𝔾) (strong : Y.Strong 𝔾) (hom : Y.Uniform 𝔾 C) (M : Y.Quotient)
include sym strong hom

theorem exists_generators (ample : Y.Ample) (pa : 0 < a) (p : 0 < t) (q : 0 < ε) :
    ∃ S : Finset (sec R a), ∀ g : 𝔾, M.G (M.Γ (a + t)) (⨆ σ : S, M.im (g • σ.1.1) t) ≤ .ofReal ε := by
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt q |M.mult|
  obtain ⟨S, l⟩ := exists_finset_near Y.G (Y.finite _) ((hom.generate sym ample pa p).trans_lt (ENNReal.ofReal_pos.2 pη))
  suffices ∀ (ι : Type) [Fintype ι] (s : ι → R), (∀ i, s i ∈ sec R a) → (Y.G (Y.Γ (a + t)) (⨆ i, Y.im (s i) t)).toReal < η →
      ∀ g : 𝔾, M.G (M.Γ (a + t)) (⨆ i, M.im (g • s i) t) ≤ .ofReal ε from ⟨S, this S (fun σ => σ.1.1) (fun σ => σ.1.2) (ENNReal.toReal_lt_of_lt_ofReal l)⟩
  intro ι _ s m l g
  have z := (Y.G (Y.Γ (a + t)) (⨆ i, Y.im (s i) t)).toReal_nonneg
  rw [Y.len_quot (iSup_le fun i => Y.im_le (m i) t)] at l z
  have x := M.len_eq (s := (g • s ·)) (w := fun _ => a) (a + t) fun i => sym.sec g (m i)
  rw [strong.len g (w := fun _ => a) _ m, add_sub_cancel_left] at x
  rw [ENNReal.le_ofReal_iff_toReal_le (M.ne_top le_rfl) q.le, M.len_quot (iSup_le fun i => M.im_le (sym.sec g (m i)) t), M.len_Γ, x, ← mul_sub]
  exact (mul_le_mul (le_abs_self _) l.le z (abs_nonneg _)).trans small.le

theorem mean_upper_family {m : γ → Ω → R} {f : κ → Ω → R} {v : κ → ℝ} (gen : ∀ k ω, m k ω ∈ sec R w) (rel : ∀ k ω, f k ω ∈ sec R (v k)) (pos : 0 < t) (le : C * t ≤ T)
    (count : Y.G (⨆ k, (Y.Γ t).map (column _ _ (m k))) (⨆ k, (Y.Γ (w + t - v k)).map (column _ _ (f k))) < .ofReal (r * Y.len (Y.Γ t))) (pε : 0 < ε) :
    InMean (fun g : 𝔾 => M.G (⨆ k, (M.Γ T).map (column _ _ (g • m k)))
      ((⨆ k, (M.Γ (w + T - v k)).map (column _ _ (g • f k))) ⊔ ⨆ k, (M.Z T).map (column _ _ (g • m k)))) (.ofReal (r * M.size T + ε)) := by
  classical
  obtain ⟨I, _, α, β, o, big⟩ : ∃ (I : Type) (_ : Fintype I) (_ : Ω ↪ I) (_ : γ ↪ I) (_ : I), r ≤ Fintype.card I :=
    ⟨Ω ⊕ γ ⊕ Fin (⌈r⌉₊ + 1), instFintypeSum .., .inl, .trans .inl .inr, .inr (.inr 0), (Nat.le_ceil r).trans (Nat.cast_le.2 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega))⟩
  have : Nonempty I := ⟨o⟩
  have pI : (0 : ℝ) < Fintype.card I := by positivity
  obtain ⟨E, u, const, comm⟩ := exists_passing I (Set.toFinite (Set.range m.uncurry ∪ .range f.uncurry)).countable
  have cm (g : 𝔾) (k ω i j) : Commute ((g • m k) ω) (E i j) := sym.const g (const i j) ▸ (comm _ (.inl ⟨(k, ω), rfl⟩) i j).map (MulSemiringAction.toRingHom _ _ g)
  have cf (g : 𝔾) (k ω i j) : Commute ((g • f k) ω) (E i j) := sym.const g (const i j) ▸ (comm _ (.inr ⟨(k, ω), rfl⟩) i j).map (MulSemiringAction.toRingHom _ _ g)
  let p (i : Option κ) : R := i.elim (∑ k, packed E α (β k) (m k)) fun k => packed E α o (f k)
  have eq (Y : Space R) (g : 𝔾) (T) {Z} (z : Y.Stable E Z) : Y.G (⨆ k, (Y.Γ T).map (column _ _ (g • m k)))
      ((⨆ k, (Y.Γ (w + T - v k)).map (column _ _ (g • f k))) ⊔ ⨆ k, Z.map (column _ Y.Amb (g • m k))) =
        Fintype.card I * Y.G (Y.im (g • p none) T) (Y.rels (g • p) (·.elim w v) T ⊔ Y.times (g • p none) Z) := by
    have x (t) : Y.Stable E (Y.Γ t) := fun i j _ => Y.const_smul_mem (const i j)
    have smul (j) (n : Ω → R) : g • packed E α j n = packed E α j (g • n) := by simp [packed, Finset.smul_sum, sym.const g (const _ _)]
    rw [Y.len_pack α o u (.iSup fun k => (x _).column (cm g k)) (.sup (.iSup fun k => (x _).column (cf g k)) (.iSup fun k => z.column (cm g k)))]
    simp only [Space.rels, show ∀ i, (g • p) i = g • p i from fun _ => rfl]
    simp only [p, Space.im, Option.elim_none, Option.elim_some, Finset.smul_sum, smul, Y.times_sum_packed α o u β (x _) (cm g),
      Y.times_sum_packed α o u β z (cm g), Y.times_packed α o u (x _) (cf g _), Submodule.map_sup, Submodule.map_iSup]
  have one := eq Y.toSpace 1 t (Z := ⊥) fun _ _ => bot_le
  simp only [one_smul, Space.times.eq_1 _ _ ⊥, Submodule.map_bot, iSup_bot, sup_bot_eq] at one
  have h := mean_upper_row sym strong hom M (p := p) (w := (·.elim w v)) (r := r / Fintype.card I)
    (Option.rec (sum_mem fun k _ => sum_mem fun ω _ => const_mul_mem (const ..) (gen k ω)) fun k => sum_mem fun ω _ => const_mul_mem (const ..) (rel k ω))
    pos le ((div_le_one pI).2 big) (by
      rwa [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos pI, ENNReal.ofReal_natCast, ENNReal.lt_div_iff_mul_lt (by simp) (by simp), mul_comm, ← one]) (div_pos pε pI)
  refine (h.mul _).mono (fun g => (eq M.toSpace g T fun i j _ => M.const (const i j)).le) ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul pI.le]
  exact le_of_eq (congrArg _ (by field_simp))

theorem exists_upper_span {m : γ → R} (gen : ∀ k, m k ∈ sec R w) (pos : 0 < t) (le : C * t ≤ T) (count : Y.len (⨆ k, Y.im (m k) t) < r * Y.len (Y.Γ t)) (pε : 0 < ε) :
    ∃ g : 𝔾, M.G (⨆ k, M.im (g • m k) T) (M.Z (w + T)) ≤ .ofReal (r * M.size T + ε) := by
  have eq (Y : Space R) (m : γ → R) (X Z) : Y.G (⨆ k, Submodule.map (column _ _ fun _ : Unit => m k) X) (⨆ k, Submodule.map (column _ _ fun _ : Unit => m k) Z) =
      Y.G (⨆ k, Y.times (m k) X) (⨆ k, Y.times (m k) Z) := by
    rw [← Y.G.map_eq (f := LinearMap.pi fun _ : Unit => .id) (fun _ _ h => congrFun h ()) (⨆ k, Y.times _ X)]
    simp only [Submodule.map_iSup, Space.times, ← Submodule.map_comp]; rfl
  obtain ⟨g, h⟩ := InMean.exists_le <| mean_upper_family sym strong hom M (m := fun k (_ : Unit) => m k) (f := Empty.elim) (v := 0) (r := r) (fun k _ => gen k) (·.elim) pos le (by
    have := eq Y.toSpace m (Y.Γ t) ⊥
    simp only [Space.times.eq_1 _ _ ⊥, Submodule.map_bot, iSup_bot] at this
    rwa [iSup_of_empty (ι := Empty), this, ENNReal.lt_ofReal_iff_toReal_lt (Y.ne_top (iSup_le fun k => Y.im_le (gen k) t))]) pε
  rw [iSup_of_empty (ι := Empty), bot_sup_eq] at h
  exact ⟨g, (M.G.anti_right (iSup_le fun k => M.times_le.2 fun _ => M.stable (sym.sec g (gen k)))).trans ((eq M.toSpace (g • m ·) ..).ge.trans h)⟩

end FormsAsCovers.Blur
