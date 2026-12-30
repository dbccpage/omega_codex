import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.Theorems

noncomputable section
namespace QuaternionForms.Global.Charts.Jets
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MulOpposite Polys
open GaussianFoundations (Flow)
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {P Q : Profile Z} {j : ℕ → Entire L} {v : Poly L} {g : 𝔖}
  {γ : Type*} [MulAction 𝔖 γ] {z : γ} {q : Const L} {m : Entire L} {T : Kernels α}

def toJets (j : ℕ → Entire L) : Poly L →ₗ[Lᵐᵒᵖ] L := Finsupp.lsum ℕ fun n => DistribSMul.toLinearMap Lᵐᵒᵖ L (j n : L)

@[simp] theorem toJets_single (n x) : toJets j (.single n x) = j n * x := by simp [toJets]

theorem copy_toJets : g • toJets j v = toJets (g • j) (g • v) := by induction v using Finsupp.induction_linear <;> simp [*]

theorem toJets_left {a : L} (h : a ⫫ j) : toJets j (a • v) = a * toJets j v := by
  have c n : Commute a (j n : L) := (CSubring.Ty.coe_apart (h.symm.apply n)).symm.comm
  induction v using Finsupp.induction_linear <;> simp [*, mul_add, (c _).left_comm, -Finsupp.single_mul]

theorem coe_pairing (u) : ((pairing (.id L) (.id L) j u : Entire L) : L) = toJets j (ofEnt u) := by
  obtain ⟨w, m⟩ := (eventually_width u).exists
  rw [pairing_eq _ _ m, map_eq_sum _ (ofEnt_mem_width.2 m), ← CSubring.incl_apply, map_sum]; simp

theorem coe_jet (φ) : (jet j φ : L) = toJets j (toField φ) := (coe_pairing _).trans (congrArg _ (by ext; simp))

theorem jet_eq (φ) : jet j φ = row (entire L).ofConst j φ := by
  ext; rw [coe_jet]
  obtain ⟨w, m⟩ := (eventually_width φ).exists
  rw [row_eq _ _ m, map_eq_sum _ (w := w) (mem_width.2 fun n l => by simp [mem_width.1 m n l]), ← CSubring.incl_apply, map_sum]; simp

theorem exists_onto (R : Rules α κ) {f : Poly L →ₗ[Lᵐᵒᵖ] L} (k : R.K Q ≤ f.ker) (onto : Surjective f) :
    ∃ j, (toJets j).ker = f.ker ∧ ∀ ε > 0, ∃ u, ‖1 - toJets j (ofEnt u)‖ < ε := by
  choose w h using fun n : ℕ => R.wide Q (ε := 1 / 2 / 2 ^ n) (by positivity)
  let G (n : ℕ) u := ∀ v ∈ width _ n, ∃ x ∈ entire L, f (ofEnt v) = f (ofEnt u) * x
  have join u t : ∃ γ : Entire L, ∀ a b : Entire L, ∃ x ∈ entire L, f (ofEnt u) * a + f (ofEnt t) * b = f (ofEnt (u + op γ • t)) * x := by
    obtain ⟨γ, x, m, e⟩ := (eventually_entire_row (f (ofEnt u)) (f (ofEnt t))).exists
    refine ⟨(entire L).ofConst γ, fun a b => ⟨_, (a + .mk x m * (b - (entire L).ofConst γ * a)).mem, ?_⟩⟩
    simp only [ofEnt_add, ofEnt_mul, map_add, map_smul, op_smul_eq_mul, CSubring.coe_ofConst, CSubring.Ty.coe_add, CSubring.Ty.coe_mul,
      CSubring.Ty.coe_mk, CSubring.Ty.coe_sub]
    rw [mul_add, ← mul_assoc _ x, ← e]; noncomm_ring
  obtain ⟨u₀, start⟩ : ∃ u, G (w 0) u := by
    obtain ⟨c, row⟩ := exists_entire_row fun n : Fin (w 0) => f (.single n 1)
    choose x m s using row
    have e : f (ofEnt (∑ n : Fin (w 0), op ((entire L).ofConst (c n)) • .single n 1)) = ∑ n : Fin (w 0), f (.single n 1) * c n := by
      rw [← AddMonoidHom.mk'_apply ofEnt ofEnt_add, map_sum]; simp only [map_sum, AddMonoidHom.mk'_apply, ofEnt_mul, ofEnt_single, map_smul]; rfl
    rw [← e] at s
    refine ⟨∑ n : Fin (w 0), op ((entire L).ofConst (c n)) • .single n 1, fun v l => ⟨∑ n, x n * v n, sum_mem fun n _ => mul_mem (m n) (v n).mem, ?_⟩⟩
    rw [map_eq_sum f (ofEnt_mem_width.2 l), Finset.sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => (congrArg (· * _) (s n)).trans (mul_assoc ..)
  have step n u (g : G (w n + n) u) : ∃ t, G (w (n + 1) + (n + 1)) t ∧ dist (f (ofEnt u)) (f (ofEnt t)) ≤ 1 / 2 / 2 ^ n := by
    obtain ⟨t, q, s, l⟩ := h n (w (n + 1) + (n + 1))
    obtain ⟨γ, e⟩ := join u (op ((entire L).ofConst q) • t)
    refine ⟨u + op γ • op ((entire L).ofConst q) • t, fun v m => ?_, ?_⟩
    · simp only [SetLike.le_def, Submodule.mem_sup, Submodule.mem_span_singleton, MulOpposite.exists] at l
      obtain ⟨_, ⟨v, m', y, n, rfl⟩, _, ⟨c, rfl⟩, rfl⟩ := l m
      obtain ⟨a, o, r⟩ := g v (width_mono le_self_add m')
      refine (e (.mk a o) c).imp fun x e => ⟨e.1, .trans ?_ e.2⟩
      simp [ofEnt_add, ofEnt_mul, show f (ofEnt y) = 0 from k n, r]
    · simpa [dist_eq_norm, ofEnt_add, ofEnt_mul] using (rank_mul_le_mid (f (ofEnt t)) q γ).trans s
  choose! F g d using step
  let u : ℕ → Poly (Entire L) := Nat.rec u₀ F
  have m n : G (w n + n) (u n) := Nat.rec start (fun n => g n _) n
  obtain ⟨b, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (f := fun n => f (ofEnt (u n))) fun n => d n _ (m n))
  have near v ε (p : 0 < ε) : ∃ x ∈ entire L, ‖f (ofEnt v) - b * x‖ < ε := by
    obtain ⟨n, l, d⟩ := ((eventually_width v).and (Metric.tendsto_nhds.1 t ε p)).exists
    obtain ⟨x, o, e⟩ := m n v (width_mono le_add_self l)
    exact ⟨x, o, by rw [e, ← sub_mul]; exact (rank_mul_le_left ..).trans_lt (dist_eq_norm _ b ▸ d)⟩
  obtain ⟨a, r⟩ := OpField.regular b
  have kill n : (1 - b * a) * f (.single n 1) = 0 := norm_le_zero_iff.1 <| le_of_forall_gt fun ε p => by
    obtain ⟨x, -, l⟩ := near (.single n 1) ε p
    simpa [mul_sub, ← mul_assoc, show (1 - b * a) * b = 0 by simp [sub_mul, r], ofEnt_single] using (rank_mul_le_right (1 - b * a) _).trans_lt l
  have ba : b * a = 1 := by
    obtain ⟨v, e⟩ := onto 1
    obtain ⟨w, l⟩ := (eventually_width v).exists
    simpa [map_eq_sum f l, Finset.mul_sum, ← mul_assoc, kill, eq_sub_iff_add_eq] using congrArg ((1 - b * a) * ·) e
  have ab : a * b = 1 := by
    have := rank_one_sub (e := a * b) (by rw [mul_assoc, ← mul_assoc b, r])
    rw [rank_quasi_mul r, ← rank_mul_quasi r, ba] at this
    exact (sub_eq_zero.1 (by simpa using this)).symm
  have ent n : a * f (.single n 1) ∈ entire L := isClosed_entire.closure_subset <| Metric.mem_closure_iff.2 fun ε p => by
    obtain ⟨x, m, l⟩ := near (.single n 1) ε p
    exact ⟨x, m, by simpa [dist_eq_norm, mul_sub, ← mul_assoc, ab, ofEnt_single] using (rank_mul_le_right a _).trans_lt l⟩
  have e v : toJets (fun n => .mk _ (ent n)) v = a * f v := by
    obtain ⟨w, l⟩ := (eventually_width v).exists
    simp [map_eq_sum _ l, Finset.mul_sum, mul_assoc]
  refine ⟨fun n => .mk _ (ent n), ?_, fun ε p => ?_⟩
  · ext v; simp only [LinearMap.mem_ker, e]
    exact ⟨fun e => by simpa [← mul_assoc, ba] using congrArg (b * ·) e, by simp +contextual⟩
  · obtain ⟨n, l⟩ := (Metric.tendsto_nhds.1 (t.const_mul a) ε p).exists
    exact ⟨u n, by rwa [e, ← ab, ← dist_eq_norm']⟩

structure Presents (T : Kernels α) (P Q : Profile Z) (q : Const L) (j : ℕ → Entire L) (m : Entire L) : Prop where
  apart : q ⫫ T.frame
  scale : q * q = q
  protected le : P ≤ Q
  ker (v : Poly L) : toJets j v = 0 ↔ (q : L) • v ∈ T.K Q
  onto (ε : ℝ) : 0 < ε → ∃ u, ‖1 - toJets j (ofEnt u)‖ < ε
  idem : m * m = m
  rank : ‖q‖ * P.mass ≤ ‖(m : L)‖
  kills (v : Poly L) : v ∈ T.K P → m * toJets j v = 0

theorem Presents.copy (h : Presents T P Q q j m) (e : g • T.frame = T.frame) (f : g • q = q) : Presents T P Q q (g • j) (g • m) := by
  have mem P v : g • v ∈ T.K P ↔ v ∈ T.K P := ⟨fun m => by simpa using T.smul_mem (inv_smul_eq_iff.2 e.symm) m, T.smul_mem e⟩
  refine ⟨h.apart, h.scale, h.le, (MulAction.surjective g).forall.2 fun v => ?_, fun ε p => ?_, by rw [← smul_mul', h.idem], by simpa using h.rank,
    (MulAction.surjective g).forall.2 fun v k => ?_⟩
  · rw [← copy_toJets, smul_eq_zero_iff_eq, h.ker, ← mem]
    exact iff_of_eq (congrArg _ (by ext; simp [show g • (q : L) = q from congrArg Const.val f]))
  · obtain ⟨u, l⟩ := h.onto ε p
    exact ⟨g • u, by rwa [ofEnt_copy, ← copy_toJets, ← smul_one g, ← smul_sub, rank_smul]⟩
  · simpa [copy_toJets] using congrArg (g • ·) (h.kills v ((mem ..).1 k))

theorem exists_presents (R : Rules α κ) (l : P ≤ Q) (i : q * q = q) (one : ‖q‖ * Q.mass = 1) (p : q ⫫ R.frame) (a : (R.frame, q) ⫫ z) :
    ∃ j m, Presents R.T P Q q j m ∧ (j, m) ⫫ z := by
  let N P := (R.K P).comap (DistribSMul.toLinearMap Lᵐᵒᵖ (Poly L) (q : L))
  have le P : R.K P ≤ N P := fun _ => R.mul_mem (by apart)
  have rk P : Rk ⊤ (N P) = .ofReal (‖q‖ * P.mass) := by
    rw [← Gauge.map_left, ENNReal.ofReal_mul (by simp), ← R.T.rk_top]
    exact gauge_idem Rk ((Module.toModuleEnd Lᵐᵒᵖ (Poly L)).comp (Const.incl L).toRingHom)
      (fun a k => ⟨le_top, Submodule.map_le_iff_le_comap.2 fun _ => R.mul_mem (a := a) (by apart)⟩) p
  have top : width L ⌈Q.mass⌉₊ ⊔ R.K Q = ⊤ := top_unique <| (R.saturated Q).sup_of_field (fg_width _) <| by
    have := Rk.sup_left (width L ⌈Q.mass⌉₊) ⊤ (R.K Q)
    rw [sup_top_eq, R.T.rk_top, R.corank, min_eq_right (Nat.le_ceil _)] at this
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (this.symm.trans (add_zero _).symm)
  have : Module.Finite Lᵐᵒᵖ (Poly L ⧸ N Q) := ⟨(Submodule.map_mkQ_eq_top ..).2
    ((sup_comm ..).trans (top_unique (top.ge.trans (sup_le_sup_left (le Q) _)))) ▸ (fg_width _).map _⟩
  have := Saturated.isLat (Y := N Q) ((R.saturated Q).comap _)
  obtain ⟨e⟩ := IsLat.nonempty_equiv (A := L) (M := Poly L ⧸ N Q) (N := L) (by simp [rk, one])
  have ker : (e.toLinearMap ∘ₗ (N Q).mkQ).ker = N Q := by simp
  obtain ⟨j, k, onto⟩ := exists_onto R ((le Q).trans ker.ge) (e.surjective.comp (N Q).mkQ_surjective)
  rw [ker] at k
  obtain ⟨t, -, s⟩ := saturated_iff_img.1 (Rk.closed_closure ((R.K P).map (toJets j)))
  obtain ⟨r, -, rt, ⟨x, d⟩, -⟩ := exists_projection t
  have big := Rk.anti_right (X := ⊤) (sup_le (le P) (k.le.trans (Submodule.comap_mono (R.T.anti l))))
  rw [rk, ← Submodule.comap_map_eq, ← Gauge.map_left, ← Gauge.closure_right, s] at big
  replace big := big.trans (Rk.mono_left le_top)
  rw [Rk_top_img, rkOf_field, ENNReal.ofReal_le_ofReal_iff (by simpa using GaussianFoundations.Laurent.rank_le_one t)] at big
  have h : Presents R.T P Q q j (1 - r) := by
    refine ⟨p, i, l, fun v => SetLike.ext_iff.1 k v, onto, IsIdempotentElem.one_sub (CSubring.Ty.ext ?_), ?_, fun v m => ?_⟩
    · rw [CSubring.Ty.coe_mul]; nth_rw 2 [d]; rw [← mul_assoc, rt, d]
    · have := norm_sub_norm_le (1 : L) r
      have := d ▸ rank_mul_le_left t x
      simp_all only [norm_one, CSubring.Ty.coe_sub, CSubring.Ty.coe_one]; linarith
    · obtain ⟨y, e⟩ := mem_img.1 (s.le (Rk.le_closure _ (Submodule.mem_map_of_mem m)))
      simp [e, ← mul_assoc, sub_mul, rt]
  obtain ⟨g, e, a⟩ := a.exists_copy (j, 1 - r)
  exact ⟨_, _, h.copy (congrArg Prod.fst e) (congrArg Prod.snd e), a⟩

end QuaternionForms.Global.Charts.Jets
