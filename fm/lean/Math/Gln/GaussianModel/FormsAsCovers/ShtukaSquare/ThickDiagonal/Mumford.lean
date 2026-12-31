import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Fibre

noncomputable section
namespace FormsAsCovers.Blur.Diagonal.Fibre
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Square
open QuaternionForms hiding red ulim
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {A : Set (Label n)} {t a t₀ : ℝ} {x z : S.R} {D E : ℝ × ℝ}
  {𝔞 𝔯 : ℝ × ℝ → Set S.R} (K : Fibre S)

local notation "Θ" a:max => Square.theta S (a, 0)

theorem theta_add (a b : ℝ) : Θ (a + b) = Θ a * Θ b := by simp [theta, AddChar.map_add_eq_mul]
theorem theta_mem (p : 0 ≤ a) : Θ a ∈ S.sec (a, 0) := (IsDenom.theta (D := (a, 0)) ⟨p, le_rfl⟩).mem

theorem nearly_of_mem (h : ∀ D, 𝔞 D ⊆ S.eqns A 1 D) (m : z ∈ S.multiples 𝔞 E) : S.Nearly A 1 0 z :=
  (AddSubgroup.closure_le (S.vanishing A 1)).2 (by rintro _ ⟨D, f, x, b, y, rfl⟩; exact (h D x).2.mul_right (S.poly_mem y)) m

theorem nearly_cancel (d : S.IsDenom D x) (h : S.Nearly A 1 0 (x * z)) : S.Nearly A 1 0 z := let ⟨_, p, e⟩ := d.inv; by simpa [← mul_assoc, e] using h.mul_left p

variable (S) in
def _root_.FormsAsCovers.Blur.Diagonal.Square.HasDegreeHalving (A : Set (Label n)) : Prop := ∃ N > (0 : ℝ), ∃ Z : Set S.R, Z.Finite ∧
  (∀ a b, 1 / 4 * N < a → 0 < b → S.G (S.im (Θ (1 / 4 * N)) (a + N, b)) (⨆ s ∈ Z, S.im s (a + 1 / 4 * N, b)) = 0) ∧
    ∃ D : ℝ × ℝ, D.1 ≤ 1 / 4 * N ∧ ∃ E σ s₀, (∀ f, Commute s₀ f) ∧
    S.IsDenom E σ ∧ S.IsDenom (E + (N, 0) - D) s₀ ∧ ∀ s ∈ Z, s ∈ S.sec (N, 0) ∧ ∃ b ∈ S.sec D, S.Nearly A 1 0 (σ * s - s₀ * b)

theorem _root_.FormsAsCovers.Blur.Diagonal.Square.HasMonomials.hasTrade (h : S.HasMonomials) : ∃ β ∈ 𝓝 (1 : Label n), ∀ A ⊆ β, S.HasDegreeHalving A := by
  refine (exists_scalar_identity h (w := 1 / 4) (by simp) true).imp fun β k => ⟨k.1, fun A sub => ?_⟩
  obtain ⟨N, ⟨Z, fin, gen, D, l, E, σ, s₀, comm, d, d₀, trade⟩, pos⟩ := ((k.2 1).and (eventually_gt_atTop 0)).exists
  simp only [bidegree, Bool.cond_true, Prod.smul_mk, nsmul_eq_mul (α := ℝ), mul_one, MulZeroClass.mul_zero] at d₀ trade
  exact ⟨N, by positivity, Z, fin, gen, D, l.1, E, σ, s₀, comm, d, d₀, fun s m => ⟨(trade s m).1, (trade s m).2.imp fun _ x => ⟨x.1, x.2.subset sub⟩⟩⟩

def Onto (𝔞 : ℝ × ℝ → Set S.R) (t₀ : ℝ) : Prop := ∀ a ≥ 0, K.G (K.Γ (a + t₀)) ((K.Γ t₀).map (K.act (Θ a)) ⊔ K.span 𝔞 (a + t₀)) = 0

variable {K} (flat : K.IsFlat)
include flat

theorem IsFlat.lower (sub : ∀ D, 𝔞 D ⊆ S.sec D) (h : ∀ a ≥ 0, ∀ η > 0, ∃ E, ∃ σ ∈ S.sec E, (∀ D z, σ * z ∈ S.multiples 𝔞 (E + D) → z ∈ 𝔯 D) ∧
      K.G ((K.Γ (a + t₀)).map (K.act σ)) ((K.Γ t₀).map (K.act (σ * Θ a)) ⊔ K.span 𝔞 (E.1 + (a + t₀))) < η) (m : x ∈ S.sec D) (l : t₀ < t) (pa : 0 ≤ a) :
    K.G ((K.Γ (a + t - D.1)).map (K.act x)) ((K.span (fun E => {z | z ∈ S.sec E ∧ ∃ τ ∈ S.poly, x * τ - Θ a * z ∈ 𝔯 ((a, 0) + E)}) t).map (K.act (Θ a)) ⊔
      K.span (fun E => S.sec E ∩ 𝔯 E) (a + t)) = 0 := by
  obtain z | pos := le_or_gt (a + t - D.1) 0
  · simp [K.eq_bot z]
  obtain ⟨u, pu, lu⟩ := exists_between (lt_min pos (sub_pos.2 l))
  obtain ⟨c, pc, ec⟩ : ∃ c ≥ 0, c + u = a + t - D.1 := ⟨_, sub_nonneg.2 (lt_min_iff.1 lu).1.le, sub_add_cancel ..⟩
  replace lu := (lt_min_iff.1 lu).2
  refine ec ▸ K.G.zero_trans (K.map_zero (flat.generate (D := (c, 0)) ⟨pc, le_rfl⟩ pu) x) ?_
  simp only [mul, Submodule.map_iSup, Gauge.iSup_eq_zero, ← map_mul]
  refine fun s ⟨ms, _⟩ => nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_)
  have pv := S.vol_pos
  obtain ⟨δ, pδ, lt, small⟩ : ∃ δ > 0, δ < u ∧ S.vol * u ^ S.d - (1 - δ) * (S.vol * (u - δ) ^ S.d) < ε :=
    ((eventually_lt_nhds pu).and ((Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by simpa))).exists_gt
  obtain ⟨E, σ, mσ, cancel, near⟩ := h (a + (t - u + δ - t₀)) (by linarith) (.ofReal (δ * (S.vol * δ ^ S.d))) (by positivity)
  let 𝔟 (D) := 𝔞 D ∪ {f | D = E + (a, 0) ∧ f = σ * Θ a}
  obtain ⟨b, τ, mτ, k, big⟩ := flat.solve (𝔞 := 𝔟) (by rintro _ f (k | ⟨rfl, rfl⟩); exacts [sub _ k, S.mul_mem mσ (theta_mem pa)]) (S.mul_mem mσ (S.mul_mem m ms)) pδ <| by
    refine near.trans_le' (K.G.mono ((K.map_mul ..).trans_le (Submodule.map_mono ((K.map_le (S.mul_mem m ms) δ).trans_eq (by congr 1; dsimp; linarith)))) (sup_le ?_ ?_))
    · rw [theta_add, ← mul_assoc, map_mul]
      exact (Submodule.map_mono (K.map_le (theta_mem (by linarith)) _)).trans (K.le_span (𝔞 := 𝔟) (.inr ⟨rfl, rfl⟩) (by dsimp; linarith))
    · exact (K.span_mono (𝔟 := 𝔟) fun _ _ => Set.subset_union_left).trans_eq (by congr 1; dsimp; linarith)
  obtain ⟨_, ⟨z, mz, rfl⟩, e, rel, eq⟩ := AddSubgroup.mem_sup.1 <|
    (AddSubgroup.closure_le ((S.sec (D + (c, 0) + (δ, b) - (a, 0))).map (.mulLeft (σ * Θ a)) ⊔ S.multiples 𝔞 (E + (D + (c, 0) + (δ, b))))).2 (by
      rintro _ ⟨_, f, k | ⟨rfl, rfl⟩, b, mb, rfl⟩
      exacts [AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨_, f, k, b, add_assoc E .. ▸ mb, rfl⟩),
        AddSubgroup.mem_sup_left ⟨b, by rwa [add_assoc E, add_sub_add_left_eq_sub] at mb, rfl⟩]) k
  replace rel := cancel _ (x * s * τ - Θ a * z) (by rwa [mul_sub, ← mul_assoc σ, ← mul_assoc σ (Θ a), ← eq, AddMonoidHom.coe_mulLeft, add_sub_cancel_left])
  have le : (K.Γ (u - δ)).map (K.act τ) ≤ K.Γ u := by simpa using K.map_le mτ (u - δ)
  refine ((K.G.anti_right ?_).trans (K.G.map_le _ _ ((K.Γ (u - δ)).map (K.act τ)))).trans ?_
  · rintro _ ⟨_, ⟨ξ, mξ, rfl⟩, rfl⟩
    refine Submodule.mem_sup.2 ⟨_, ⟨_, K.le_span (f := z) (D := D + (c, 0) + (δ, b) - (a, 0)) ?_ (by dsimp; linarith) ⟨ξ, mξ, rfl⟩, rfl⟩, _,
      K.le_span (f := x * s * τ - Θ a * z) (D := D + (c, 0) + (δ, b)) ?_ (by dsimp; linarith) ⟨ξ, mξ, rfl⟩, by simp [← mul_smul, ← add_smul]⟩
    · exact ⟨mz, _, S.poly_mem (S.mul_mem ms mτ), by rwa [add_sub_cancel, ← mul_assoc]⟩
    · exact ⟨sub_mem (S.mul_mem (S.mul_mem m ms) mτ) (by simpa only [add_sub_cancel] using S.mul_mem (theta_mem pa) mz), rel⟩
  · refine (ENNReal.add_le_add_iff_right (K.ne_top (Y := ⊥) le)).1 ?_
    grw [K.G.add_of_le le bot_le, K.len_eq pu, ← big _ (sub_pos.2 lt), zero_add, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add_le]
    exact ENNReal.ofReal_le_ofReal (by linarith)

theorem IsFlat.lower_of_onto (sub : ∀ D, 𝔞 D ⊆ S.eqns A 1 D) (h : K.Onto 𝔞 t₀) (m : x ∈ S.sec D) (l : t₀ < t) (pa : 0 ≤ a) :
    K.G ((K.Γ (a + t - D.1)).map (K.act x))
      ((K.span (fun E => {z | z ∈ S.sec E ∧ ∃ q ∈ S.poly, S.Nearly A 1 0 (z - x * q)}) t).map (K.act (Θ a)) ⊔ K.span 𝔞 (a + t)) = 0 := by
  have one (t) : (K.Γ t).map (K.act 1) = K.Γ t := by ext; simp
  refine K.G.zero_trans (flat.lower (𝔯 := (S.multiples 𝔞 ·)) (fun D _ m => (sub D m).1) (fun a p η q => ⟨0, 1, S.one_mem, by simp, by simpa [one, h a p]⟩) m l pa)
    (K.G.eq_zero (sup_le_sup (Submodule.map_mono (K.span_mono ?_)) (iSup_le fun _ => iSup₂_le fun _ m => K.multiples_le m.2 _)))
  obtain ⟨-, ρ, pρ, inv⟩ := IsDenom.theta (S := S) (D := (a, 0)) ⟨pa, le_rfl⟩
  refine fun E _ z ⟨m, τ, p, k⟩ => ⟨m, _, S.poly.mul_mem p pρ, ?_⟩
  have := (nearly_of_mem sub k).neg.mul_right pρ
  rwa [neg_sub, sub_mul, (theta_comm _ z).eq, mul_assoc, (theta_comm _ ρ).eq, inv, mul_one, mul_assoc] at this

theorem IsFlat.exists_onto (h : S.HasDegreeHalving A) : ∃ t₀ > 0, K.Onto (S.eqns A 1) t₀ := by
  classical
  obtain ⟨N, pos, Z, fin, gen, D, l, E₀, σ₀, s₀, comm, d, d₀, trade⟩ := h
  let ℓ (t) := ⨅ (E) (σ) (_ : S.IsDenom E σ), K.G ((K.Γ t).map (K.act σ)) (K.ideal A (E.1 + t))
  have le {E σ t t'} (d : S.IsDenom E σ) (e : E.1 + t = t') : ℓ t ≤ K.G ((K.Γ t).map (K.act σ)) (K.ideal A t') := iInf₂_le_of_le E σ (iInf_le_of_le d (e ▸ le_rfl))
  have mono : Monotone ℓ := fun a t l => le_iInf₂ fun E σ => le_iInf fun d => (le (d.mul (.theta (D := (t - a, 0)) ⟨sub_nonneg.2 l, le_rfl⟩)) (by dsimp; ring)).trans
    (K.G.mono_left ((K.map_mul ..).trans_le (Submodule.map_mono (by simpa using K.map_le (theta_mem (sub_nonneg.2 l)) a))))
  have one (t) : (K.Γ t).map (K.act 1) = K.Γ t := by ext; simp
  have step (a) (p : 1 / 4 * N < a) : ℓ (a + N) ≤ ℓ (D.1 + (a + 1 / 4 * N)) := le_iInf₂ fun E σ => le_iInf fun dσ => by
    have dΘ := IsDenom.theta (S := S) (D := (1 / 4 * N, 0)) ⟨show 0 ≤ 1 / 4 * N by positivity, le_rfl⟩
    have zero : K.G ((K.Γ (a + N)).map (K.act (Θ (1 / 4 * N)))) (K.mul Z (K.Γ (a + 1 / 4 * N))) = 0 := by
      have := flat.tendsto (X := {((1 / 4 * N, 0), Θ (1 / 4 * N))}) (Y := fin.toFinset.image (((N : ℝ), 0), ·)) (a + N + 1 / 4 * N) (by simpa using dΘ.mem)
        (Finset.forall_mem_image.2 fun s m => (trade s (by simpa using m)).1)
      simp only [Finset.iSup_singleton, Finset.iSup_finset_image, Set.Finite.mem_toFinset, sub_zero, Prod.mk_sub_mk, add_sub_cancel_right,
        show a + N + 1 / 4 * N - N = a + 1 / 4 * N by ring] at this
      exact ((ENNReal.toReal_eq_zero_iff _).1 (tendsto_nhds_unique this (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun b q => by
        simp only [gen a b p q, ENNReal.toReal_zero, zero_div])))).resolve_right (K.ne_top (K.map_le dΘ.mem _))
    grw [le (t' := E.1 + (E₀.1 + (a + N + 1 / 4 * N))) ((dσ.mul d).mul dΘ) (by dsimp; ring), K.map_mul, K.G.triangle, K.map_zero zero, zero_add,
      ← K.G.map_le (K.act s₀) _ (K.ideal A (E.1 + (D.1 + (a + 1 / 4 * N))))]
    refine ((K.G.mono_left ?_).trans (K.G.sup_self ..).le).trans (K.G.anti_right ((K.map_ideal d₀.mem _).trans_eq (by congr 1; dsimp; ring)))
    simp only [mul, Submodule.map_iSup, iSup_le_iff, ← map_mul]
    rintro s m _ ⟨ξ, x, rfl⟩
    obtain ⟨ms, b, mb, near⟩ := trade s m
    exact Submodule.mem_sup.2 ⟨_, ⟨_, K.smul_mem mb x, rfl⟩, _, K.le_span (𝔞 := S.eqns A 1)
      ⟨S.mul_mem dσ.mem (sub_mem (S.mul_mem d.mem ms) (by simpa using S.mul_mem d₀.mem mb)), near.mul_left (S.poly_mem dσ.mem)⟩ (by dsimp; ring) ⟨ξ, x, rfl⟩,
      by simp [← mul_smul, ← add_smul, (comm σ).eq, mul_sub, mul_assoc]⟩
  have bound (t) : ℓ t ≤ ℓ (2 * N) := by
    obtain ⟨k, le⟩ := Archimedean.arch t (half_pos pos)
    induction k generalizing t with
    | zero => exact mono (le.trans (by rw [zero_smul]; positivity))
    | succ k i => exact (le_or_gt t (2 * N)).elim (mono ·) fun big => (sub_add_cancel t N ▸ step (t - N) (by linarith)).trans (i _ (by rw [succ_nsmul] at le; linarith))
  refine ⟨2 * N + 1, by positivity, fun a pa => ?_⟩
  have := flat.lower (𝔞 := S.eqns A 1) (𝔯 := fun _ => {z | S.Nearly A 1 0 z}) (fun _ _ => And.left) (fun a pa η p => ?_) S.one_mem (lt_add_one (2 * N : ℝ)) pa
  · rw [one, Prod.fst_zero, sub_zero] at this
    exact K.G.zero_trans this (K.G.eq_zero (sup_le_sup_right (Submodule.map_mono (K.span_le (fun _ _ => And.left) _)) _))
  have near := (bound (a + 2 * N)).trans_lt (ENNReal.lt_add_right (ne_top_of_le_ne_top (K.ne_top (K.map_le S.one_mem _)) (le .one rfl)) p.ne')
  obtain ⟨E, near⟩ := iInf_lt_iff.1 near; obtain ⟨σ, near⟩ := iInf_lt_iff.1 near; obtain ⟨d, near⟩ := iInf_lt_iff.1 near
  refine ⟨E, σ, d.mem, fun _ _ m => nearly_cancel d (nearly_of_mem (fun _ => le_rfl) m), lt_of_add_lt_add_left (near.trans_le' ?_)⟩
  grw [le (d.mul (.theta (D := (a, 0)) ⟨pa, le_rfl⟩)) (add_assoc ..)]
  exact (K.G.sup_left ..).ge.trans (K.G.mono_left (sup_le ((K.map_mul ..).trans_le (Submodule.map_mono (K.map_le (theta_mem pa) _))) le_rfl))

theorem IsFlat.mumford (onto : K.Onto (S.eqns A 1) t₀) (pos : 0 < t₀) {t₁} (l : t₀ + 1 ≤ t₁) (k : t₁ < t) :
    K.G (K.ideal A t) (⨆ T, K.mul (S.eqns A 1 (t₁, T)) (K.Γ (t - t₁))) = 0 := by
  let 𝔞 (D : ℝ × ℝ) := {f | f ∈ S.eqns A 1 D ∧ D.1 ≤ t₁}
  have low {t} (h : t ≤ t₁) : K.ideal A t ≤ K.span 𝔞 t := K.span_mono (𝔟 := 𝔞) fun D k f m => ⟨m, k.le.trans h⟩
  have main (N : ℕ) : ∀ a ≥ (0 : ℝ), a ≤ N + 1 → K.G (K.Γ (a + t₀)) ((K.Γ t₀).map (K.act (Θ a)) ⊔ K.span 𝔞 (a + t₀)) = 0 := by
    have base (a) (p : 0 ≤ a) (k : a ≤ 1) := K.G.zero_trans (onto a p) (K.G.eq_zero (sup_le_sup_left (low (by linarith)) _))
    induction N with
    | zero => simpa using base
    | succ N i =>
      refine fun a q k => (le_total a 1).elim (base a q) fun big => ?_
      obtain ⟨a, p, rfl⟩ := exists_nonneg_add_of_le big
      have x := K.mul_zero (i a p (by push_cast at k; linarith)) {s | s ∈ S.sec (1, 0) ∧ ∀ f, Commute s f}
      rw [add_assoc]
      refine K.G.zero_trans (K.G.zero_trans (flat.generate (D := (1, 0)) ⟨zero_le_one, le_rfl⟩ (by positivity)) x) ?_
      simp only [mul, Gauge.iSup_eq_zero, Submodule.map_sup, sup_eq_zero]
      refine fun s m => ⟨?_, K.G.eq_zero (le_sup_of_le_right ((Submodule.map_iSup ..).trans_le (iSup_mono fun D =>
        (K.map_comm (fun _ _ => m.2 _) _).trans_le (K.mul_mono le_rfl (add_sub_assoc 1 _ D.1 ▸ K.map_le m.1 _)))))⟩
      rw [← map_mul, (m.2 _).eq, map_mul]
      refine K.G.zero_trans (K.map_zero (K.G.zero_trans (K.G.eq_zero (K.map_le m.1 _)) (base 1 zero_le_one le_rfl)) _) (K.G.eq_zero ?_)
      rw [Submodule.map_sup, ← map_mul, add_left_comm 1, ← theta_add, add_comm 1 a]
      exact sup_le_sup_left (K.theta_span p _) _
  obtain ⟨a, p, rfl⟩ : ∃ a ≥ 0, a + t₁ = t := ⟨_, sub_nonneg.2 k.le, sub_add_cancel ..⟩
  refine K.G.zero_trans (Y := K.span 𝔞 (a + t₁)) (K.G.iSup_eq_zero.2 fun D => K.G.iSup_eq_zero.2 fun f => K.G.iSup_eq_zero.2 fun m => ?_)
    (K.G.iSup_eq_zero.2 fun D => (em (D.1 ≤ t₁)).elim (fun l => ?_) fun l => by simp [mul, 𝔞, l])
  · refine K.G.zero_trans (flat.lower_of_onto (𝔞 := 𝔞) (fun _ _ => And.left) (fun a p => main ⌊a⌋₊ a p (Nat.lt_floor_add_one a).le) m.1 (by linarith) p)
      (K.G.eq_zero (sup_le ((Submodule.map_mono ((K.span_mono ?_).trans (low le_rfl))).trans (K.theta_span p _)) le_rfl))
    exact fun _ _ z ⟨x, q, p, k⟩ => ⟨x, by simpa using k.add (m.2.mul_right p)⟩
  · exact K.G.zero_trans (flat.raise (D := D) (D' := (t₁, D.2)) (F' := S.eqns A 1 (t₁, D.2)) ⟨l, le_rfl⟩ k fun f m s x =>
      ⟨by simpa using S.mul_mem m.1.1 x, m.1.2.mul_right (S.poly_mem x)⟩) (K.G.eq_zero (le_iSup_of_le D.2 le_rfl))

end FormsAsCovers.Blur.Diagonal.Fibre
