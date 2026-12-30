import Gln.GaussianModel.QuaternionForms.Rings.Weierstrass.OneVariable

noncomputable section
namespace QuaternionForms
open Function MvPowerSeries RingFiltration
open scoped PowerSeries

variable {B B' Z κ σ τ : Type} [Ring B] [Ring B'] [Ring Z] [Fintype κ] [Fintype σ] {ξ a q : σ → MvPowerSeries τ B} {e r : κ → B}
  {ι : κ → MvPowerSeries τ B} {F : RingFiltration B} {n N : ℕ}

theorem Series.koszul_sum {a : σ → Z} (c : ∀ i j, Commute (a i) (a j)) (q : σ → Z) (h : σ → σ → Z) :
    ∑ i, a i * (q i - ∑ j, a j * (h i j - h j i)) = ∑ i, a i * q i := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, sub_eq_self, sub_eq_zero]
  rw [Finset.sum_comm]; simp only [(c _ _).left_comm]

namespace RingFiltration

theorem exists_quotient (F : RingFiltration B) (n : ℕ) : ∃ (B' : Type) (_ : Ring B') (π : B →+* B'), Surjective π ∧ ∀ b, π b = 0 ↔ b ∈ F n :=
  let J := TwoSidedIdeal.mk' (F n : Set B) (zero_mem _) add_mem neg_mem (F.mul_left · _) (F.mul_right · _)
  ⟨_, inferInstance, J.ringCon.mk', Quotient.mk_surjective, fun _ => J.ringCon.eq.trans ((J.mem_iff _).symm.trans (by simp [J]))⟩

theorem C_mem {b} (h : b ∈ F n) : C b ∈ F.series τ n := by classical exact mem_series.2 fun m => by rw [coeff_C]; split <;> simp [h]

theorem Complete.series (c : F.Complete) (τ : Type) : (F.series τ).Complete where
  eq_zero h := ext fun m => c.eq_zero fun n => mem_series.1 (h n) m
  exists_limit a h := by
    choose b l using fun m => c.exists_limit (coeff m <| a ·) fun n => mem_series.1 (h n) m
    exact ⟨b, fun n => mem_series.2 (l · n)⟩

theorem Complete.solve {α β : Type} (c : F.Complete) (L : (α → B) →+ β → B) (l : ∀ n y, (∀ i, y i ∈ F n) → ∀ j, L y j ∈ F n) (x : β → B)
    (step : ∀ n y, (∀ j, x j - L y j ∈ F n) → ∃ w, (∀ i, w i ∈ F n) ∧ ∀ j, x j - L y j - L w j ∈ F (n + 1)) : ∃ y, ∀ j, x j = L y j := by
  choose! w m k using step
  obtain ⟨y, s⟩ : ∃ y : ℕ → α → B, ∀ n, y (n + 1) = y n + w n (y n) := ⟨Nat.rec 0 fun n y => y + w n y, fun _ => rfl⟩
  have h (n) : ∀ j, x j - L (y n) j ∈ F n := by
    induction n with | zero => exact fun _ => F.zero _ | succ n i => simpa [s, sub_sub] using k n _ i
  choose b e using fun i => c.exists_limit (y · i) fun n => by simpa [s] using m n _ (h n) i
  exact ⟨b, fun j => sub_eq_zero.1 (c.eq_zero fun n => by simpa using sub_mem (h n j) (l n (b - y n) (e · n) j))⟩

end RingFiltration

namespace IsWeierstrass

theorem map (h : IsWeierstrass ξ e ι) (φ : B →+* B') :
    IsWeierstrass (fun i => MvPowerSeries.map φ (ξ i)) (fun j => φ (e j)) fun j => MvPowerSeries.map φ (ι j) := fun D _ ψ => h D (ψ.comp φ)

theorem self (h : IsWeierstrass ξ e ι) : MvDivision C ξ e ι := h B (.id B)

theorem free_mod (h : IsWeierstrass ξ e ι) (m : ∑ i, ξ i * q i + ∑ j, ι j * C (r j) ∈ F.series τ N) :
    (∀ j, e j * r j ∈ F N) ∧ ∑ i, ξ i * q i ∈ F.series τ N := by
  obtain ⟨D, _, π, -, k⟩ := F.exists_quotient N
  have z : MvPowerSeries.map π _ = 0 := ext fun n => (k _).2 (mem_series.1 m n)
  have f (j) : e j * r j ∈ F N := (k _).1 <| map_mul π .. ▸ (h D π).free (π <| r ·)
    (mem_iSup_img.2 ⟨fun i => -(q i).map π, by simpa [add_eq_zero_iff_eq_neg'] using z⟩) j
  exact ⟨f, (add_mem_cancel_right (h.self.sum_idem r ▸ sum_mem fun j _ => mul_left _ (C_mem (f j)) _)).1 m⟩

theorem koszul_mod (h : IsWeierstrass ξ e ι) (m : ∑ i, ξ i * q i ∈ F.series τ N) :
    ∃ k : σ → σ → MvPowerSeries τ B, ∀ i, q i - ∑ j, ξ j * (k i j - k j i) ∈ F.series τ N := by
  obtain ⟨D, _, π, s, k⟩ := F.exists_quotient N
  have z (f) : f ∈ F.series τ N ↔ f.map π = 0 := by simp [mem_series, MvPowerSeries.ext_iff, k]
  obtain ⟨k, l⟩ := (h D π).koszul (fun i => (q i).map π) (by simpa [z] using m)
  obtain ⟨k, rfl⟩ := (show Surjective (MvPowerSeries.map (σ := τ) π) from s.comp_left).comp_left.comp_left k
  exact ⟨k, fun i => by simp [z, l]⟩

theorem koszul_graded (h : IsWeierstrass ξ e ι) (l : ∀ i, q i ∈ F.series τ n) (m : ∑ i, ξ i * q i ∈ F.series τ N) :
    ∃ k : σ → σ → MvPowerSeries τ B, (∀ i j, k i j ∈ F.series τ n) ∧ ∀ i, q i - ∑ j, ξ j * (k i j - k j i) ∈ F.series τ N := by
  obtain ⟨D, _, φ, u, w, eu, ew, d, s⟩ : ∃ (D : Type) (_ : Ring D) (φ : B →+* D) (u w : D →+* B), u.comp φ = .id B ∧ w.comp φ = .id B ∧ (∀ x, u x - w x ∈ F n) ∧
      ∀ b ∈ F n, ∃ x, u x = b ∧ w x = 0 := by
    obtain ⟨D, _, π, -, k⟩ := F.exists_quotient n
    let P := (π.comp (.fst B B)).eqLocus (π.comp (.snd B B))
    exact ⟨P, inferInstance, ((RingHom.id B).prod (.id B)).codRestrict P fun _ => rfl, .comp (.fst B B) P.subtype, .comp (.snd B B) P.subtype, rfl, rfl,
      fun x => (k _).1 (map_sub π .. ▸ sub_eq_zero.2 x.2), fun b m => ⟨⟨(b, 0), by simpa [P, k]⟩, rfl, rfl⟩⟩
  replace eu (f : MvPowerSeries τ B) : (f.map φ).map u = f := ext fun _ => DFunLike.congr_fun eu _
  replace ew (f : MvPowerSeries τ B) : (f.map φ).map w = f := ext fun _ => DFunLike.congr_fun ew _
  let G : RingFiltration D := ⟨fun n => (F n).comap u ⊓ (F n).comap w, fun _ => ⟨F.zero _, F.zero _⟩, fun _ _ l _ m => ⟨F.anti l m.1, F.anti l m.2⟩,
    fun p q => by simpa using And.intro (F.mul p.1 q.1) (F.mul p.2 q.2)⟩
  have z (f) : f ∈ G.series τ N ↔ f.map u ∈ F.series τ N ∧ f.map w ∈ F.series τ N := by simp [mem_series, G, forall_and]
  obtain ⟨p, pu, pw⟩ : ∃ p : σ → MvPowerSeries τ D, (∀ i, (p i).map u = q i) ∧ ∀ i, (p i).map w = 0 := by
    choose p a b using fun i m => s _ (mem_series.1 (l i) m)
    exact ⟨p, fun i => funext (a i), fun i => funext (b i)⟩
  obtain ⟨k, t⟩ := (h.map φ).koszul_mod (q := p) ((z _).2 (by simpa [eu, ew, pu, pw]))
  refine ⟨fun i j => (k i j).map u - (k i j).map w, fun i j => mem_series.2 fun _ => d _, fun i => ?_⟩
  convert sub_mem ((z _).1 (t i)).1 ((z _).1 (t i)).2 using 1
  simp [eu, ew, pu, pw, mul_sub]; abel

theorem close (k : ∀ i, a i - ξ i ∈ F.series τ 1) (l : ∀ i, q i ∈ F.series τ n) : ∑ i, a i * q i - ∑ i, ξ i * q i ∈ F.series τ (n + 1) := by
  rw [← Finset.sum_sub_distrib, add_comm]; exact sum_mem fun i _ => sub_mul (a i) .. ▸ RingFiltration.mul _ (k i) (l i)

theorem span_step (h : IsWeierstrass ξ e ι) (k : ∀ i, a i - ξ i ∈ F.series τ 1) {f} (m : f ∈ F.series τ n) :
    ∃ (q : σ → MvPowerSeries τ B) (r : κ → B), (∀ i, q i ∈ F.series τ n) ∧ (∀ j, r j ∈ F n) ∧ f - (∑ i, a i * q i + ∑ j, ι j * C (r j)) ∈ F.series τ (n + 1) := by
  obtain ⟨r, s⟩ := h.self.span f
  obtain ⟨q, s⟩ := mem_iSup_img.1 s
  obtain rfl := eq_add_of_sub_eq s
  obtain ⟨x, l⟩ := h.koszul_mod (h.free_mod m).2
  refine ⟨_, _, l, (h.free_mod m).1, ?_⟩
  rw [h.self.sum_idem, add_sub_add_right_eq_sub, sub_mem_comm_iff, ← Series.koszul_sum h.self.comm q x]; exact close k l

theorem free_step (h : IsWeierstrass ξ e ι) (k : ∀ i, a i - ξ i ∈ F.series τ 1) (l : ∀ i, q i ∈ F.series τ n)
    (m : ∑ i, a i * q i + ∑ j, ι j * C (r j) ∈ F.series τ (n + 1)) : (∀ j, e j * r j ∈ F (n + 1)) ∧
    ∃ x : σ → σ → MvPowerSeries τ B, (∀ i j, x i j ∈ F.series τ n) ∧ ∀ i, q i - ∑ j, a j * (x i j - x j i) ∈ F.series τ (n + 1) := by
  obtain ⟨f, m⟩ := h.free_mod (q := q) (r := r) (F := F) (N := n + 1) (by convert sub_mem m (close k l) using 1; abel)
  obtain ⟨x, s, t⟩ := h.koszul_graded l m
  exact ⟨f, x, s, fun i => by simpa using sub_mem (t i) (close k fun j => sub_mem (s i j) (s j i))⟩

theorem approx_span (h : IsWeierstrass ξ e ι) (k : ∀ i, a i - ξ i ∈ F.series τ 1) {f} {n : ℕ} (m : f ∈ F.series τ n) (N : ℕ) :
    ∃ (q : σ → MvPowerSeries τ B) (r : κ → B), (∀ i, q i ∈ F.series τ n) ∧ (∀ j, r j ∈ F n) ∧
      f - (∑ i, a i * q i + ∑ j, ι j * C (r j)) ∈ F.series τ N := by
  induction N with
  | zero => exact ⟨0, 0, by simp [RingFiltration.zero]⟩
  | succ N i =>
    obtain l | l := lt_or_ge N n
    · exact ⟨0, 0, by simpa using (F.series τ).anti l m⟩
    obtain ⟨q, r, s, t, m⟩ := i
    obtain ⟨q', r', s', t', m⟩ := h.span_step k m
    refine ⟨q + q', r + r', fun i => add_mem (s i) ((F.series τ).anti l (s' i)), fun j => add_mem (t j) (F.anti l (t' j)), ?_⟩
    convert m using 1; simp [mul_add, Finset.sum_add_distrib]; abel

theorem approx_free (h : IsWeierstrass ξ e ι) (comm : ∀ i j, Commute (a i) (a j)) (k : ∀ i, a i - ξ i ∈ F.series τ 1)
    {q : σ → MvPowerSeries τ B} {r : κ → B} {N : ℕ} (m : ∑ i, a i * q i + ∑ j, ι j * C (r j) ∈ F.series τ N) (j) : e j * r j ∈ F N := by
  suffices e j * r j ∈ F N ∧ ∃ p : σ → MvPowerSeries τ B, (∀ i, p i ∈ F.series τ N) ∧ ∑ i, a i * p i = ∑ i, a i * q i from this.1
  induction N with
  | zero => exact ⟨F.zero _, q, fun _ => RingFiltration.zero .., rfl⟩
  | succ N i =>
    obtain ⟨-, p, l, s⟩ := i ((F.series τ).anti N.le_succ m)
    obtain ⟨f, x, -, t⟩ := h.free_step k l (s ▸ m)
    exact ⟨f j, _, t, (Series.koszul_sum comm ..).trans s⟩

theorem perturb (h : IsWeierstrass ξ e ι) (c : F.Complete) (comm : ∀ i j, Commute (a i) (a j)) (k : ∀ i, a i - ξ i ∈ F.series τ 1) :
    MvDivision C a e ι := by
  refine ⟨⟨h.self.idem, h.self.mul, fun f => ?_, fun r m j => c.eq_zero fun N => ?_⟩, comm, fun q z => ?_⟩
  · obtain ⟨y, s⟩ := (c.series τ).solve (α := σ ⊕ κ) (β := Unit) (.mk' (fun y _ => ∑ i, a i * y (.inl i) + ∑ j, ι j * C (constantCoeff (y (.inr j))))
      fun _ _ => funext fun _ => by simp [mul_add, Finset.sum_add_distrib]; abel)
      (fun n y m _ => (F.series τ n).add_mem (sum_mem fun _ _ => mul_left _ (m _) _) (sum_mem fun _ _ => mul_left _ (C_mem (mem_series.1 (m _) 0)) _)) (fun _ => f)
      fun n y m => let ⟨q, r, s, t, m⟩ := h.span_step k (m ()); ⟨Sum.elim q (C <| r ·), Sum.rec s (C_mem <| t ·), fun _ => by simpa using m⟩
    exact ⟨_, mem_iSup_img.2 ⟨_, sub_eq_of_eq_add (s ())⟩⟩
  · obtain ⟨q, m⟩ := mem_iSup_img.1 m
    exact h.approx_free comm k (q := -q) (by simp [m]) j
  obtain ⟨y, s⟩ := (c.series τ).solve (α := σ × σ) (.mk' (fun y i => ∑ j, a j * (y (i, j) - y (j, i)))
    fun _ _ => funext fun _ => by simp [add_sub_add_comm, mul_add, Finset.sum_add_distrib])
    (fun n y m _ => (F.series τ n).sum_mem fun _ _ => mul_left _ (sub_mem (m _) (m _)) _) q fun n y m =>
      let ⟨_, x, s, t⟩ := h.free_step (r := 0) k m (by simp [Series.koszul_sum comm q fun i j => y (i, j), z]); ⟨fun i => x i.1 i.2, fun _ => s _ _, t⟩
  exact ⟨fun i j => y (i, j), s⟩

end IsWeierstrass

theorem division_iff {a : B⟦X⟧} {ι : κ → B⟦X⟧} : Division a e ι ↔ MvDivision C (fun _ : Unit => a) e ι :=
  ⟨fun h => ⟨by rw [iSup_const]; exact h.1, by simp, fun q z => ⟨0, fun _ => by simpa using h.regular (f := q ()) (by simpa using z)⟩⟩,
    fun h => ⟨by rw [← iSup_const (ι := Unit) (a := img a)]; exact h.1, fun {f} z => by simpa [Unique.forall_iff] using h.koszul (fun _ => f) (by simpa)⟩⟩

theorem Division.perturb {a b : B⟦X⟧} {e : κ → B} {ι : κ → B⟦X⟧} {m : ℕ} (h : Division a e ι) (d : a ∣ .X ^ m) {F : RingFiltration B} (c : F.Complete)
    (k : ∀ n, PowerSeries.coeff n (b - a) ∈ F 1) : Division b e ι :=
  division_iff.2 (IsWeierstrass.perturb (ξ := fun _ => a) (fun _ _ φ => division_iff.1 (h.map_of_dvd φ d)) c (by simp)
    fun _ => mem_series.2 fun n => PowerSeries.coeff_def (R := B) (s := n) rfl ▸ k _)

end QuaternionForms
