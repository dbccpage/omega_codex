import Gln.GaussianModel.Varieties.Fibre.Cubic.TwistInvariance
import Gln.GaussianModel.Varieties.Fibre.Cubic.Jets

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Fibre
open RamanujanBound RamanujanBound.Variety Function Finset CategoryTheory Filter Topology TensorProduct Fam

variable {k σ : Type} [Field k] {X : Variety k} {x : X.System σ} {y z : σ} {Λ : ℕ → Type} [∀ t, Ring (Λ t)] [∀ t, Algebra k (Λ t)] [∀ t, BigLength (Λ t)]
  {𝒰 : Ultrafilter ℕ} {E F G : Fam x Λ 𝒰} [X.Projective] [Fintype σ] [LinearOrder σ] {ν : Fam x Λ 𝒰 → ℝ} {L : ℕ} {c : ℤ}

theorem shift {f : ℤ → ℝ} {s} (h : Tendsto f atTop (𝓝 s)) (c : ℤ) : Tendsto (fun b => f (b + c)) atTop (𝓝 s) := h.comp (tendsto_atTop_add_const_right _ c tendsto_id)

variable (E c) in
def Fam.eval (t) : (((E.val c).free x).tw (-c)).obj t ⟶ E.obj t :=
  let u := (E.obj t).fromFree (g := c • x.deg) .id
  ⟨⟨u.hom, fun h => u.mod.map_mem (show _ ∈ X.O.timesDeg _ (_ + -(c • x.deg)) by rw [← neg_smul]; exact h)⟩, u.comm⟩

variable (E c) in
def Fam.Generated : Prop := ∀ t, Submodule.span X.A (piece x (E.obj t) c : Set (E.obj t)) = ⊤

theorem Fam.generated_image : (image (E.eval c)).Generated c := fun t => eq_top_iff.2 fun m _ => by
  obtain ⟨v, rfl⟩ : ∃ v, (Rep.toImage (E.eval c t)).hom v = m := LinearMap.surjective_rangeRestrict _ m
  refine v.inductionOn (fun (f : X.A) q => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
  rw [← mul_one f, ← smul_eq_mul, ← smul_tmul', map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ((Rep.toImage (E.eval c t)).mod.map_mem (Mod.tmul_mem_times (M := X.O) (by simpa using X.one_mem) q)))

section
variable (D : Derivation k X.A X.A) (Q : Type) [AddCommGroup Q] [Module k Q]

def along : X.A ⊗[k] Q →+ X.A ⊗[k] Q := (D.toLinearMap.rTensor Q).toAddMonoidHom

theorem iterate_along (i f q) : (along D Q)^[i] (f ⊗ₜ q) = D^[i] f ⊗ₜ q :=
  (Semiconj.iterate_right (f := (· ⊗ₜ[k] q)) (ga := D) (gb := along D Q) (fun _ => rfl) i f).symm

theorem along_smul (f : X.A) (v) : along D Q (f • v) = f • along D Q v + D f • v :=
  v.inductionOn (fun g q => by simp [along, smul_tmul', add_tmul, mul_comm]) fun _ _ a b => by simp only [smul_add, map_add, a, b]; abel

theorem exists_lead (mem : ∀ g, ∀ f ∈ X.deg g, D f ∈ X.deg (g + x.deg)) {t j : ℕ} {Ω} (ι : Ω ⟶ (((E.val c).free x).tw (-c)).obj t)
    (h : ∀ v, ∀ i < j, E.eval c t ((along D _)^[i] (ι v)) = 0) : ∃ δ : Ω ⟶ (E.tw j).obj t, ∀ v, δ v = E.eval c t ((along D _)^[j] (ι v)) := by
  let π : X.A ⊗[k] (E.val c).obj t →ₗ[X.A] E.obj t := (E.eval c t).hom
  let i : Ω →ₗ[X.A] X.A ⊗[k] (E.val c).obj t := ι.hom
  let d := along D ((E.val c).obj t)
  let δ : Ω →ₗ[X.A] E.obj t := ⟨⟨fun v => π (d^[j] (i v)), by simp⟩, fun f v => (congrArg (π <| d^[j] ·) (i.map_smul f v)).trans (lead_smul D d (along_smul D _) π (h v) f)⟩
  refine ⟨⟨⟨δ, fun {g v} m => (E.eval c t).mod.map_mem ?_⟩, fun r v => .trans (congrArg π ?_) ((E.eval c t).comm r (d^[j] (i v)))⟩, fun _ => rfl⟩
  · refine Mod.times_induction (M := X.O) (P := fun v => d^[j] v ∈ X.O.timesDeg _ _) (ι.mod.map_mem m)
      (fun f h q => iterate_along D _ j f q ▸ Mod.tmul_mem_times (M := X.O) ?_ q) fun _ _ a b => by rw [iterate_map_add]; exact add_mem a b
    refine Nat.rec (by simpa using h) (fun j ih => ?_) j
    rw [iterate_succ_apply']
    convert mem _ _ ih using 2
    push_cast; module
  · exact (congrArg d^[j] (ι.comm r v)).trans <| Commute.iterate_left (f := d) (g := X.O.actTimes (Λ t) _ r)
      (fun v => v.inductionOn (fun _ _ => rfl) fun _ _ a b => by simp only [map_add, a, b]) j _

end

variable (H : IsCubic x y z)
include H

theorem Fam.Generated.eventually_tame (g : E.Generated c) {e : ℤ} (v : ∀ t, (E.tw e).obj t ⟶ G.obj t) (s : ∀ t, Surjective (v t).hom) {N : ℕ}
    (kill : ∀ t (m : G.obj t), x.val z ^ N • m = 0) : (∃ s, Tendsto G.dim atTop (𝓝 s)) ∧ ∀ n, ∀ ε > 0, ∀ᶠ b in atTop, G.Tame y b n ε := by
  obtain ⟨n, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := .span (.range x.val)) (J := .span {x.val y, x.val z ^ N})
    (Ideal.span_le.2 <| Set.range_subset_iff.2 fun j => by
      by_cases e : j = y
      · exact Ideal.le_radical (Ideal.subset_span (by simp [e]))
      · exact ⟨3 * N, Ideal.mem_of_dvd _ (pow_mul (x.val j) .. ▸ pow_dvd_pow_of_dvd (H.cube e) N) (Ideal.subset_span (by simp))⟩) (IsNoetherian.noetherian _)
  have onto (b) (h : c - e + n ≤ b) := G.dim_eq_null y b fun t m hm => by
    suffices m ∈ (G.mul y t).hom.range from have ⟨w, h, e⟩ := exists_lift _ hm this; ⟨w, by simpa using (piece_tw x (G.obj t) _ _).le h, e⟩
    obtain ⟨m, hm', rfl⟩ := exists_lift (v t) hm (s t m)
    obtain ⟨w, hw, rfl⟩ := exists_lift (E.eval c t) ((piece_tw x _ _ e).le hm') <|
      (g t).ge.trans (Submodule.span_le (p := (E.eval c t).hom.range).2 fun m h => ⟨1 ⊗ₜ ⟨m, h⟩, one_smul X.A m⟩) trivial
    refine Mod.times_induction (M := X.O) hw (fun f hf q => ?_) fun _ _ a b => by simpa only [map_add] using add_mem a b
    obtain ⟨i, hi⟩ : ∃ i : ℕ, b + 1 + e + -c = i := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [← add_smul, hi] at hf
    obtain ⟨p, r, rfl⟩ := Ideal.mem_span_pair.1 (l (Ideal.pow_le_pow_right (by omega) (H.mem_pow hf)))
    refine ⟨p • v t q.1, show x.val y • p • (v t).hom q.1 = (v t).hom ((p * x.val y + r * x.val z ^ N) • q.1) from ?_⟩
    rw [(v t).hom.map_smul, add_smul, mul_smul, mul_smul, kill, smul_zero, add_zero, smul_comm]
  have anti : Antitone fun b => G.dim (max b (c - e + n)) := antitone_int_of_succ_le fun b => by
    obtain h | h := le_or_gt (c - e + n) b
    · rw [max_eq_left h, max_eq_left (by omega)]; linarith [onto b h, G.null_nonneg y b]
    · rw [max_eq_right h.le, max_eq_right (by omega)]
  have lim := (tendsto_atTop_ciInf anti ⟨0, Set.forall_mem_range.2 fun _ => G.dim_nonneg _⟩).congr' (f₂ := G.dim)
    ((eventually_ge_atTop (c - e + n)).mono fun b h => congrArg _ (max_eq_left h))
  refine ⟨⟨_, lim⟩, fun m ε p => eventually_window ?_ m⟩
  filter_upwards [(lim.sub (shift lim 1)).eventually_le_const ((sub_self _).trans_lt p), eventually_ge_atTop (c - e + n)] with b l h
  constructor <;> linarith [onto b h]

variable (T : IsTest ν L) (free : ∀ Q : Vals k Λ 𝒰, ∀ᶠ a in atTop, ν ((Q.free x).tw a) = 0)
include T free

theorem le_rank : ∃ C ≥ 0, ∀ E : Fam x Λ 𝒰, E.Deep y z → ∀ c, (∀ b < c, E.dim b ≤ 0) → ∀ s, Tendsto (fun b => E.dim b - E.dim (b - 1)) atTop (𝓝 s) →
    ∀ᶠ b in atTop, |ν (E.tw b)| ≤ C * s := by
  obtain ⟨C, n, h⟩ := twist_le H T free
  refine ⟨|C| * (2 * n + 1), by positivity, fun E deep c low s lim => ?_⟩
  set d := (coker (E.mul z)).dim
  have mono : Monotone d := monotone_int_of_le_succ fun b => by simpa only [deep.null, zero_add] using (coker (E.mul z)).dim_le_null y b
  have (b) (l : c - L - 1 ≤ b) : |ν (E.tw b)| ≤ |C| * ∑ i ∈ range (2 * n + 1), d (b - n + 1 + i) := by
    induction b, l using Int.leInduction with
    | base => exact (T.bounded_tw _ fun i _ => low i (by omega)).trans (mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => dim_nonneg ..))
    | succ b _ ih =>
      have tame : (coker (E.mul z)).Tame y (b + 1) n (d (b - n + 1 + (2 * n + 1 : ℕ)) - d (b - n + 1 + (0 : ℕ))) := fun i _ => by
        rw [deep.null, zero_add]
        exact ⟨sub_nonneg.2 (mono (by omega)), sub_le_sub (mono (by omega)) (mono (by omega))⟩
      have := (h E _ _ deep.inj tame).trans (mul_le_mul_of_nonneg_right (le_abs_self C) tame.nonneg)
      rw [← sum_range_sub fun i => d (b - n + 1 + i), sum_sub_distrib, add_sub_cancel_right] at this
      simp only [show ∀ i : ℕ, b - n + 1 + (i + 1 : ℕ) = b + 1 - n + 1 + i by omega] at this
      linarith [abs_sub_abs_le_abs_sub (ν (E.tw (b + 1))) (ν (E.tw b))]
  refine eventually_atTop.2 ⟨_, fun b l => (this b l).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ s fun _ _ => mono.ge_of_tendsto (lim.congr fun b => (dim_quot deep.inj b).symm) _).trans (by simp))
    (abs_nonneg _)

set_option maxHeartbeats 600000 in
theorem exists_syzygy (reg : ∀ᶠ b in atTop, E.defect b ≤ 0) : ∃ c, ∀ᶠ b in atTop, (ker (E.eval c)).defect b ≤ 0 ∧
    ν ((image (E.eval c)).tw b) = ν (E.tw b) ∧ -ν ((ker (E.eval c)).tw b) = ν (E.tw b) := by
  obtain ⟨a, reg⟩ := eventually_atTop.1 reg
  obtain ⟨c, l⟩ := exists_gt (a + Fintype.card σ)
  have s := Fam.short_coker (E.eval c)
  have zero (b) (h : c ≤ b) : (coker (E.eval c)).dim b ≤ 0 := by
    induction b, h using Int.leInduction with
    | base => exact (dim_eq_zero _ c (by rintro t _ ⟨m, h, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).2 ⟨1 ⊗ₜ ⟨m, h⟩, one_smul X.A m⟩)).le
    | succ b _ ih =>
      have := le_of_tendsto_of_tendsto' (lim_dim ..) ((lim_defect ..).add ((lim_dim ..).const_mul _)) fun t => (s t).len_succ_le x (b + 1 - Fintype.card σ)
      rw [sub_add_cancel, add_sub_cancel_right] at this
      exact this.trans (add_nonpos (reg _ (by omega)) (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ih))
  have dc (b) (h : c ≤ b) := (Fam.defect_le (b := b) fun i _ => zero i (by omega)).trans (mul_zero _).le
  have di (b) (h : c ≤ b) := (s.defect_le b).trans (add_nonpos (reg b (by omega)) (dc b h))
  have dk (b) (h : c + Fintype.card σ + 4 ≤ b) := ((Fam.short_ker (E.eval c)).defect_le b).trans
    (add_nonpos ((Fam.defect_tw ..).trans_le (H.defect_free _ (by omega))) (di b (by omega)))
  refine ⟨c, ?_⟩
  filter_upwards [eventually_ge_atTop (c + Fintype.card σ + 4 + L), (tendsto_atTop_add_const_right _ (-c) tendsto_id).eventually (free (E.val c))] with b h f
  have p := T.additive_tw s b fun i _ => ⟨di i (by omega), dc i (by omega)⟩
  have q := T.additive_tw (Fam.short_ker (E.eval c)) b fun i _ => ⟨dk i (by omega), di i (by omega)⟩
  have r := T.bounded_tw b fun i _ => zero i (by omega)
  rw [Fam.tw_tw, show ν (Fam.tw _ (b + -c)) = 0 from f] at q
  rw [abs_nonpos_iff] at p q r
  exact ⟨dk b (by omega), by linarith, by linarith⟩

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 600000 in
theorem tendsto_of_generated (inj : ∀ t, Injective (E.mul z t).hom) (g : E.Generated c) : Tendsto (fun b => ν (E.tw b)) atTop (𝓝 0) := by
  obtain ⟨⟨s, slope⟩, tame⟩ := g.eventually_tame H (e := 0) (G := coker (E.mul z)) 
    (fun t => ⟨⟨(E.mul z t).hom.range.mkQ, fun h => ⟨_, (by simpa using show _ ∈ (E.obj t).deg (_ + (0 : ℤ) • x.deg) from h), rfl⟩⟩, fun _ _ => rfl⟩)
    (fun _ => Submodule.mkQ_surjective _) (N := 1) fun t m => (pow_one (x.val z)).symm ▸ smul_quot t m
  have step : Tendsto (fun b => ν (E.tw b) - ν (E.tw (b - 1))) atTop (𝓝 0) :=
    have ⟨C, n, h⟩ := twist_le H T free
    tendsto_of_le_mul C fun ε p => (tame n ε p).mono fun b => h E b ε inj
  have twist (j : ℕ) : Tendsto (fun b => ν (E.tw (b + j)) - ν (E.tw b)) atTop (𝓝 0) := by
    induction j with
    | zero => simp
    | succ j ih => simpa [← add_assoc] using (shift step (j + 1)).add ih
  have regular : Tendsto E.defect atTop (𝓝 0) := tendsto_of_le_mul (2 ^ Fintype.card σ * 2) fun ε p => (tame (Fintype.card σ) ε p).mono fun b h => by
    rw [abs_of_nonneg (Fam.defect_nonneg ..), mul_assoc]; exact (Fam.defect_le_quot inj b).trans (h.defect_le b (by omega))
  replace slope := slope.congr (dim_quot inj)
  obtain ⟨D, mem, field⟩ := H.field
  let V (n : ℕ) := X.deg ((n : ℤ) • x.deg)
  have := H.domain
  have (n : ℕ) : FiniteDimensional k (V n) := X.O.finite_deg _
  have : SetLike.GradedMonoid V := { one_mem := by simpa [V] using X.one_mem, mul_mem := fun _ _ _ _ a b => X.mul_mem a b (by simp [add_smul]) }
  have := Projective.finiteType (X := X)
  obtain ⟨C, pos, rank⟩ := le_rank H T free
  have key (n : ℕ) (l : 3 ≤ n) : ∀ᶠ b in atTop, 3 * n * |ν (E.tw b)| ≤ C * (3 * E.dim (n + (c + 1)) - 3 * n * s) + 1 := by
    set a := n + (c + 1)
    let F := ((E.val a).free x).tw (-a)
    let d (t) := along D ((E.val a).obj t)
    have (j : ℕ) (le : j ≤ 3 * n) : ∃ (Ω : Fam x Λ 𝒰) (ι : ∀ t, Ω.obj t ⟶ F.obj t), (∀ t v, v ∈ Set.range (ι t).hom ↔ ∀ i < j, E.eval a t ((d t)^[i] v) = 0) ∧
        Ω.Deep y z ∧ (∀ b < a, Ω.dim b ≤ 0) ∧ Tendsto Ω.defect atTop (𝓝 0) ∧ Tendsto (fun b => Ω.dim b - Ω.dim (b - 1)) atTop (𝓝 (3 * E.dim a - j * s)) ∧
        Tendsto (fun b => ν (Ω.tw b) + j * ν (E.tw b)) atTop (𝓝 0) := by
      induction j with
      | zero =>
        refine ⟨F, fun _ => 𝟙 _, fun t v => iff_of_true ⟨v, rfl⟩ nofun, ⟨(H.deep_free _).inj, (H.deep_free (E.val a)).dvd⟩, fun b l => (F.dim_eq_zero b fun t m h => ?_).le,
          tendsto_nhds_of_eventually_eq ?_, tendsto_nhds_of_eventually_eq ?_, by simpa [F] using shift (tendsto_nhds_of_eventually_eq (free (E.val a))) (-a)⟩
        · refine Mod.times_induction (M := X.O) h (fun f h q => ?_) (by simp +contextual)
          rw [← add_smul, show X.O.deg _ = ⊥ from H.neg (by omega)] at h
          simp [show f = 0 from h]
        · exact eventually_atTop.2 ⟨a + Fintype.card σ + 4, fun b _ => ((Fam.defect_tw ..).trans_le (H.defect_free _ (by omega))).antisymm (F.defect_nonneg b)⟩
        · refine eventually_atTop.2 ⟨a + 4, fun b _ => ?_⟩
          rw [dim_tw, dim_tw, H.dim_free _ (by omega), H.dim_free _ (by omega), ← dim_val]
          push_cast; ring
      | succ j ih =>
        obtain ⟨Ω, ι, range, deep, low, reg, slope', lim⟩ := ih (by omega)
        choose δ hδ using fun t => exists_lead D mem (ι t) fun v => (range t _).1 ⟨v, rfl⟩
        obtain ⟨N, S, f, e⟩ := exists_kernel D (V := V (n + 1)) (j := j) (z := x.val z) fun φ ne i _ => have ⟨τ, m, p, q⟩ := field φ ne
          exists_order (fun m _ => mod_cast H.finrank (b := m) (by omega)) (by simpa [V] using x.mem z) ne (by simpa [V] using m) p q (by omega)
        have kill (t) : ⊤ ≤ (δ t).hom.range.comap (LinearMap.lsmul X.A (E.obj t) (x.val z ^ N)) := (g t).ge.trans <| Submodule.span_le.2 fun m h => by
          let v : X.A ⊗[k] (E.val a).obj t := ∑ u ∈ S, f u ⊗ₜ[k] (⟨u.1 • m, (E.obj t).smul_mem' u.2 h (by unfold a; push_cast; module)⟩ : (E.val a).obj t)
          have (i) (l : i ≤ j) : E.eval a t ((d t)^[i] v) = (if i = j then x.val z ^ N else 0) • m := by
            rw [← e i l, sum_smul, ← AddMonoid.End.coe_pow _ (d t), map_sum, map_sum]
            exact sum_congr rfl fun u _ => (congrArg (E.eval a t).hom (iterate_along D _ i (f u) _)).trans (mul_smul (D^[i] (f u)) u.1 m).symm
          obtain ⟨w, e⟩ := (range t v).2 fun i l => by rw [this i l.le, ite_eq_right l.ne, zero_smul]
          exact ⟨w, (hδ t w).trans (by simpa [← e] using this j le_rfl)⟩
        replace kill (t) : ∀ m : (coker δ).obj t, x.val z ^ N • m = 0 := (Submodule.mkQ_surjective _).forall.2 fun m => (Submodule.Quotient.mk_eq_zero _).2 (kill t trivial)
        obtain ⟨⟨r, small⟩, tame⟩ := g.eventually_tame H (G := coker δ) (fun t => Rep.toCoker (δ t)) (fun _ => Submodule.mkQ_surjective _) kill
        have rc : Tendsto (coker δ).defect atTop (𝓝 0) := tendsto_of_le_mul (2 ^ Fintype.card σ * 2) fun ε p => (tame (Fintype.card σ) ε p).mono fun b h => by
          rw [abs_of_nonneg (Fam.defect_nonneg ..), mul_assoc]; exact h.defect_le b (by omega)
        have nc : Tendsto (fun b => ν ((coker δ).tw b)) atTop (𝓝 0) :=
          have ⟨C, n, _, h⟩ := torsion_le H T free N
          tendsto_of_le_mul C fun ε p => (tame n ε p).mono fun b => h _ b ε kill
        have ri : Tendsto (image δ).defect atTop (𝓝 0) := squeeze_zero (Fam.defect_nonneg _) (Fam.short_coker δ).defect_le (by simpa using (shift regular j).add rc)
        refine ⟨ker δ, fun t => Rep.fromKer (δ t) ≫ ι t, fun t v => ?_, ⟨fun t _ _ e => Subtype.ext (deep.inj t congr(($e).1)), fun {t m n} e => ?_⟩,
          fun b l => by linarith [low b l, (Fam.short_ker δ).dim b, (image δ).dim_nonneg b],
          squeeze_zero (Fam.defect_nonneg _) (Fam.short_ker δ).defect_le (by simpa using reg.add ri), ?_, ?_⟩
        · rw [Nat.forall_lt_succ_right, ← range]
          exact ⟨by rintro ⟨w, rfl⟩; exact ⟨⟨w.1, rfl⟩, (hδ t _).symm.trans w.2⟩, by rintro ⟨⟨w, rfl⟩, e⟩; exact ⟨⟨w, (hδ t w).trans e⟩, rfl⟩⟩
        · obtain ⟨w, e⟩ := deep.dvd (m := m.1) (n := n.1) congr(($e).1)
          exact ⟨⟨w, inj t (((δ t).hom.map_smul _ w).symm.trans (((congrArg _ e).trans m.2).trans (smul_zero _).symm))⟩, Subtype.ext e⟩
        · convert (slope'.sub (shift slope j)).add (small.sub (shift small (-1))) using 2 with b
          · have p := (Fam.short_ker δ).dim
            have q := (Fam.short_coker δ).dim
            simp only [dim_tw] at q
            rw [← sub_add_eq_add_sub, q, q, p, p, ← sub_eq_add_neg]; ring
          · push_cast; ring
        · convert (((lim.sub (T.tendsto (Fam.short_ker δ) (squeeze_zero (Fam.defect_nonneg _) (Fam.short_ker δ).defect_le (by simpa using reg.add ri)) ri)).add
            (T.tendsto (Fam.short_coker δ) ri rc)).add nc).sub (twist j) using 2 with b
          · rw [Fam.tw_tw]; push_cast; ring
          · simp
    obtain ⟨Ω, -, -, deep, low, -, slope, lim⟩ := this _ le_rfl
    filter_upwards [rank Ω deep a low _ slope, lim.abs.eventually_le_const (u := 1) (by simp)] with b p q
    push_cast at p q
    have := abs_sub (ν (Ω.tw b) + 3 * n * ν (E.tw b)) (ν (Ω.tw b))
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity)] at this
    linarith
  have mean := (((((shift slope (c + 2)).comp tendsto_natCast_atTop_atTop).cesaro.sub_const s).const_mul C).add
    (tendsto_const_div_atTop_nhds_zero_nat (C * E.dim (c + 1) + 1 / 3)))
  refine tendsto_of_le_mul 1 fun ε p => ?_
  obtain ⟨n, h, l⟩ := ((mean.eventually_le_const (u := ε) (by simpa)).and (eventually_ge_atTop 3)).exists
  refine (key n l).mono fun b k => (le_trans ?_ h).trans (one_mul _).ge
  have e := sum_range_sub (fun i => E.dim (i + (c + 1))) n
  simp only [Function.comp_apply]
  rw [sum_congr rfl fun i _ => show E.dim _ - E.dim _ = E.dim ((i + 1 : ℕ) + (c + 1)) - E.dim (i + (c + 1)) by congr 2 <;> omega, e, Nat.cast_zero, zero_add]
  have : (0 : ℝ) < n := by positivity
  field_simp
  linarith

theorem tendsto_test (reg : ∀ᶠ b in atTop, E.defect b ≤ 0) : Tendsto (fun b => ν (E.tw b)) atTop (𝓝 0) := by
  obtain ⟨c, h⟩ := exists_syzygy H T free reg
  obtain ⟨c', h'⟩ := exists_syzygy H T free (h.mono fun _ => And.left)
  have := tendsto_of_generated H T free (E := image ((ker (E.eval c)).eval c'))
    (fun t _ _ e => Subtype.ext (Subtype.ext ((H.deep_free (E.val c)).inj t congr(($e).1.1)))) generated_image
  simpa using (this.congr' (h'.mono fun _ h => h.2.1)).neg.congr' (h.mono fun _ h => h.2.2)

end GaussianVarieties.Fibre
