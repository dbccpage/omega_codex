import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.WeightLimits

namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Filter Topology MeasureTheory MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H α : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] {ρ τ : σ → H → P → ℝ≥0} {δ ε t v w : ℝ} {a : Bop K}

namespace Cuts
variable {L : Cuts K P H} {s : L.Fun}

theorem Avoids.off (o : L.Avoids a) : L.Off a := let ⟨_, o, d⟩ := o; .of_on o (d.mono_right Set.subset_union_right)

theorem Avoids.commute_cut (o : L.Avoids a) (Z) : Commute (L.cut Z) a :=
  let ⟨_, o, d⟩ := o; (L.on_cut Z).commute o (d.mono_right Set.subset_union_left).symm

theorem Avoids.commute_only (o : L.Avoids a) (Z) : Commute (L.only Z) (L.left a) := by
  rw [commute_iff_eq, only, ← (L.off_cut Z).left_mul o.off, (o.commute_cut Z).eq, o.off.left_mul (L.off_cut Z)]

variable [OpensMeasurableSpace H]

theorem Avoids.commute_scalar (o : L.Avoids a) {Z : α → Set H} {f} (h : IsScalar Z f) : Commute (L.scalar Z f) (L.left a) :=
  h.commute_of o.off.continuous_left fun b => (o.commute_only _).mul_left (o.off.commute_app (h.isMult b).isOper).symm

theorem Le.bulk_mono (h : L.Le s (bulk v * ρ)) (l : v ≤ w) : L.Le s (bulk w * ρ) := h.trans fun _ _ _ => mul_le_mul_left (size_mono l) _

theorem Le.close (h : L.Le s (bulk v * ρ)) (c : Close δ ρ τ) (l : v + δ ≤ w) : L.Le s (bulk w * τ) :=
  bulk_mono (h.mono fun _ => Eventually.mono c fun i c g _ z _ => by
    simp only [Pi.mul_apply, bulk_apply]; grw [size_add, mul_assoc, (c g z).1]) l

end Cuts

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H] {j k : Cocycle σ P Γ}

namespace Label
variable {L : Label K P Γ H} {s : L.Fun} {Φ Ψ : L.End}

theorem mem_lat' : s ∈ L.lat j ρ ↔ s ∈ L.sections j ∧ ∃ t < 0, L.Le s (bulk t * ρ) := .rfl

theorem mem_lat_bulk : s ∈ L.lat j (bulk v * ρ) ↔ s ∈ L.sections j ∧ ∃ t < v, L.Le s (bulk t * ρ) := by
  simp only [mem_lat', bulk_bulk]
  exact and_congr_right fun _ => ⟨fun ⟨t, p, l⟩ => ⟨_, by linarith, l⟩, fun ⟨t, p, l⟩ => ⟨t - v, by linarith, by rwa [sub_add_cancel]⟩⟩

theorem lat_mono (l : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ τ i g z) : L.lat j ρ ≤ L.lat j τ := by
  lamination_instances P Γ H
  exact fun s ⟨m, t, p, h⟩ => ⟨m, t, p, h.mono fun _ => l.mono fun _ l g _ z _ => mul_le_mul_right (l g z) _⟩

theorem lat_close (h : Close δ ρ τ) : L.lat j ρ ≤ L.lat j (bulk δ * τ) := lat_mono (Eventually.mono h fun _ h g z => (h g z).1)

theorem lat_bulk_mono (l : v ≤ w) : L.lat j (bulk v * ρ) ≤ L.lat j (bulk w * ρ) := lat_mono (.of_forall fun _ _ _ => mul_le_mul_left (size_mono l) _)

theorem lat_bulk_le (l : t ≤ 0) : L.lat j (bulk t * ρ) ≤ L.lat j ρ := by simpa using lat_bulk_mono (L := L) (j := j) (ρ := ρ) l

theorem lat_congr (e : j.Same k) (a : Akin ρ τ) : L.lat j ρ = L.lat k τ := by
  lamination_instances P Γ H
  have {j k : Cocycle σ P Γ} {ρ τ} (e : j.Same k) (a : Akin ρ τ) : L.lat j ρ ≤ L.lat k τ := fun s ⟨m, t, p, l⟩ =>
    ⟨sections_congr (L := L) e ▸ m, t / 2, by linarith, Cuts.Le.close (v := t) l (a (-t / 2) (by linarith)) (by linarith)⟩
  exact (this e a).antisymm (this e.symm a.symm)

theorem lat_open (m : s ∈ L.lat j ρ) : ∀ᶠ t in nhds 0, s ∈ L.lat j (bulk t * ρ) :=
  let ⟨m, t, p, l⟩ := m; (eventually_gt_nhds p).mono fun _ q => mem_lat_bulk.2 ⟨m, t, q, l⟩

theorem le_of_mem_lat (m : s ∈ L.lat j ρ) : L.Le s ρ := by
  lamination_instances P Γ H
  obtain ⟨-, t, p, l⟩ := mem_lat'.1 m
  simpa using l.bulk_mono p.le

theorem smul_mem_lat (m : s ∈ L.lat j ρ) (l : ‖a‖ ≤ (ℓ : ℝ) ^ t) : op a • s ∈ L.lat j (bulk t * ρ) := by
  lamination_instances P Γ H
  obtain ⟨m, v, p, b⟩ := m
  exact ⟨Submodule.smul_mem _ _ m, v, p, (b.smul l).trans fun _ _ _ => (mul_left_comm ..).le⟩

theorem dilate_mem_lat : op (dilate K t) • s ∈ L.lat j (bulk t * ρ) ↔ s ∈ L.lat j ρ :=
  ⟨fun m => by simpa [smul_smul, ← op_mul, ← dilate_add, bulk_bulk] using smul_mem_lat m (norm_dilate (K := K) (-t)).le,
    fun m => smul_mem_lat m (norm_dilate t).le⟩

theorem mem_T_iff_lat (w : IsWeight τ) (c : Close δ ρ τ) : s ∈ L.T j τ ↔ ∃ t, s ∈ L.lat j (bulk t * ρ) := by
  lamination_instances P Γ H
  simp only [mem_T w, mem_lat_bulk, exists_and_left]
  exact and_congr_right fun _ => ⟨fun ⟨t, l⟩ => ⟨_, _, lt_add_one _, Cuts.Le.close (v := t) l c.symm le_rfl⟩, fun ⟨_, _, _, l⟩ => ⟨_, l.close c le_rfl⟩⟩

theorem eq_zero_of_lat (w : IsNearWeight ρ) (m : ∀ t, s ∈ L.lat j (bulk t * ρ)) : s = 0 := by
  lamination_instances P Γ H
  obtain ⟨τ, w, c⟩ := w 1 one_pos
  exact Cuts.eq_zero_of_le w fun t => (le_of_mem_lat (m (t - 1))).close c (by simp)

theorem exists_mem_lat {κ : Type*} [Finite κ] {x : κ → L.Fun} {j : κ → Cocycle σ P Γ} {ρ : κ → σ → H → P → ℝ≥0}
    (m : ∀ S, x S ∈ L.lat (j S) (ρ S)) : ∃ δ > 0, ∀ S, x S ∈ L.lat (j S) (bulk (-δ) * ρ S) :=
  let ⟨t, p, h⟩ := (eventually_all.2 fun S => lat_open (m S)).exists_lt
  ⟨-t, neg_pos.2 p, by rwa [neg_neg]⟩

namespace Raises

theorem le' (h : L.Raises Φ k τ) (n : IsNearWeight ρ) (l : L.Le s (bulk v * ρ)) (p : v < w) : L.Le (Φ s) (bulk w * (ρ * τ)) := by
  lamination_instances P Γ H
  have o : 0 < (w - v) / 4 := by linarith
  obtain ⟨ρ', u, c⟩ := n _ o
  have := h.le (u.bulk _) (l.close c le_rfl) _ o
  rw [mul_assoc, bulk_bulk] at this
  exact this.close (c.symm.mul (Akin.refl τ _ o)) (by linarith)

theorem lat (h : L.Raises Φ k τ) (w : IsNearWeight ρ) (m : s ∈ L.lat j ρ) : Φ s ∈ L.lat (j * k) (ρ * τ) :=
  let ⟨m, t, p, l⟩ := mem_lat'.1 m
  ⟨h.mem m, t / 2, by linarith, h.le' w l (by linarith)⟩

theorem congr (h : L.Raises Φ j ρ) (e : j.Same k) (a : Akin ρ τ) : L.Raises Φ k τ := by
  lamination_instances P Γ H
  exact ⟨h.near.congr a, fun m => sections_congr (L := L) (Cocycle.Same.mul (.refl _) e) ▸ h.mem m,
    fun w l ε p => (h.le w l _ (half_pos p)).close (Akin.mul (.refl _) a _ (half_pos p)) (add_halves ε).le⟩

theorem mono (h : L.Raises Φ k ρ) (n : IsNearWeight τ) (l : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ τ i g z) : L.Raises Φ k τ := by
  lamination_instances P Γ H
  exact ⟨n, h.mem, fun w b ε p => (h.le w b ε p).mono fun _ => l.mono fun _ l g _ z _ => mul_le_mul_right (mul_le_mul_right (l g z) _) _⟩

theorem of_le (n : IsNearWeight τ) (m : ∀ {j s}, s ∈ L.sections j → Φ s ∈ L.sections (j * k))
    (l : ∀ {ρ s}, IsWeight ρ → L.Le s ρ → L.Le (Φ s) (ρ * τ)) : L.Raises Φ k τ := by
  lamination_instances P Γ H
  exact ⟨n, m, fun w b ε p => .bulk_mono (by simpa using l w b) p.le⟩

theorem zero (w : IsNearWeight τ) : L.Raises 0 k τ := by
  lamination_instances P Γ H
  exact of_le w (fun _ => zero_mem _) fun _ _ => .zero

theorem one : L.Raises 1 1 1 := of_le (IsWeight.const 1).near (by simp) (by simp)

theorem add (a : L.Raises Φ k τ) (b : L.Raises Ψ k τ) : L.Raises (Φ + Ψ) k τ := by
  lamination_instances P Γ H
  exact ⟨a.near, fun m => add_mem (a.mem m) (b.mem m), fun w l ε p => (a.le w l ε p).add (b.le w l ε p)⟩

theorem neg (a : L.Raises Φ k τ) : L.Raises (-Φ) k τ := by
  lamination_instances P Γ H
  exact ⟨a.near, fun m => neg_mem (a.mem m), fun w l ε p => (a.le w l ε p).neg⟩

theorem sub (a : L.Raises Φ k τ) (b : L.Raises Ψ k τ) : L.Raises (Φ - Ψ) k τ := sub_eq_add_neg Φ Ψ ▸ a.add b.neg

theorem mul (a : L.Raises Φ j ρ) (b : L.Raises Ψ k τ) : L.Raises (Φ * Ψ) (j * k) (ρ * τ) :=
  ⟨a.near.mul b.near, fun m => by rw [mul_comm j, ← mul_assoc]; exact a.mem (b.mem m), fun w l ε p => by
    rw [mul_comm ρ, ← mul_assoc _ τ]; exact a.le' (w.near.mul b.near) (b.le w l _ (half_pos p)) (half_lt_self p)⟩

theorem pow (a : L.Raises Φ j ρ) : ∀ n : ℕ, L.Raises (Φ ^ n) (j ^ n) (ρ ^ n)
  | 0 => by simpa only [pow_zero] using one
  | n + 1 => by simpa only [pow_succ] using (pow a n).mul a

end Raises

theorem raises_mul_of_null {f : σ → P → Cl} (h : IsMult f) (w : IsNearWeight τ) (e : ∀ γ : Γ, IsNull fun i z => k.orbit f γ i z - f i z)
    (l : ∀ R, ∀ ε > 0, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region P R, ‖f i z‖₊ ≤ size ε i * τ i g z) : L.Raises (L.mul f) k τ := by
  lamination_instances P Γ H
  refine ⟨w, fun {j s} m => ?_, fun u b ε p => (b.mul u h).mono fun R => (l R ε p).mono fun i l g m z r => ?_⟩
  · rw [mem_sections] at m ⊢
    refine ⟨by rw [Cuts.only_mul _ h, m.1], fun γ => ?_⟩
    rw [act_mul (j := j) (j' := k) (by simp [mul_comm]) h, m.2, Cuts.only_mul _ h, Jets.mul_eq_of_null (h.orbit k γ) h (e γ)]
  · grw [l g m z r]; exact le_of_eq (by simp only [Pi.mul_apply, bulk_apply]; ring)

theorem raises_mul {f : σ → P → Cl} (h : IsMult f) (w : IsNearWeight τ) (e : ∀ γ : Γ, ∀ᶠ i in σ.𝒰, k.orbit f γ i = f i)
    (l : ∀ R, ∀ ε > 0, ∀ᶠ i in σ.𝒰, ∀ g, ∀ z ∈ region P R, ‖f i z‖₊ ≤ size ε i * τ i g z) : L.Raises (L.mul f) k τ :=
  raises_mul_of_null h w (fun γ => IsNull.zero.congr ((e γ).mono fun _ e => by simp [e])) fun R ε p => (l R ε p).mono fun _ l g _ => l g

theorem raises_scalar {Z : α → Set H} {f} (h : IsScalar Z f) (w : IsWeight τ) (e : k.Permutes Z f)
    (l : ∀ a R, ∀ᶠ i in σ.𝒰, ∀ g ∈ Z a, ∀ z ∈ region P R, ‖f a i z‖₊ ≤ τ i g z) : L.Raises (L.scalar Z f) k τ := by
  lamination_instances P Γ H
  exact .of_le w.near (scalar_mem h e (by simp [mul_comm])) fun u => h.le u (u.mul w) fun a R => (l a R).mono fun i l g m z r => by
    grw [l g m.1 z r, mul_comm]; rfl

theorem _root_.SteinbergRankThree.Bundles.Sect.raises (s : Sect P Γ H) (L : Label K P Γ H) (h : 0 < w) :
    L.Raises (s.scalar L.toCuts w) (s.line.cocycle w) (s.line.weight w) :=
  .of_le (s.line.isMetric w).1.near (s.scalar_mem L · h) fun u l => s.le_scalar l u h

theorem left_mem (o : L.Avoids a) (m : s ∈ L.sections j) : L.left a s ∈ L.sections j := by
  have c (Z) : L.only Z (L.left a s) = L.left a (L.only Z s) := LinearMap.congr_fun (o.commute_only Z) s
  rw [mem_sections] at m ⊢
  refine ⟨by rw [c, m.1], fun γ => ?_⟩
  rw [c, ← m.2]
  refine (congrArg (L.mul (j γ)) (Jets.Fun.ext fun z => ?_)).trans (LinearMap.congr_fun (o.off.commute_app (j.isMult γ).isOper) (L.push γ s)).symm
  simp only [push_apply, o.off.left_apply]
  obtain ⟨_, o, d⟩ := o
  exact ((L.on_move _ _).commute o d.symm).left_comm _

theorem le_left (o : L.Avoids a) (l : ‖a‖ ≤ (ℓ : ℝ) ^ t) (b : L.Le s ρ) : L.Le (L.left a s) (bulk t * ρ) := by
  lamination_instances P Γ H
  exact ⟨(LinearMap.congr_fun (o.commute_only _) s).trans (congrArg (L.left a) b.1), b.2.imp fun _ b => b.left o.off (fun Z _ => o.commute_cut Z) l⟩

theorem raises_left (o : L.Avoids a) (l : ‖a‖ ≤ (ℓ : ℝ) ^ t) : L.Raises (L.left a) 1 (bulk t) :=
  .of_le (.bulk t) (fun m => by simpa using left_mem o m) fun _ b => by rw [mul_comm]; exact le_left o l b

theorem left_mem_lat (o : L.Avoids a) (l : ‖a‖ ≤ (ℓ : ℝ) ^ t) (m : s ∈ L.lat j ρ) : L.left a s ∈ L.lat j (bulk t * ρ) :=
  let ⟨m, v, p, b⟩ := mem_lat'.1 m
  mem_lat'.2 ⟨left_mem o m, v, p, by rw [mul_left_comm]; exact le_left o l b⟩

end Label

theorem _root_.SteinbergRankThree.Bundles.Sect.commute_left (s : Sect P Γ H) {L : Cuts K P H} (h : 0 < w) (o : L.Avoids a) : Commute (s.scalar L w) (L.left a) := by
  lamination_instances P Γ H
  exact o.commute_scalar (s.isScalar h)

end SteinbergRankThree.Lam
