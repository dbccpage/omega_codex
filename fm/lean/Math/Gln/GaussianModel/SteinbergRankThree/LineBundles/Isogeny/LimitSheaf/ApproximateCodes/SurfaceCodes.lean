import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.LineCodes
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Average
open Function Finset
open LinearMap (funLeft ker)
open scoped UpperHalfPlane BigOperators
variable {R V ι α : Type} [Ring R] [AddCommGroup V] [Module R V] [Module ℂ V] [Algebra ℂ R] [IsScalarTower ℂ R V] {τ : Bool → ℍ} {ν : ℕ}
  {W : Presheaf R V τ ι} {P : Submodule ℚ ℂ} {r ε : ℝ} {f f' : Bool} {s t : ι → ℤ}

section
variable {σ σ' : ℍ} {d : ℤ} {Ψ : ℂ → ℂ → V} {F : Invariant R V ι τ}

variable (σ σ' ν d Ψ) in
def double (y : ℂ) : ℂ → V := ∑ a : Fin ν × Fin ν, (weight σ d 0 y a)⁻¹ • fibreMean σ' ν d 0 (Ψ (spot σ y a))

theorem double_apply (y z) : double ν σ σ' d Ψ y z =
    ∑ a : Fin ν × Fin ν, ∑ b : Fin ν × Fin ν, (weight σ d 0 y a * weight σ' d 0 z b)⁻¹ • Ψ (spot σ y a) (spot σ' z b) := by
  simp only [double, Finset.sum_apply, Pi.smul_apply, fibreMean_eq, smul_sum, mul_inv, mul_smul]

theorem double_comm (y z) : double ν σ σ' d Ψ y z = double ν σ' σ d (swap Ψ) z y := by
  rw [double_apply, double_apply, sum_comm]; simp only [mul_comm, swap]

theorem double_automorphic (h : ∀ y, Automorphic σ' (ν ^ 2 * d) 0 (Ψ y)) (y) : Automorphic σ' d 0 (double ν σ σ' d Ψ y) := by
  rw [double, Finset.sum_fn]
  exact .sum _ fun _ _ => .const_smul (.fibreMean ((h _).cast rfl (by simp))) _

variable [NeZero ν]

theorem double_mem {y} (h : ∀ a : Fin ν × Fin ν, Ψ (spot σ y a) ∈ F.Γ f s (ν ^ 2 * d) 0) : double ν σ (τ f) d Ψ y ∈ (push ν F).Γ f s d 0 :=
  sum_mem fun a _ => Submodule.smul_of_tower_mem _ _ (fibreMean_mem (by simpa using h a))

theorem diagonal_mem {c} (l : ∀ z, Automorphic (τ f) (ν ^ 2 * d) 0 (Ψ · z)) (r : ∀ y, Automorphic (τ f) (ν ^ 2 * d) 0 (Ψ y))
    (h : ∀ a b : Fin ν × Fin ν, ∀ u, u = spot (τ f) c a - spot (τ f) 0 b → (fun y => Ψ (y + u) y) ∈ F.Γ f s (ν ^ 2 * d + ν ^ 2 * d) (ν ^ 2 * d * u)) :
    (fun y => double ν (τ f) (τ f) d Ψ (y + c) y) ∈ (push ν F).Γ f s (d + d) (d * c) := by
  refine ⟨fun p y => ?_, ?_⟩
  · dsimp only
    rw [double_automorphic r, double_comm, add_right_comm, double_automorphic (Ψ := swap Ψ) l, ← double_comm, multiplier_shift, smul_smul, ← multiplier_add]
    simp
  have sum {S : Submodule R (ℂ → V)} {g : Fin ν × Fin ν → ℂ → V} (h : ∀ a, g a ∈ S) : (fun y => ∑ a, g a y) ∈ S := sum_fn _ g ▸ sum_mem fun a _ => h a
  simp only [double_apply]
  refine sum fun a => sum fun b => mem_cast (F.mul (inv_weight_mem _ d (d * c) a) <| F.mul (inv_weight_mem _ d 0 b) <|
    F.shift (spot (τ f) 0 b) (h a b _ rfl)) (by ring) ?_ fun y => ?_
  · push_cast; linear_combination ν * d * (mul_spot (σ := τ f) (y := c) a + mul_spot (σ := τ f) (y := 0) b)
  · rw [mul_inv, mul_smul, spot_mul, add_add_sub_cancel]
    congr 2
    · simp [weight, multiplier_shift]
    · simp [spot, add_div, NeZero.ne, add_assoc]

end
variable {Y : Finset ℂ} {d : ℕ} {u v : Fin d → ℂ}

variable (τ ν Y) in
def lines : Finset ℂ := (univ ×ˢ Y ×ˢ Ico (-ν : ℤ) ν ×ˢ Ico (-ν : ℤ) ν).image fun p => (p.2.1 + period (τ p.1) p.2.2) / ν

theorem sub_mem_lines {y} (m : y ∈ Y) (a b : Fin ν × Fin ν) : spot (τ f) y a - spot (τ f) 0 b ∈ lines τ ν Y :=
  mem_image.2 ⟨(f, y, a.1.1 - b.1.1, a.2.1 - b.2.1), by simp [m]; omega, by simp [spot, smallPeriod, period_apply]; ring⟩

variable [NeZero ν]

theorem spot_mem_lines {y} (m : y ∈ Y) (a : Fin ν × Fin ν) : spot (τ f) y a ∈ lines τ ν Y := by
  simpa [spot, smallPeriod, period_apply] using sub_mem_lines (τ := τ) (f := f) m a 0

variable (ν) in
def divisionPoints (σ : ℍ) (u : Fin d → ℂ) : Finset ℂ := univ.image fun p : Fin d × Fin ν × Fin ν => spot σ (u p.1) p.2

def spotsEquiv {σ} (h : Apart σ u) : Fin d × Fin ν × Fin ν ≃ divisionPoints ν σ u :=
  .ofBijective (fun p => ⟨spot σ (u p.1) p.2, mem_image_of_mem _ (mem_univ p)⟩)
    ⟨fun _ _ e => (apart_spot h).injective (congrArg Subtype.val e), fun y => (mem_image.1 y.2).imp fun _ e => Subtype.ext e.2⟩

theorem card_divisionPoints {σ} (h : Apart σ u) : #(divisionPoints ν σ u) = ν ^ 2 * d := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (spotsEquiv h)]; simp [sq, mul_comm d]

theorem apart_divisionPoints {σ} (h : Apart σ u) : Apart σ ((↑) : divisionPoints ν σ u → ℂ) :=
  (spotsEquiv h).surjective.forall₂.2 fun _ _ n => apart_spot h (ne_of_apply_ne _ n)

variable (ν Y) in
@[reducible] def plane (a : Apart (τ f) u) (b : Apart (τ f') v) (m : ∀ j, u j ∈ Y ∧ v j ∈ Y) (x : Bool → ι → ℂ) : Plane τ ι f f' :=
  ⟨x, 0, 0, divisionPoints ν (τ f) u, divisionPoints ν (τ f') v, lines τ ν Y, apart_divisionPoints a, apart_divisionPoints b, image_subset_iff.2 fun _ _ => spot_mem_lines (m _).1 _,
    image_subset_iff.2 fun _ _ => spot_mem_lines (m _).2 _⟩

variable {a : Apart (τ f) u} {b : Apart (τ f') v} {m : ∀ j, u j ∈ Y ∧ v j ∈ Y}

theorem plane_fits {x : Bool → ι → ℂ} {n} (h : Over P x) (per : ∀ f p, period (τ f) p ∈ P) (s : ∀ y ∈ Y, y ∈ P) (l : 8 * #Y ≤ n) :
    (plane ν Y a b m x).Fits P (n * ν ^ 2) := by
  refine ⟨h, zero_mem _, zero_mem _, forall_mem_image.2 fun p k => div_mem (add_mem (s _ (by simp_all)) (per ..)), card_image_le.trans ?_⟩
  grw [← l]
  simp only [card_product, Int.card_Ico, show (ν - -ν : ℤ).toNat = 2 * ν by omega, card_univ, Fintype.card_bool]; linarith

omit [NeZero ν] in
variable (W s t) in
def onPlane (p : Plane τ ι f f') : Submodule R (ℂ → ℂ → V) where
  carrier := {Φ | W.OnPlane s t p Φ}
  zero_mem' := ⟨fun _ => .zero, fun _ => .zero, fun _ _ => (W.Γ ..).zero_mem, fun _ _ => (W.Γ ..).zero_mem, fun _ _ _ => (W.Γ ..).zero_mem⟩
  add_mem' h k := ⟨fun z => (h.1 z).add (k.1 z), fun y => (h.2 y).add (k.2 y), fun z m => (W.Γ ..).add_mem (h.3 z m) (k.3 z m),
    fun y m => (W.Γ ..).add_mem (h.4 y m) (k.4 y m), fun e a m => (W.Γ ..).add_mem (h.5 e a m) (k.5 e a m)⟩
  smul_mem' r Φ h := ⟨fun z p y => (congrArg (r • ·) (h.1 z p y)).trans (smul_comm ..), fun y p z => (congrArg (r • ·) (h.2 y p z)).trans (smul_comm ..),
    fun z m => (W.Γ ..).smul_mem r (h.3 z m), fun y m => (W.Γ ..).smul_mem r (h.4 y m), fun e a m => (W.Γ ..).smul_mem r (h.5 e a m)⟩

variable (W s t) in
def values (p : Plane τ ι f f') : Submodule R (p.Y × p.Z → V) :=
  (onPlane W s t p).map (⟨⟨fun Φ q => Φ q.1 q.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : _ →ₗ[R] _)

theorem values_le (p : Plane τ ι f f') : values W s t p ≤ .pi .univ fun q => W.fibre (p.x + (along f s q.1 + along f' t q.2)) := by
  rintro _ ⟨Φ, h, rfl⟩ q -
  simpa [add_assoc] using W.mem_fibre q.2 (h.column _ (p.Y_subset q.1.2))

theorem along_divisionPoints (y z) (ω : (Fin ν × Fin ν) × Fin ν × Fin ν) : along f s (spot (τ f) y ω.1) + along f' t (spot (τ f') z ω.2) =
    (ν : ℂ)⁻¹ • (along f s y + along f' t z) + (along f s (spot (τ f) 0 ω.1) + along f' t (spot (τ f') 0 ω.2)) := by
  rw [along_spot (y := y), along_spot (y := z) ω.2, smul_add, add_add_add_comm]

theorem mem_grid {x Φ} (h : W.OnPlane s t (plane ν Y a b m x) Φ) {y : α → ℂ} (mem : ∀ j, y j ∈ Y) {M : Submodule R (Torus ι τ → V)} {w : α × α → M}
    (e : ∀ j, (w j).1 = double ν (τ f) (τ f') d (fun y z => delta τ (x + (along f s y + along f' t z)) (Φ y z)) (y j.1) (y j.2)) :
    w ∈ (mean ν W).grid M ⟨f, f', s, t⟩ d y := by
  obtain ⟨left, right, row, column, diagonal⟩ := h
  simp only [card_divisionPoints a, card_divisionPoints b, Nat.cast_mul, Nat.cast_pow, zero_add, add_zero] at left right row column diagonal
  simp only [Invariant.grid, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, Invariant.mem_code, LinearMap.funLeft_apply, e]
  refine ⟨⟨fun j => ⟨_, ?_, fun _ => (double_comm ..).symm⟩, fun j => ⟨_, ?_, fun _ => rfl⟩⟩, ?_⟩
  · exact double_mem fun p => mem_cast (delta_mem (row _ (spot_mem_lines (f := f') (mem j) p))) rfl rfl fun _ => by rw [add_right_comm, add_assoc]
  · exact double_mem fun p => mem_cast (delta_mem (column _ (spot_mem_lines (f := f) (mem j) p))) rfl rfl fun _ => by rw [add_assoc]
  rintro rfl j
  refine ⟨_, diagonal_mem (c := y j) (Ψ := fun y z => delta τ (x + (along f s y + along f t z)) (Φ y z)) (fun z p y => ?_) (fun y p z => ?_)
    fun p q c e => ?_, fun p => by rw [p.2]⟩
  · simp only [left z p y, delta, along_add, map_add, pt_along (period_mem p), add_zero, map_smul]
  · simp only [right y p z, delta, along_add, map_add, pt_along (period_mem p), add_zero, map_smul]
  · exact mem_cast (delta_mem (diagonal rfl c (e ▸ sub_mem_lines (mem j) p q))) rfl rfl fun z => by
      rw [along_add, add_along, add_assoc, add_assoc, add_left_comm (along f s c)]

variable [HasDim R]

theorem count_eq (p : Plane τ ι f f') : W.count s t p = realDim (values W s t p) := congrArg realDim (values W s t p).span_eq

variable [EmbedsInFiniteFree R V]

theorem count_le (rank : Even W P r) {p : Plane τ ι f f'} {n} (h : p.Fits P n) : W.count s t p ≤ r * #p.Y * #p.Z := by
  have {y} (m : y ∈ p.lines) f (s : ι → ℤ) g i : along f s y g i ∈ P := by
    rw [along_apply, ← zsmul_eq_mul]; split
    exacts [zsmul_mem (h.lines m) _, zero_mem _]
  grw [count_eq, values_le, realDim_pi, sum_congr rfl fun q _ => rank _ _]
  · simp [mul_rotate r]
  · exact fun q _ g i => add_mem (h.x g i) (add_mem (this (p.Y_subset q.1.2) ..) (this (p.Z_subset q.2.2) ..))

theorem Window.deficit_le (w : Window ι τ ν P) (rank : Even W P r) (free : Free τ ν ⟨f, f', s, t⟩) {y : α → ℂ} {k l : Fin d → α} (hu : y ∘ k = u)
    (hv : y ∘ l = v) (mem : ∀ j, y j ∈ Y) (holds : ∀ i j, w.Holds (along f s (y i) + along f' t (y j)))
    (bound : 𝔼 x : w.A, (r * #(divisionPoints ν (τ f) u) * #(divisionPoints ν (τ f') v) - W.count s t (plane ν Y a b m x.1.lift)) ≤ r * ν ^ 4 * ε) :
    (mean ν W).deficit (vectors W w.Φ) ⟨f, f', s, t⟩ y k l ≤ (Nat.card (Fin d × Fin d) * w.gap + ε) * realDim (vectors W w.Φ) := by
  subst hu hv
  obtain ⟨σ, val⟩ : ∃ σ : (Fin d × Fin d) × (Fin ν × Fin ν) × Fin ν × Fin ν ≃ divisionPoints ν (τ f) (y ∘ k) × divisionPoints ν (τ f') (y ∘ l),
      ∀ p, (σ p).1.1 = spot (τ f) (y (k p.1.1)) p.2.1 ∧ (σ p).2.1 = spot (τ f') (y (l p.1.2)) p.2.2 :=
    ⟨(Equiv.prodProdProdComm ..).trans ((spotsEquiv a).prodCongr (spotsEquiv b)), by simp [spotsEquiv]⟩
  refine w.excess_top_le rank free (o := fun j : Fin d × Fin d => along f s (y (k j.1)) + along f' t (y (l j.2))) (fun j => holds (k j.1) (l j.2))
    (fun j ω => along f s (spot (τ f) (y (k j.1)) ω.1) + along f' t (spot (τ f') (y (l j.2)) ω.2)) (fun _ => along_divisionPoints _ _) σ
    (fun j ω => weight (τ f) d 0 (y (k j.1)) ω.1 * weight (τ f') d 0 (y (l j.2)) ω.2) (by simp)
    (fun x => values W s t (plane ν Y a b m x.1.lift)) (fun x _ h j ω => ?_) ?_ ?_
  · simpa only [SetLike.mem_coe, val] using values_le _ h (σ (j, ω)) trivial
  · rintro x _ ⟨Φ, h, rfl⟩ v e
    refine ⟨fun j => ⟨double ν (τ f) (τ f') d (fun y z => delta τ (x.1.lift + (along f s y + along f' t z)) (Φ y z)) (y j.1) (y j.2), ?_⟩,
      mem_grid h mem fun _ => rfl, funext fun j => Subtype.ext ?_⟩
    · rw [double_apply]
      refine sum_mem fun p _ => sum_mem fun q _ => Submodule.smul_of_tower_mem _ _ (delta_mem_vectors ?_ ?_)
      · rw [along_divisionPoints _ _ (p, q), ← add_assoc, add_right_comm, map_add, map_add, pt_lift]
        exact holds _ _ _ (w.torsion x.2 (free.torsion (p, q)))
      · rw [← add_assoc]; exact W.mem_fibre _ (h.column _ (spot_mem_lines (f := f) (mem _) _))
    · simp only [e, Fintype.sum_prod_type (α₁ := Fin ν × Fin ν), LinearMap.funLeft_apply, double_apply, LinearMap.coe_mk, AddHom.coe_mk, val,
        Prod.map_fst, Prod.map_snd]
  · refine (Eq.trans_le (expect_congr rfl fun x _ => ?_) bound).trans_eq ?_
    · rw [count_eq, Nat.card_prod, Nat.card_eq_finsetCard, Nat.card_eq_finsetCard, Nat.cast_mul, mul_assoc]
    · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
