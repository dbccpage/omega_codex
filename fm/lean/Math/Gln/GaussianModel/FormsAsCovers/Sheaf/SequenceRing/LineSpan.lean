import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.BoundedGeneration
import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.PolynomialModule

noncomputable section

namespace FormsAsCovers.Sheaf.Ring

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Polynomial
open Grand.Toric (seg)
open scoped ENNReal

variable {K E κ : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [Fintype κ] {d J Z n : ℕ} {Y : Variety K E d} {D h : Val E → ℝ} {ε : ℚ} {ψ : E}

theorem smul_mem_Γ {s ξ W W'} (m : s ∈ Y.𝒜 D) (k : ξ ∈ Y.Γ W) (l : ∀ G, D G + W G ≤ W' G) : s • ξ ∈ Y.Γ W' := Y.Γ_mono l (m W ξ k)
theorem mul_mem_𝒜 {s t W W'} (m : s ∈ Y.𝒜 D) (k : t ∈ Y.𝒜 W) (l : ∀ G, D G + W G ≤ W' G) : s * t ∈ Y.𝒜 W' := Y.𝒜_mono l (Y.mul_mem m k)

theorem exists_gcd_le (I : Submodule Y.Limᵐᵒᵖ Y.Lim) {x : κ → Y.Lim} (m : ∀ i, x i ∈ I) : ∃ y ∈ I, (∀ i, y ∣ x i) ∧
    Rk (Y.Γ D ⊓ (row x).range) ⊥ ≤ .ofReal (Y.vol D) * Rk I ⊥ := by
  obtain ⟨y, s, dvd⟩ := exists_sample (UltraPower K late) (Set.finite_range x)
  rw [Set.forall_mem_range] at dvd
  have mem : y ∈ I := (Submodule.span_le (R := (UltraPower K late)ᵐᵒᵖ) (p := ⟨I.toAddSubmonoid, fun c _ m => I.smul_mem (.op (emb _ Y.Lim c.unop)) m⟩)).2 (Set.range_subset_iff.2 m) s
  refine ⟨y, mem, dvd, le_trans (Rk.mono_left (inf_le_inf_left _ ?_)) ((Rk_range_le Y y D).trans ?_)⟩
  · choose a e using dvd
    rintro _ ⟨ξ, rfl⟩; exact ⟨∑ i, a i • ξ i, by simp [e, mul_smul]⟩
  · grw [ENNReal.ofReal_mul (by simp), ← Rk.mono_left (img_le.2 mem)]; simp

theorem Rk_matrix_le (M : Matrix Bool κ Y.Lim) (D) :
    Rk (.pi .univ (fun _ => Y.Γ D) ⊓ (LinearMap.pi fun b => row (M b)).range) ⊥ ≤ .ofReal (Y.vol D * Mx.rk M) := by
  classical
  have mem i : (M · i) ∈ Mx.img M := ⟨Pi.single i 1, by ext; simp⟩
  obtain ⟨_, ⟨c, m, rfl⟩, dvd, a⟩ := exists_gcd_le (D := D) ((Mx.img M).map (.proj true)) (x := M true) fun i => ⟨_, mem i, rfl⟩
  obtain ⟨v, e⟩ := OpField.regular (c true)
  obtain ⟨-, -, -, b⟩ := exists_gcd_le (D := D) ((Mx.img M ⊓ (LinearMap.proj true).ker).map (.proj false)) (x := fun i => M false i - c false * (v * M true i))
    fun i => ⟨_, ⟨sub_mem (mem i) ((Mx.img M).smul_mem (.op (v * M true i)) m), by obtain ⟨z, k⟩ := dvd i; simp [k, ← mul_assoc, e]⟩, rfl⟩
  grw [gauge_map_le] at b
  rw [ENNReal.ofReal_mul (by simp), show ENNReal.ofReal (Mx.rk M) = Rk (Mx.img M) ⊥ by simp, ← Rk.map_add_ker (.proj true) (Mx.img M), mul_add,
    ← Rk.map_add_ker (.proj true : (Bool → Y.Amb) →ₗ[(Values K)ᵐᵒᵖ] _)]
  refine add_le_add (le_trans (Rk.mono_left ?_) a) (le_trans (Rk.mono_left ?_) ((gauge_map_le _ (.single _ (fun _ => Y.Amb) false) _).trans b))
  · rintro _ ⟨_, ⟨m, ξ, rfl⟩, rfl⟩; exact ⟨m true trivial, ξ, rfl⟩
  · rintro _ ⟨⟨m, ξ, rfl⟩, z⟩
    replace z : ∑ i, M true i • ξ i = 0 := by simpa using z
    exact ⟨_, ⟨m false trivial, ξ, by simp [sub_smul, mul_smul, ← Finset.smul_sum, z]⟩, funext fun b => by cases b <;> simp [z]⟩

theorem le_gap {a x : ℝ≥0∞} {u l e c : ℝ} (h : a + x ≤ .ofReal u) (k : .ofReal l ≤ x + .ofReal e) (u0 : 0 ≤ u) (l0 : 0 ≤ l) (e0 : 0 ≤ e) (le : u + e - l ≤ c) :
    a ≤ .ofReal c := by
  grw [← le, ENNReal.ofReal_sub _ l0, ENNReal.ofReal_add u0 e0]
  exact ENNReal.le_sub_of_add_le_right (by simp) (by grw [k, ← add_assoc, h])

theorem exists_divide {Λ : Y.Limˣ} (a : Λ.1 ∈ Y.𝒜 0) (b : Λ⁻¹.1 ∈ Y.𝒜 0) (p : IsPolytope D) {P u} (m : u ∈ polys P (Y.Γ D))
    (z : value (Values K)ᵐᵒᵖ _ (Λ⁻¹.1 * Y.unit ψ) u = 0) : ∃ v ∈ polys P (Y.Γ D), times (Values K)ᵐᵒᵖ _ (C Λ.1 * X - C (Y.unit ψ)) v = u := by
  let V (ψ : E) (n : ℕ) := Y.Γ fun G => D G + max (G (n • ψ)) 0
  have eq (G : Val E) ψ (n : ℕ) : max (G (n • ψ)) 0 = n * max (G ψ) 0 := by simpa [seg] using congrFun (Toric.seg_nsmul n ψ) G
  have mono ψ : Monotone (V ψ) := fun _ _ l => Y.Γ_mono fun G => by simp only [eq]; gcongr
  have iff ψ {x} := Submodule.mem_iSup_of_directed (x := x) _ (mono ψ).directed_le
  have le ψ : Y.Γ D ≤ iSup (V ψ) := le_iSup_of_le 0 (by simp [V])
  have step ψ {s} (a : s ∈ Y.𝒜 0) x (m : x ∈ iSup (V ψ)) : (s * Y.unit ψ) • x ∈ iSup (V ψ) := ((iff ψ).1 m).elim fun n m => (iff ψ).2
    ⟨n + 1, smul_mem_Γ (Y.mul_mem a (Y.unit_mem fun G => le_max_left (G ψ) 0)) m fun G => by simp only [eq]; simp; linarith⟩
  obtain ⟨v, k, rfl⟩ := exists_quotient (step ψ b) (polys_mono P.le_succ (le ψ) m) z
  have other := quotient_mem (V := iSup (V (-ψ))) (fun x m => by
    simpa [← mul_smul, mul_assoc, (Y.commute_unit (-ψ) Λ⁻¹.1).left_comm, ← AddChar.map_add_eq_mul] using step _ a _ m) fun j => le _ (m.1 j)
  refine ⟨Λ⁻¹.1 • v, ⟨fun j => ?_, fun j l => by simp [k.2 j l]⟩, ?_⟩
  · obtain ⟨⟨s, x⟩, t, y⟩ := And.intro ((iff _).1 (k.1 j)) ((iff _).1 (other j))
    exact smul_mem_Γ b ((Y.Γ_exact p ((s + t) • ψ)).1.le ⟨mono _ (s.le_add_right t) x, by simpa [V] using mono _ (t.le_add_left s) y⟩) (by simp)
  · rw [← times_C (Λ := (Values K)ᵐᵒᵖ), ← Module.End.mul_apply, ← map_mul, sub_mul, mul_assoc, X_mul_C, ← mul_assoc, ← C_mul, ← C_mul, Λ.mul_inv, C_1, one_mul, Y.commute_unit]

variable (Y h J) in
abbrev box (n : ℕ) := polys (n * J) (Y.Γ ((n : ℝ) • h))

theorem times_box {p : Y.Lim[X]} {v a N} (z : 0 ≤ h) (m : v ∈ box J Y h n) (deg : p.natDegree ≤ a * J) (c : ∀ j, p.coeff j ∈ Y.𝒜 ((a : ℝ) • h)) (l : n + a ≤ N) :
    times (Values K)ᵐᵒᵖ _ p v ∈ box J Y h N :=
  times_mem m (by nlinarith) fun j _ k => smul_mem_Γ (c j) k fun G => by
    have : 0 ≤ h G := z G
    have : (n + a : ℝ) ≤ N := mod_cast l
    dsimp; nlinarith

theorem Rk_box (p : IsPolytope h) : Rk (box J Y h n) ⊥ = .ofReal (n ^ (d + 1) * (J * Y.vol h)) := by
  rw [gauge_polys, Y.Rk_Γ, vol_nat_smul Y p, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; congr 1; push_cast; ring

variable (Y h J Z ε κ) in
structure Line where
  polytope : IsPolytope h
  nonneg : 0 ≤ h
  pos : 0 ≤ ε
  le_one : ε ≤ 1
  σ : Bool → Y.Lim[X]
  D : Bool → κ → Y.Lim[X]
  deg (b) : (σ b).natDegree ≤ ⌊(ε * J : ℝ)⌋₊
  mem (b j) : (σ b).coeff j ∈ Y.𝒜 ((ε : ℝ) • h)
  onto (b) : ∃ z : ℕ, 1 - ε ≤ ‖(σ b).eval (z : Y.Lim)‖
  rank {z : ℕ} : z < Z * J → Mx.rk (.of fun b i => (D b i).eval (z : Y.Lim) * (σ b).eval (z : Y.Lim)) ≤ 1 + ε

def err (d n : ℕ) (ε : ℝ) : ℝ := (1 + ε) * (n + ε) ^ (d + 1) - (1 - ε) * n ^ (d + 1)

namespace Line

variable (S : Line κ J Z Y h ε)

abbrev mul (b) := times (Values K)ᵐᵒᵖ Y.Amb (S.σ b)

theorem Rk_ker (b n) : Rk (box J Y h n ⊓ LinearMap.ker (S.mul b)) ⊥ ≤ .ofReal (ε * (n ^ (d + 1) * (J * Y.vol h))) := by
  obtain ⟨z, l⟩ := S.onto b
  grw [gauge_ker_times _ _ z, Rk_ker_le, sub_le_comm.1 l, vol_nat_smul Y S.polytope, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  · exact le_of_eq (by congr 1; push_cast; ring)
  · simp

abbrev wide (_ : Line κ J Z Y h ε) (n : ℕ) := polys (n * J + ⌊(ε * J : ℝ)⌋₊) (Y.Γ (((n + ε : ℚ) : ℝ) • h))

theorem mul_mem (b) {v} (m : v ∈ box J Y h n) : S.mul b v ∈ S.wide n :=
  times_mem m (by simpa using S.deg b) fun j _ k => smul_mem_Γ (S.mem b j) k fun G => by simp; linarith

include S in
theorem floor_le : ⌊(ε * J : ℝ)⌋₊ ≤ J := Nat.floor_le_of_le (mul_le_of_le_one_left (by simp) (mod_cast S.le_one))

theorem wide_le : S.wide n ≤ box J Y h (n + 1) :=
  polys_mono (by linarith [S.floor_le]) (Y.Γ_mono fun G => mul_le_mul_of_nonneg_right (by simpa using mod_cast S.le_one) (S.nonneg G))

theorem le_wide : box J Y h n ≤ S.wide n := polys_mono (by simp) (Y.Γ_mono fun G => mul_le_mul_of_nonneg_right (by simpa using S.pos) (S.nonneg G))

include S in
theorem size_le {c : ℝ} (z : 0 ≤ c) :
    (n * J + ⌊(ε * J : ℝ)⌋₊ : ℕ) * ENNReal.ofReal (Y.vol (((n + ε : ℚ) : ℝ) • h) * c) ≤ .ofReal (c * (n + ε) ^ (d + 1) * (J * Y.vol h)) := by
  have := S.pos; have := vol_nonneg Y h
  rw [vol_smul Y S.polytope (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  push_cast
  grw [Nat.floor_le (by positivity)]; exact le_of_eq (by congr 1; ring)

theorem le_err (b) {a : ℝ≥0∞} (l : a + Rk ((box J Y h n).map (S.mul b)) ⊥ ≤ (n * J + ⌊(ε * J : ℝ)⌋₊ : ℕ) * ENNReal.ofReal (Y.vol (((n + ε : ℚ) : ℝ) • h) * (1 + ε))) :
    a ≤ .ofReal (err d n ε * (J * Y.vol h)) := by
  have := S.pos; have := vol_nonneg Y h
  exact le_gap (l.trans (S.size_le (by positivity))) (((Rk.map_add_ker (S.mul b) _).trans (Rk_box S.polytope)).ge.trans (add_le_add le_rfl (S.Rk_ker b n)))
    (by positivity) (by positivity) (by positivity) (le_of_eq (by unfold err; ring))

theorem Rk_coker (b n) : Rk (box J Y h n) ((box J Y h n).map (S.mul b)) ≤ .ofReal (err d n ε * (J * Y.vol h)) :=
  (Rk.mono_left S.le_wide).trans <| S.le_err b <| by
    rw [Rk.add_of_le (Submodule.map_le_iff_le_comap.2 fun _ => S.mul_mem b) bot_le, gauge_polys, Y.Rk_Γ]
    gcongr; exact le_mul_of_one_le_right (by simp) (by simpa using S.pos)

abbrev _root_.FormsAsCovers.Sheaf.Ring.values (θ : Bool → Y.Lim) : (Bool → ℕ →₀ Y.Amb) →ₗ[(Values K)ᵐᵒᵖ] Bool → Y.Amb := .pi fun b => value _ _ (θ b) ∘ₗ .proj b

def graph (n : ℕ) : Submodule (Values K)ᵐᵒᵖ (Bool → ℕ →₀ Y.Amb) := .pi .univ (fun _ => box J Y h n) ⊓
  ⨅ z : ℕ, (LinearMap.pi fun b => row fun i => (S.D b i).eval (z : Y.Lim) * (S.σ b).eval (z : Y.Lim)).range.comap (values fun _ => (z : Y.Lim))

theorem mem_graph (i v) (m : ∀ b, times (Values K)ᵐᵒᵖ _ (S.D b i) (S.mul b v) ∈ box J Y h n) :
    (fun b => times (Values K)ᵐᵒᵖ _ (S.D b i) (S.mul b v)) ∈ S.graph n := by
  classical
  exact ⟨fun b _ => m b, (Submodule.mem_iInf _).2 fun z => ⟨Pi.single i (value (Values K)ᵐᵒᵖ _ (z : Y.Lim) v), by ext; simp [Pi.single_apply, value_nat, mul_smul]⟩⟩

variable [Algebra ℚ K]

theorem Rk_axis {i} (one : ∀ b, S.D b i = 1) (l : n + 1 ≤ Z) : Rk (S.graph n ⊓ (LinearMap.proj true).ker) ⊥ ≤ .ofReal (err d n ε * (J * Y.vol h)) := by
  let A := S.graph (n + 1) ⊓ .pi .univ fun _ => S.wide n
  refine S.le_err true (le_trans (b := Rk A ⊥) ?_ ?_)
  · rw [← Rk.map_add_ker (.proj true) A, add_comm]
    refine add_le_add (Rk.mono_left ?_) (Rk.mono_left (inf_le_inf_right _ fun z m => ⟨⟨fun b k => S.wide_le (S.le_wide (m.1 b k)), m.2⟩, fun b k => S.le_wide (m.1 b k)⟩))
    rintro _ ⟨v, m, rfl⟩
    exact ⟨(S.mul · v), ⟨by simpa [one] using S.mem_graph i v fun b => by simpa [one] using S.wide_le (S.mul_mem b m), fun b _ => S.mul_mem b m⟩, rfl⟩
  let N := (Finset.range (n * J + ⌊(ε * J : ℝ)⌋₊)).inf fun z => (values fun _ => (z : Y.Lim)).ker
  have : A ⊓ N = ⊥ := eq_bot_iff.2 fun u m => funext fun b => eq_zero_of_values (isUnit_nat Y.Lim) (m.1.2 b trivial) fun z l =>
    congrFun (Submodule.mem_finsetInf.1 m.2 z (Finset.mem_range.2 l)) b
  rw [← this, Rk.self_inf]
  refine (Rk.finsetInf_le ..).trans ((Finset.sum_le_card_nsmul _ _ (.ofReal (Y.vol (((n + ε : ℚ) : ℝ) • h) * (1 + ε))) fun z m => ?_).trans (by simp))
  rw [← Rk.map_bot]
  refine le_trans (Rk.mono_left ?_) ((Rk_matrix_le _ _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (S.rank (z := z) (by nlinarith [Finset.mem_range.1 m, S.floor_le])) (by simp))))
  rintro _ ⟨u, m, rfl⟩
  exact ⟨fun b k => value_mem (nat_mem _ z) (m.2 b k), (Submodule.mem_iInf _).1 m.1.2 z⟩

theorem Rk_values {Λ : Bool → Y.Limˣ} (a : ∀ b, (Λ b).1 ∈ Y.𝒜 0 ∧ (Λ b)⁻¹.1 ∈ Y.𝒜 0) {i k} (one : ∀ b, S.D b i = 1)
    (rel : ∀ b, S.D b k = C (Λ b).1 * X - C (Y.unit ψ)) (u : Toric.lin ψ ≤ h) (j : 1 ≤ J) (l : n + 3 ≤ Z) :
    Rk ((S.graph n).map (values fun b => (Λ b)⁻¹.1 * Y.unit ψ) ⊓ (LinearMap.proj true).ker) ⊥ ≤
      .ofReal (err d n ε * (J * Y.vol h)) + .ofReal (err d (n + 2) ε * (J * Y.vol h)) := by
  set f := values fun b => (Λ b)⁻¹.1 * Y.unit ψ
  let L b := times (Values K)ᵐᵒᵖ Y.Amb (S.D b k)
  let A (V : Submodule _ _) := (S.graph n ⊓ (V.map (L true)).comap (.proj true)).map f
  refine (Rk.mono_left (X' := A (box J Y h n)) ?_).trans ((Rk.triangle _ (A ((box J Y h n).map (S.mul true))) _).trans (add_le_add ?_ ?_))
  · rintro _ ⟨⟨z, m, rfl⟩, e⟩
    exact ⟨z, ⟨m, by simpa only [← rel] using! exists_divide (a true).1 (a true).2 (S.polytope.natCast_smul n) (m.1 true trivial) e⟩, rfl⟩
  · grw [Rk.map_le, Rk.inf_inf, Rk.comap_le, Rk.map_le, S.Rk_coker]; simp
  refine le_trans (Rk.mono_left ?_) ((gauge_map_le _ f _).trans (S.Rk_axis one l))
  rintro _ ⟨z, ⟨m, _, ⟨v, box, rfl⟩, e⟩, rfl⟩
  refine ⟨z - fun b => L b (S.mul b v), ⟨(S.graph _).sub_mem ⟨fun b k => S.wide_le (S.le_wide (S.wide_le (S.le_wide (m.1 b k)))), m.2⟩
    (S.mem_graph k v fun b => times_box (a := 1) S.nonneg (S.wide_le (S.mul_mem b box)) ?_ (fun t => ?_) le_rfl), sub_eq_zero.2 e.symm⟩, ?_⟩
  · rw [rel]; exact le_trans (b := 1) (by compute_degree) (by omega)
  · rw [rel, coeff_sub, coeff_C_mul_X, coeff_C, Nat.cast_one, one_smul]
    refine sub_mem ?_ ?_ <;> split_ifs
    exacts [Y.𝒜_mono S.nonneg (a b).1, zero_mem _, Y.unit_mem u, zero_mem _]
  rw [map_sub, sub_eq_self]
  refine funext fun b => (value_times (fun t => ?_) _).trans (by simp [rel])
  rw [rel, coeff_sub, coeff_C_mul_X, coeff_C]
  refine .sub_right ?_ ?_ <;> split_ifs
  exacts [.mul_left (Commute.refl _).units_inv_left (Y.commute_unit ..), .zero_right _, (Y.commute_unit ..).symm, .zero_right _]

end Line

end FormsAsCovers.Sheaf.Ring
