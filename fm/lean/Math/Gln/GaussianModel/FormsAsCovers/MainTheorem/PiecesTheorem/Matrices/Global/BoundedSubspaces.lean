import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.FamilySpan

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound Matrix NearSectionPair MulOpposite
open Free (act)

variable {F Ω P J ι κ : Type} [OpField F] [OpField Ω] [OpField J] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} [Fintype ι]
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {φ : F →ₒ Ω} (W : Plane S φ T.reserved) {𝒪 : Order Y.C F} {a : ι → Deg H} {b : κ → Deg H} {k : ι → ℕ} {u v : ℝ × ℝ} {ε : ℝ}
  {U : Set Site}

theorem blockDiagonal'_mulVec [DecidableEq ι] {α β : ι → Type} [∀ i, Fintype (β i)] (x : ∀ i, Matrix (α i) (β i) J) (y i r) : (blockDiagonal' x *ᵥ y) ⟨i, r⟩ = (x i *ᵥ (y ⟨i, ·⟩)) r := by
  rw [mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single i fun _ n => Finset.sum_eq_zero fun _ _ => by rw [blockDiagonal'_apply_ne _ _ _ n.symm, zero_mul]]
  simp only [blockDiagonal'_apply_eq]; rfl

theorem add_le_norm_mul (a b : J) : ‖a‖ + ‖b‖ ≤ ‖a * b‖ + 1 := by
  simpa [Mx.rk_diagonal, add_comm] using Mx.rk_sylvester (diagonal fun _ : Unit => a) (diagonal fun _ => b)

theorem norm_le_rk (x : Matrix ι Unit J) (i) : ‖x i ()‖ ≤ Mx.rk x :=
  le_trans (by rw [show x.submatrix _ _ = diagonal fun _ => x i () by ext; simp, Mx.rk_diagonal]; simp) (Mx.rk_submatrix_le x (fun _ : Unit => i) id)

theorem exists_trimmed (z a : J) : ∃ t : J, ∀ {R : Type} [Ring R] (f : J →+* R) y, f t ∣ y ↔ f z ∣ y ∧ f z ∣ f a * y := by
  obtain ⟨i, e⟩ := OpField.regular z
  obtain ⟨w, eq⟩ : ∃ w, a * z - z * i * (a * z) = w := ⟨_, rfl⟩
  obtain ⟨j, k⟩ := OpField.regular w
  refine ⟨z * (1 - j * w), fun f y => ⟨fun h => ⟨(map_dvd f (dvd_mul_right ..)).trans h, .trans (map_mul f .. ▸ map_dvd f ⟨i * (a * z) * (1 - j * w), sub_eq_zero.1 ?_⟩) (mul_dvd_mul_left _ h)⟩, ?_⟩⟩
  swap; · rw [← mul_assoc, ← mul_assoc z, ← mul_assoc z, ← sub_mul, eq, mul_one_sub, ← mul_assoc, k, sub_self]
  rintro ⟨⟨x, rfl⟩, t, h⟩
  have null : f w * x = 0 := by rw [← eq, map_sub, sub_mul, map_mul f (z * i), mul_assoc, map_mul f a, mul_assoc, h, ← mul_assoc, ← map_mul, e, sub_self]
  exact ⟨x, by simp [mul_assoc, sub_mul, null]⟩

namespace Plane

theorem sample_ring {z} (h : S.IsSample u z) (p : 0 ≤ u) : up W.j z ∈ W.ring := (eventually_ge_atTop u).mono fun _ l => (W.up_comp z).symm ▸ W.mono l (W.sample p h)

structure Commutes (U : Set Site) (u : ℝ × ℝ) (z : Up F) : Prop where
  nonneg : 0 ≤ u
  poly : S.IsPoly u z
  lies : Lies T.reserved z
  out {v t : ℝ × ℝ} : 0 ≤ v → v + u = t → ∀ x : W.Γ v, ∃ x' : W.Γ t, ∀ ⦃w y⦄, v ≤ w → Lies U y → y ∈ W.wide (w - v) → W.κ (w + u) (W.act t _ y x') = z • W.κ w (W.act v w y x)

theorem commutes_one (p : 0 ≤ u) : W.Commutes U u 1 := ⟨p, Pads.IsPoly.one.mono p, .of_fixed smul_one, fun {v t} z e x => ⟨W.act v t 1 x, fun w y l _ m => by
  subst e
  rw [one_smul, ← W.act_one (z.trans l) (le_add_of_nonneg_right p), W.act_act m (W.one_mem (by simpa)), W.act_act (W.one_mem (by simpa)) (by simpa), one_mul, _root_.mul_one]⟩⟩

def IsStable (U : Set Site) (𝒵 : T.Family L a) : Prop := ∀ ⦃u z⦄, W.Commutes U u z → ∀ ⦃v⦄, ∀ x ∈ 𝒵 v, (fun i => Free.act L _ _ (up T.ι z) (x i)) ∈ 𝒵 (v + u)

variable {W} {𝒵 : T.Family L a} [Serves Y.C F]

variable (W L) in
def IsLinear (U : Set Site) (f : ∀ j i, T.Maps M (a i) (b j)) : Prop := ∀ ⦃u z⦄, W.Commutes U u z → ∀ ⦃v⦄ x,
  push L f (v + u + 1) (fun i => Free.act L _ _ (up T.ι z) (x i)) = fun j => Free.act L _ _ (up T.ι z) (push L f (v + 1) x j)

theorem isLinear {R : T.Room} {s : κ → ι → _} (h : ∀ j i, R.Fresh (a i) (b j) (s j i)) : W.IsLinear L U fun j i => (h j i).free.maps M := fun u z c v x => funext fun j => by
  rw [push_apply, push_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h j i).lim, (h j i).lim]
  exact (((h j i).add _).comm L (by simpa using T.poly_mem c.nonneg c.poly) ((up T.ι).lies_iff.2 (c.lies.mono R.le)) (by abel) _).symm

omit [Serves Y.C F] in
theorem IsStable.map (h : W.IsStable U 𝒵) {f : ∀ j i, T.Maps M (a i) (b j)} (l : W.IsLinear L U f) : W.IsStable U fun v => (𝒵 v).map (push L f _) :=
  fun _ _ c _ _ ⟨x, m, e⟩ => ⟨_, h c x m, e ▸ l c x⟩

omit [Serves Y.C F] in
theorem IsStable.inf (h : W.IsStable U 𝒵) {f : ∀ j i, T.Maps M (a i) (a j)} (l : W.IsLinear L U f) : W.IsStable U fun v => 𝒵 v ⊓ (𝒵 v).comap (push L f _) :=
  fun _ _ c _ x m => ⟨h c x m.1, Submodule.mem_comap.2 (by rw [l c]; exact h c _ m.2)⟩

variable (A : ∀ i, T.Frame L 𝒪 (a i) (k i))

theorem Vectors.exists_stable (p : W.Vectors M a) (plain : ∀ i g, T.IsPlain (p.e i g)) : ∃ (U : Set Site) (𝒵 : _), U.Countable ∧ W.IsStable U 𝒵 ∧ W.Matches A 𝒵 (Mx.img (p.val A)) := by
  obtain ⟨⟨U, count, on⟩, u, z, m⟩ := And.intro (exists_lies fun r c => up W.ψ (p.y r c)) ((eventually_ge_atTop 0).and (eventually_all.2 fun r => eventually_all.2 (p.mem r))).exists
  refine ⟨U, fun v => if u ≤ v then (p.lin L u v).range else ⊥, count, fun w t h v x k => ?_, fun ε pos => (p.matches A z m ε pos).imp fun _ => .imp_right fun k => k.mono
    fun _ k => (k.and (eventually_ge_atTop u)).mono fun _ k => by simpa only [k.2, ite_true] using k.1⟩
  by_cases l : u ≤ v <;> simp only [l, ite_true, ite_false] at k
  swap; · simp only [(Submodule.mem_bot _).1 k, Pi.zero_apply, LinearMap.map_zero]; exact Submodule.zero_mem _
  obtain ⟨x, rfl⟩ := k
  choose y e using fun c => h.out (sub_nonneg.2 l) (sub_add_eq_add_sub ..) (x c)
  simp only [le_add_of_le_of_nonneg l h.nonneg, ite_true]
  refine ⟨y, funext fun i => ?_⟩
  simp only [Vectors.lin_apply, map_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => ?_
  have pos := add_nonneg (z.trans l) h.nonneg
  have high := W.κ_mem pos (W.act _ _ (up W.ψ (p.y ⟨i, g⟩ c)) (y c))
  obtain ⟨ξ, good, eq⟩ := plain i g
  rw [W.Ψ_apply L _ pos, W.Ψ_apply L _ (z.trans l)]
  rw [e c (sub_le_self v z) ((on.apply _).apply c) ((sub_sub_cancel v u).symm ▸ m ..)] at high ⊢
  simp only [← eq, π_plain]
  exact T.π_act L good (T.poly_mem h.nonneg h.poly) (le_of_eq (by abel)) (W.κ_mem (z.trans l) _) high

variable (W) in
structure Bounds (j : J →+* Up W.E) : Prop where
  const (c : Up Y.C) : up W.j (emb _ (Up F) c) ∈ j.range
  sample {v : ℝ × ℝ} {z : Up F} : S.IsSample v z → up W.j z ∈ j.range
  ratio (x : J) : ∀ ε > 0, ∃ a b, j a ∈ W.ring ∧ j b ∈ W.ring ∧ 1 - ε ≤ ‖b‖ ∧ ‖x * b - a‖ ≤ ε

namespace Bounds
variable {j : J →+* Up W.E} (h : W.Bounds j)
include h

theorem common (x : ι → J) (p : 0 < ε) : ∃ b, IsUnit b ∧ ∀ i, ∃ a, j a ∈ W.ring ∧ ‖x i * b - a‖ ≤ ε := by
  classical
  have all (s : Finset ι) : ∀ ε > 0, ∃ b, 1 - ε ≤ ‖b‖ ∧ ∀ i ∈ s, ∃ a, j a ∈ W.ring ∧ ‖x i * b - a‖ ≤ ε := by
    refine s.induction (fun _ p => ⟨1, by simpa using p.le, by simp⟩) fun i s _ k ε p => ?_
    obtain ⟨b, u, k⟩ := k _ (half_pos p)
    obtain ⟨a, c, m, n, v, l⟩ := h.ratio (x i * b) _ (half_pos p)
    refine ⟨b * c, by linarith [add_le_norm_mul b c], Finset.forall_mem_insert .. |>.2 ⟨⟨a, m, by rw [← mul_assoc]; linarith⟩, fun i m => ?_⟩⟩
    obtain ⟨a, m, l⟩ := k i m
    exact ⟨a * c, map_mul j .. ▸ mul_mem m n, by grw [← mul_assoc, ← sub_mul, Laurent.rank_mul_le_left, l]; linarith⟩
  obtain ⟨b, large, k⟩ := all .univ _ (half_pos p)
  obtain ⟨_, ⟨u, rfl⟩, e⟩ := exists_unit_regular b
  refine ⟨_, u⁻¹.isUnit, fun i => (k i (by simp)).imp fun a => .imp_right fun l => ?_⟩
  have null := add_le_norm_mul ((u⁻¹.1 - b) * u) b
  rw [show (u⁻¹.1 - b) * u * b = 0 by simp [sub_mul, e], norm_zero] at null
  grw [norm_sub_le_norm_sub_add_norm_sub _ (x i * b), ← mul_sub, Laurent.rank_mul_le_right, ← u.mul_inv_cancel_right (_ - b), Laurent.rank_mul_le_left]; linarith

theorem exists_row {a k} (gen : T.Generates L a) (A : T.Frame L 𝒪 a k) {x : Fin k → J} (fix : W.lift A.one *ᵥ (j ∘ x) = j ∘ x) (p : 0 < ε) : ∃ t : Fin k → J, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ m in atTop, ∀ b (c : Fin k → J),
    (∀ i, j (c i) ∈ W.ring ∧ ‖t i * b - c i‖ ≤ η) → ∃ (e : Fin m → T.Letter M a) (y : Fin m → Up W.E) (z : Fin k → J), (∀ g, T.IsPlain (e g) ∧ y g ∈ W.ring) ∧
      ∀ i, ∑ g, up W.j (A.G (e g) i) * y g = j (z i) ∧ ‖x i * b - z i‖ ≤ ε := by
  obtain ⟨r, e, base, -, q, s, hq, hs, eq, large⟩ := A.narrow one_pos (half_pos p)
  replace eq : W.lift A.one * W.lift q = W.lift (mx A.G e) * W.lift s := Matrix.map_mul.symm.trans ((congrArg W.lift eq).trans Matrix.map_mul)
  rw [← rk_hom (up W.j) q] at large
  obtain ⟨⟨q, same⟩, π, one⟩ : (∃ z : Matrix _ _ J, z.map j = q.map (up W.j)) ∧ ∃ z : Matrix _ _ J, z.map j = W.lift A.one :=
    ⟨⟨_, Matrix.ext fun a b => (h.sample (hq a b)).choose_spec⟩, _, Matrix.ext fun a b => (h.const (A.P a b)).choose_spec⟩
  obtain ⟨w, reg, -⟩ := Mx.regular q
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt (half_pos p) k
  refine ⟨w *ᵥ x, mem_of_superset (Ioc_mem_nhdsGT pos) fun η le => (eventually_ge_atTop r).mono fun m l b c k => ?_⟩
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  obtain ⟨o, plain⟩ : ∃ o : T.Letter M a, T.IsPlain o := ⟨_, 0, ⟨⟨fun _ _ => by simp, by simp⟩, gen.big, gen.steady⟩, rfl⟩
  refine ⟨Fin.append e fun _ => o, Fin.append (W.lift s *ᵥ (j ∘ c)) 0, (π * q) *ᵥ c, fun g => ?_, fun i => ⟨?_, ?_⟩⟩
  · refine Fin.addCases (fun g => ?_) (fun _ => by simpa) g
    simp only [Fin.append_left]
    exact ⟨(A.mem (base g)).1, W.ring.sum_mem (t := .univ) fun i _ => W.ring.mul_mem (W.sample_ring (hs g i) (by norm_num [Prod.le_def])) (k i).1⟩
  · rw [RingHom.map_mulVec, Matrix.map_mul, one, same, eq, ← mulVec_mulVec]; simp [Fin.sum_univ_add, -mulVec_mulVec]; rfl
  replace fix : π *ᵥ x = x := funext fun i => (AddMonoidHomClass.isometry_of_norm _ (norm_hom j)).injective (by rw [RingHom.map_mulVec, one, fix]; rfl)
  have split : op b • x - (π * q) *ᵥ c = (π * (1 - q * w)) *ᵥ (op b • x) + (π * q) *ᵥ (op b • (w *ᵥ x) - c) := by
    simp only [mulVec_sub, mulVec_smul, mulVec_mulVec, mul_one_sub, sub_mulVec, fix, mul_assoc, smul_sub]; abel
  refine (congrArg (‖· i‖) split).trans_le ((norm_add_le_of_le (r₁ := ε / 2) ?_ (norm_sum_le_of_le (n := fun _ => δ) .univ fun l _ => (Laurent.rank_mul_le_right ..).trans ((k l).2.trans le.2))).trans (by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; linarith only [small]))
  refine (norm_le_rk (π * (1 - q * w) * replicateCol Unit (op b • x)) i).trans ?_
  have l := Mx.rk_sylvester (1 - q * w) q
  rw [one_sub_mul, reg, sub_self, Mx.rk_zero] at l
  grw [Mx.rk_mul_le_left, Mx.rk_mul_le_right]
  rw [← same, Mx.rk_map (norm_hom j)] at large; linarith

variable (gen : ∀ i, T.Generates L (a i))
include gen

theorem exists_vector {x : (Σ i, Fin (k i)) → J} (fix : ∀ i, W.lift (A i).one *ᵥ (j ∘ (x ⟨i, ·⟩)) = j ∘ (x ⟨i, ·⟩)) (pos : 0 < ε) : ∃ (p : W.Vectors M a) (b : J) (z : _ → J),
    (∀ i g, T.IsPlain (p.e i g)) ∧ Mx.img (p.val A) = Mx.img (replicateCol Unit (j ∘ z)) ∧ IsUnit b ∧ ∀ r, ‖x r * b - z r‖ ≤ ε := by
  choose t all using fun i => h.exists_row (gen i) (A i) (fix i) pos
  obtain ⟨η, all, p⟩ := ((eventually_all.2 all).and self_mem_nhdsWithin).exists
  obtain ⟨⟨m, all⟩, b, unit, near⟩ := And.intro (eventually_all.2 all).exists (h.common (Sigma.uncurry t) p)
  choose c near using near
  choose e y z mem val using fun i => all i b _ (near ⟨i, ·⟩)
  exact ⟨⟨Fin m, Unit, e, .of fun r _ => y r.1 r.2, fun _ _ => (mem ..).2⟩, b, Sigma.uncurry z, (mem · · |>.1), congrArg _ (Matrix.ext fun _ _ => (val ..).1), unit, fun _ => (val ..).2⟩

variable [DecidableEq ι] {p q : (Σ i, Fin (k i)) → J} (pq : p ⬝ᵥ q = 1) (qp : vecMulVec (j ∘ q) (j ∘ p) = blockDiagonal' fun i => W.lift (A i).one)

variable (j q) in
abbrev _root_.FormsAsCovers.Summit.Prime.Yoneda.unfolded (z : J) := Mx.img (replicateCol Unit fun r => j (q r * z))

include pq qp

theorem exists_near (x : J) (pos : 0 < ε) : ∃ (V : W.Vectors M a) (b z : J), (∀ i g, T.IsPlain (V.e i g)) ∧ Mx.img (V.val A) = unfolded j q z ∧ IsUnit b ∧ ‖x * b - z‖ ≤ ε := by
  have val (y : _ → J) (i r) : (W.lift (A i).one *ᵥ (j ∘ (y ⟨i, ·⟩))) r = j (q ⟨i, r⟩ * p ⬝ᵥ y) := by
    refine (blockDiagonal'_mulVec (fun i => W.lift (A i).one) (j ∘ y) i r).symm.trans ?_
    rw [← qp]; simp [mulVec, dotProduct, vecMulVec, Finset.mul_sum, mul_assoc]
  obtain ⟨η, z, small⟩ := exists_pos_mul_lt pos (Fintype.card (Σ i, Fin (k i)))
  have back : p ⬝ᵥ (q · * x) = x := by simp only [dotProduct, ← mul_assoc, ← Finset.sum_mul]; exact (congrArg (· * x) pq).trans (one_mul x)
  obtain ⟨V, b, z, plain, eq, unit, near⟩ := h.exists_vector A gen (x := (q · * x)) (fun i => funext fun r => (val (q · * x) i r).trans (by rw [back]; rfl)) z
  obtain ⟨w, e⟩ : j ∘ z ∈ Mx.img (V.val A) := eq.ge ⟨1, by ext; simp [mulVec, dotProduct]⟩
  refine ⟨V, b, p ⬝ᵥ z, plain, eq.trans (congrArg (Mx.img <| replicateCol _ ·) (funext fun ⟨i, r⟩ => .trans ?_ (val z i r))), unit, ?_⟩
  · have k : j ∘ (z ⟨i, ·⟩) = W.lift (mx (A i).G (V.e i)) *ᵥ (.of (V.y ⟨i, ·⟩) *ᵥ w) := by rw [mulVec_mulVec]; exact funext fun r => congrFun e.symm ⟨i, r⟩
    refine (congrFun k r).trans ?_
    have fix : (A i).one * mx (A i).G (V.e i) = mx (A i).G (V.e i) := Matrix.ext fun r g => congrFun ((A i).fix (V.e i g)) r
    rw [k, mulVec_mulVec _ (W.lift (A i).one), ← Matrix.map_mul, fix]
  rw [← back, dotProduct, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ η fun r _ => ?_).trans ((nsmul_eq_mul ..).trans_le small.le))
  rw [mul_assoc, ← mul_sub]; exact (Laurent.rank_mul_le_right ..).trans (near r)

theorem exists_matches (c : T.Clears) (x : J) (pos : 0 < ε) : ∃ (b z : J) (U : Set Site), IsUnit b ∧ ‖x * b - z‖ ≤ ε ∧ U.Countable ∧ ∀ (f : ∀ j i, T.Maps M (a i) (a j)) (s t), W.IsLinear L U f →
    W.lift (pushMat A A f) *ᵥ (j ∘ q) = op (j s) • (j ∘ q) → (∀ y, j t ∣ y ↔ j z ∣ y ∧ j z ∣ j s * y) → ∃ 𝒵, W.IsStable U 𝒵 ∧ W.Matches A 𝒵 (unfolded j q t) := by
  obtain ⟨V, b, z, plain, eq, unit, near⟩ := h.exists_near A gen pq qp x pos
  obtain ⟨U, 𝒵, count, stable, m⟩ := V.exists_stable A plain
  have mem {z y} : y ∈ unfolded j q z ↔ ∃ w, j z ∣ w ∧ op w • (j ∘ q) = y := ⟨fun ⟨w, e⟩ => ⟨_, ⟨w (), rfl⟩, .trans (by ext; simp [mulVec, dotProduct, mul_assoc]) e⟩,
    by rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨fun _ => w, by ext; simp [mulVec, dotProduct, mul_assoc]⟩⟩
  have inj {x y : Up W.E} (e : op x • (j ∘ q) = op y • (j ∘ q)) : x = y := by simpa [← RingHom.map_dotProduct, pq] using congrArg ((j ∘ p) ⬝ᵥ ·) e
  refine ⟨b, z, U, unit, near, count, fun f s t linear e k => ⟨_, stable.inf linear, ?_⟩⟩
  have val (w) : Mx.lin (W.lift <| pushMat A A f) (op w • (j ∘ q)) = op (j s * w) • (j ∘ q) := (mulVec_smul ..).trans (by rw [e, smul_smul]; rfl)
  have same : unfolded j q z ⊓ (unfolded j q z).comap (Mx.lin (W.lift <| pushMat A A f)) = unfolded j q t := Submodule.ext fun y => by
    simp only [Submodule.mem_inf, Submodule.mem_comap, mem, k]
    exact ⟨by rintro ⟨⟨w, a, rfl⟩, _, b, e⟩; exact ⟨w, ⟨a, inj (e.trans (val w)) ▸ b⟩, rfl⟩, by rintro ⟨w, ⟨a, b⟩, rfl⟩; exact ⟨⟨w, a, rfl⟩, _, b, (val w).symm⟩⟩
  rw [eq] at m
  refine same ▸ m.inf A m c f fun ε pos => ?_
  obtain ⟨V, _, w, -, eq, ⟨b, rfl⟩, near⟩ := h.exists_near A gen pq qp t pos
  have le {x y w} (d : y ∣ w) : Products.xs (unfolded j q x) (unfolded j q y) ≤ ‖x - w‖ := by
    grw [Products.relLength_mono₂ (A' := unfolded j q (x - w) ⊔ unfolded j q y) ?_ le_rfl, Products.relLength_sup_self, Products.relLength_mono₂ le_rfl bot_le]
    · refine (mass_img _).trans_le (le_trans (le_of_eq (congrArg _ ?_)) ((Mx.rk_mul_le_right (replicateCol Unit (j ∘ q)) (diagonal fun _ => j (x - w))).trans (by simp [Mx.rk_diagonal, -map_sub, norm_hom])))
      ext; simp [-map_sub]
    intro _ m; obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := mem.1 m
    exact Submodule.mem_sup.2 ⟨_, mem.2 ⟨_, ⟨r, rfl⟩, rfl⟩, _, mem.2 ⟨_, (map_dvd j d).mul_right r, rfl⟩, by rw [← add_smul, ← op_add, ← add_mul, ← map_add, sub_add_cancel]⟩
  rw [same]
  refine ⟨V, eq ▸ ⟨(le (dvd_mul_right w b⁻¹.1)).trans ?_, (le (dvd_mul_right t b)).trans (by rwa [norm_sub_rev])⟩⟩
  nth_rw 1 [← b.mul_inv_cancel_right t]; grw [← sub_mul, Laurent.rank_mul_le_left, near]

end FormsAsCovers.Summit.Prime.Yoneda.Plane.Bounds
