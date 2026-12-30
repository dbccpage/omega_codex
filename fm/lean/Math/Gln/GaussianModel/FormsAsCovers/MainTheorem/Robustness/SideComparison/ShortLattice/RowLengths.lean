import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.ApproximateAnnihilation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.BaseEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Bridge Set Filter Topology Tests.Filtration Summit.Model.Over
open Grand.Variety (ev od)
open scoped ENNReal NNReal Grand.Volume
variable {P : Type} [Divisors P] {d N ν r : ℕ} {X X₁ : Summit.Model P d} {H : (convex P).Convex}

local instance : SetLike.GradedMonoid X.self.secs := { one_mem := by simpa using emb_const_mem_sections (Y := X.self) 1, mul_mem := fun _ _ _ _ => mul_mem_sections_add }

theorem Bridge.Times.len_step {K R N A β : Type} [OpField K] [Variety.Consts K X.self.Fn] {S : Bridge.Whole K X.self.Fn} [Ring R] [AddCommGroup N] [Module R N] [AddCommGroup A]
    [Module R A] (τ : Times S R N A) (G : QuaternionForms.Gauge R) (O) {T} (room : HasRoom T) {g : P → ℝ} (cv : IsConvex g) (U : β → Submodule R N) {D D' : β → P → ℝ}
    (far : ∀ b, IsConvex (D b - d • g)) (eq : ∀ b, D' b = D b + g) : G (⨆ b, τ.prod O T (U b) (D' b)) ⊥ ≤ (d + 1) * G (⨆ b, τ.prod O T (U b) (D b)) ⊥ := by
  obtain ⟨⟨J, e⟩, y, chart, -⟩ := And.intro room.exists_range (Diagonal.PartialClassEmbedding.exists_ground X.self cv)
  refine (G.mono_left (iSup_le fun b => Submodule.span_le.2 ?_)).trans ((G.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ =>
    (G.anti_right (Submodule.map_bot _).le).trans (G.map_le (τ.act J (X.self.fn (y i))) (⨆ b, τ.prod O T (U b) (D b)) ⊥)).trans_eq (by simp)))
  rintro _ ⟨s, m, off, u, i, ξ, j, rfl⟩
  obtain ⟨s, rfl⟩ := Diagonal.True.exists_eq_move (e ▸ off)
  obtain ⟨γ, same⟩ := QuaternionForms.exists_move_eq J s
  obtain ⟨s, has, rfl⟩ : s ∈ X.self.secs (D' b) := by simpa [same] using smul_mem_sections_of_mem γ⁻¹ m
  obtain ⟨z, mem, rfl⟩ := Summit.Model.exists_sum_of_koszul (N := fun k => X.self.all.sec (D b - d • g + k • g)) (X.self.sec_le (le_of_eq ((eq b).trans (by module))) has)
    fun _ => koszul_of_isChart chart (far b)
  rw [τ.x_mul]
  change τ.act J (X.self.fn _) _ ∈ (_ : Submodule R A)
  simp only [Subring.mem_center_iff.1 (y _).2 (z _), map_sum, map_mul, LinearMap.sum_apply]
  exact Submodule.sum_mem_iSup fun k => ⟨_, Submodule.mem_iSup_of_mem b (Submodule.subset_span ⟨_, move_mem_sections_of_mem J ⟨_, X.self.sec_le (sub_add_cancel ..).le (mem k), rfl⟩,
    (QuaternionForms.lies_move J (OpField.lies _)).mono (by simp [e]), u, i, ξ, j, τ.x_mul ..⟩), rfl⟩

namespace Join.Short
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V] {y : X.self.Fn →+* Module.End R V} {F K : Deg H → Submodule R V} (G : QuaternionForms.Gauge R) {a b p : Deg H}

theorem Stable.len_le (h : Stable y F) (cv : IsConvex (b - a).1) : G (F a) ⊥ ≤ G (F b) ⊥ := by
  obtain ⟨t, unit, broad⟩ := Summit.Model.Effective.of_convex (X := X) cv X.self
  rw [← G.map_eq ((Module.End.isUnit_iff _).1 ((unit.map X.self.fn).map y)).1]
  exact G.mono (Submodule.map_le_iff_le_comap.2 (h ⟨t, one_mul t ▸ broad.mem cv (zero_add _).le (X.self.all.one le_rfl), rfl⟩)) bot_le

theorem Stable.mono (h : Stable y F) (l : a.1 ≤ b.1) : F a ≤ F b := by
  simpa [Module.End.one_eq_id] using h (a := a) (b := b) ⟨1, X.self.all.one (sub_nonneg.2 l), map_one X.self.fn⟩

theorem Slower.gauge_copies (f : Slower X X₁) (h : Stable y F) (k : Stable y K) (a b) : G ((f.copies ν h).row a) ((f.copies ν k).row b) = ν * G (F a) (K b) := by
  simp [G.pi]

theorem Slower.exists_row_le_of_unit (f : Slower X X₁) (h : Stable y F) (k : Stable y K) {u : X.self.Fnˣ} (mem : u.1 ∈ X.self.secs ↑(b - p) ∧ u⁻¹.1 ∈ X.self.secs ↑(p - b)) {D : Set (P → ℝ)}
    (pos : ∀ g ∈ D, 0 ≤ g) {W} (le : ∀ j ∈ Icc 1 r, ∀ g : Deg H, g.1 ∈ D → ∀ s ∈ X.self.secs ↑(N • b - (j • b + g)), F (j • b) ≤ Submodule.comap (y s) W) :
    ∃ J ≤ f.copies ν h, (∀ j ∈ Icc 1 r, ∀ g : Deg H, g.1 ∈ D → (f.copies ν h).row (j • p) ≤ J.row (j • p + g)) ∧
      G (J.row (N • p)) ((f.side ν h k).N.row (N • p)) ≤ ν * G W (K (N • b)) := by
  have sub : (f.copies ν h).moved (Whole.killed (D := D) (N := r) (h := p)) ≤ f.copies ν h := fun a => iSup₂_le <| by
    rintro _ ⟨j, -, g, m, rfl⟩
    exact iSup₂_le fun x i => Submodule.map_le_iff_le_comap.2 fun _ v l t =>
      h (IsCleared.sections_le_of_le (sub_le_sub_left (le_add_of_nonneg_right (pos _ m)) _) (f.mem (value_mem i))) (v l t)
  refine ⟨_, sub, fun j i g m => Sub.le_moved _ (by exact ⟨j, Finset.mem_Icc.2 i, g, m, rfl⟩), ?_⟩
  refine ((G.anti_right (inf_le_inf_right _ (sub _))).trans_eq (G.self_inf ..)).trans ((G.mono (iSup₂_le ?_) (Submodule.pi_mono fun _ _ => Submodule.map_le_iff_le_comap.2
    (k (a := N • b) (IsCleared.sections_le_of_le (le_of_eq (by push_cast; module)) (SetLike.pow_mem_graded N mem.2))))).trans
      ((G.pi (fun _ => W.map (y (u⁻¹.1 ^ N))) _).trans_le (by grw [G.map_le]; simp)))
  rintro _ ⟨j, i, g, m, rfl⟩
  refine iSup₂_le fun x o => Submodule.map_le_iff_le_comap.2 fun ξ v l t => ⟨_, le j (Finset.mem_Icc.1 i) g m _
    (IsCleared.sections_le_of_le (le_of_eq (by push_cast; module)) (mul_mem_sections_add (SetLike.pow_mem_graded N mem.1) (mul_mem_sections_add (f.mem (value_mem o)) (SetLike.pow_mem_graded j mem.2))))
    (h (IsCleared.sections_le_of_le (le_of_eq (by push_cast; module)) (SetLike.pow_mem_graded j mem.1)) (v l t)), ?_⟩
  simp only [← Module.End.mul_apply, ← map_mul, ← Units.val_pow_eq_pow_val, inv_pow, mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, mul_one]; rfl

def bound (d e N : ℕ) (K m : ℝ≥0) (t : ℝ) : ℝ≥0 := (d + 1) ^ ⌈t⌉₊ * (K * m * N ^ e) + 1

def slope (e r : ℕ) (K m Λ : ℝ≥0) : ℝ≥0 := 4 * K * (Λ + m * e) * (2 * r + 3) ^ e

theorem mul_pow_le {x y a b m Λ L θ : ℝ} (e : ℕ) (px : 0 ≤ x) (l : y ∈ Icc x (x + θ)) (top : y ≤ L) (one : 1 ≤ L) (pa : a ∈ Icc 0 m) (pΛ : 0 ≤ Λ) (le : b ≤ a + Λ * θ) :
    b * y ^ e ≤ (Λ + m * e) * L ^ e * θ + a * x ^ e := by
  have py := px.trans l.1
  have pθ : 0 ≤ θ := by linarith [l.1, l.2]
  have lip : y ^ e - x ^ e ≤ θ * e * L ^ e := ((le_abs_self _).trans (abs_pow_sub_pow_le ..)).trans (by
    rw [abs_of_nonneg px, abs_of_nonneg py, abs_of_nonneg (sub_nonneg.2 l.1), max_eq_left l.1]
    exact mul_le_mul (by gcongr; linarith [l.2]) ((pow_le_pow_left₀ py top _).trans (pow_le_pow_right₀ one (Nat.sub_le ..))) (by positivity) (by positivity))
  linarith [mul_le_mul_of_nonneg_right le (pow_nonneg py e), mul_le_mul pa.2 lip (sub_nonneg.2 (pow_le_pow_left₀ px l.1 e)) (pa.1.trans pa.2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ py top e) (mul_nonneg pΛ pθ)]
end Join.Short

namespace Middle.Input.Sheet
open Join.Short
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} [Variety.Consts (Legs c) X.self.Fn] {far : Bool}
  {E : Scene c X N far} {T e : ℚ} {m K κ Λ : ℝ≥0} {D : Input E T m} (S : D.Sheet) (O : E.Over X₁ H) (𝓑 : Set E.β)

def size (s : Option (Fin S.k)) (e : ℚ) (a : Deg H) (q : E.I × ℕ) : ℝ≥0∞ := Gauged.gauge (((S.restrictedGeneratorSheaf 𝓑 s q).twist ((e : ℝ) • E.ω q)).row (E.ψ q (O.deg q a))) ⊥

def HasSize (s : Option (Fin S.k)) (ν : ℕ) (κ : ℝ≥0) : Prop := ∀ b, ν * E.T.len (S.U b s) (fun _ => ⊥) = κ * D.rank b

variable {S O 𝓑} {s : Option (Fin S.k)} {level : E.β → ℚ} {θ : ℝ} {p : E.I × ℕ → Deg H}

theorem size_mono {a b : Deg H} (cv : IsConvex (b - a).1) (q) : S.size O 𝓑 s e a q ≤ S.size O 𝓑 s e b q := (S.stable O _).len_le _ cv

theorem size_succ (grid : D.IsGrid O 𝓑 level r θ Λ) (one : e ≤ 1) {t : ℝ} (late : 2 * r + d + 3 ≤ t) (q) :
    S.size O 𝓑 s e ((t + 1) • O.h q) q ≤ (d + 1) * S.size O 𝓑 s e (t • O.h q) q := by
  have z : 0 ≤ t := le_trans (by positivity) late
  have deg {t} (z : 0 ≤ t) (b : 𝓑) : (E.ρ q).deg (E.ψ q (O.deg q (t • O.h q)) - (e : ℝ) • E.ω q - E.base b q) = (t - e : ℝ) • (O.ω q).1 + (t - level b) • (O.ray q).1 := by
    rw [O.reads q t z, ← O.ω_eq, grid.base b b.2, ← map_smul, ← map_sub, ← map_sub, O.deg_eq]; push_cast; module
  refine ((D.times q).pi (Fin S.k)).len_step _ _ ((hasRoom_even _).image _) (Divisors.add_mem (O.nef q).2.1 (O.nef q).2.2) _ (fun b => ?_) fun b => ?_
  · have : (level b : ℝ) ≤ 2 * r + 3 := mod_cast grid.le b b.2
    have : (e : ℝ) ≤ 1 := mod_cast one
    exact mem_of_eq_of_mem ((congrArg (· - _) (deg z b)).trans (by module)) (Divisors.add_mem (Divisors.smul_mem (show 0 ≤ t - e - d by linarith [r.cast_nonneg (α := ℝ)]) (O.nef q).2.1)
      (Divisors.smul_mem (show 0 ≤ t - level b - d by linarith) (O.nef q).2.2))
  exact (deg (by positivity) b).trans (.trans (by module) (congrArg (· + _) (deg z b)).symm)

variable (built : S.IsBuilt)
include built

theorem IsShort.hasSize {M a w τ δ x} (h : S.IsShort M ν a w τ δ K x) (one : 1 ∈ Icc w τ) : ∃ κ ≤ K, S.HasSize x.src ν κ :=
  h.out.imp fun _ => .imp_right fun k b => by simpa [built.len_lat] using (k.2.2 b 1 one).1

theorem IsBuilt.free : Formed E.S (range D.row) _ (S.U · none) ∧ ∃ κ, S.HasSize none 1 κ := by
  have sound : S.IsSound := by obtain ⟨B⟩ := built; exact B.isSound
  refine ⟨by obtain ⟨B⟩ := built; exact B.free, S.k * (c.Y.G (c.Y.Γ S.ω) ⊥).toNNReal, fun b => ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (c.Y.finite _)]
  simpa [built.len_lat, mul_assoc, mul_comm (D.rank b : ℝ≥0∞)] using sound.len 1 b

variable (has : S.HasSize s ν κ)
include has

theorem HasSize.len (t b) : ν * gap E.T.𝒰 (fun q => ((S.carrier q).lat s).row (degree E.ω E.base t b q)) ⊥ = .ofReal (κ * (D.rank b * max (t : ℝ) 0 ^ (2 * frank n - 2))) := by
  rw [built.len_lat, ← mul_assoc, has b, ENNReal.ofReal_mul κ.coe_nonneg, ENNReal.ofReal_mul (D.rank b).coe_nonneg]; simp [mul_assoc]

theorem HasSize.tendsto (grid : D.IsGrid O 𝓑 level r θ Λ) {b} (mem : b ∈ 𝓑) (z : (0 : ℝ) ≤ level b) :
    Tendsto (fun q => ν * S.size O 𝓑 s e ((level b : ℝ) • O.h q) q) E.T.𝒰 (𝓝 (.ofReal (κ * (D.rank b * max (level b - e : ℝ) 0 ^ (2 * frank n - 2))))) := by
  rw [← Rat.cast_sub, ← has.len built, ← le_antisymm (gap_mono (fun q => S.sublattice_le_lattice 𝓑 q s (degree E.ω E.base (level b - e) b q)) le_rfl)
    ((gap_triangle _ _ ⊥).trans_eq ((congrArg (· + _) (built.gap_sublattice_eq_zero mem s _)).trans (zero_add _)))]
  refine ENNReal.Tendsto.const_mul ((tendsto_gap _ _).congr fun q => congrArg (fun g => Gauged.gauge ((S.restrictedGeneratorSheaf 𝓑 s q).row g) ⊥) ?_) (by simp)
  rw [← degree_sub, O.reads q _ z, smul_add, map_add, map_smul, O.ω_eq, ← grid.base b mem]

variable (grid : D.IsGrid O 𝓑 level r θ Λ) (le : κ ≤ K) (small : e ∈ Icc 0 1) (flat : ∀ q (t : ℝ), IsConvex (t • (O.h q - p q)).1)
include grid le small flat

set_option maxHeartbeats 800000 in
theorem HasSize.eventually_le (wide : 2 * r + d + 3 ≤ N) (t : ℝ) : ∀ᶠ q in E.T.𝒰, ∀ x ≤ t, ν * S.size O 𝓑 s e (x • p q) q ≤ bound d (2 * frank n - 2) N K m t := by
  have top : ENNReal.ofReal (κ * (D.rank (E.index N) * max ((N - e : ℚ) : ℝ) 0 ^ (2 * frank n - 2))) ≤ ↑(K * m * N ^ (2 * frank n - 2)) := by
    rw [ENNReal.ofReal_le_coe, ← mul_assoc]; push_cast; gcongr
    exacts [D.small _, max_le (sub_le_self _ (mod_cast small.1)) N.cast_nonneg]
  rw [← has.len built] at top
  refine ((ENNReal.Tendsto.const_mul (a := (d + 1) ^ ⌈t⌉₊) (ENNReal.Tendsto.const_mul (a := ν) (tendsto_gap _ _) (by simp)) (by simp)).eventually_le_const
    ((mul_le_mul_right top _).trans_lt (by unfold bound; exact_mod_cast lt_add_one _ : _ < (bound d (2 * frank n - 2) N K m t : ℝ≥0∞)))).mono fun q k x l => le_trans ?_ k
  rw [mul_left_comm]; gcongr
  refine (size_mono (b := (N + ⌈t⌉₊ : ℝ) • O.h q) (mem_of_eq_of_mem (by push_cast; module) (Divisors.add_mem
    (Divisors.smul_mem (show 0 ≤ N + ⌈t⌉₊ - x by linarith [Nat.le_ceil t, N.cast_nonneg (α := ℝ)]) (O.nef q).1) (flat q x))) q).trans ?_
  induction ⌈t⌉₊ with
  | zero =>
    refine (QuaternionForms.Gauge.mono_left _ ((congrArg (S.restrictedGeneratorSheaf 𝓑 s q).row ?_).trans_le (S.sublattice_le_lattice 𝓑 q s _))).trans (le_mul_of_one_le_left' (pow_zero _).ge)
    rw [Nat.cast_zero, add_zero, map_smul, O.h_eq, Nat.cast_smul_eq_nsmul, E.eq N (Finset.mem_Icc.2 (by omega)), degree_sub]
  | succ j h => grw [Nat.cast_succ, ← add_assoc, size_succ grid small.2 (mod_cast le_add_right wide), h, pow_succ', mul_assoc]

theorem HasSize.eventually_near (mesh : θ ∈ Icc 0 (1 / 32)) {δ : ℝ≥0} (lt : slope (2 * frank n - 2) r K m Λ * θ < δ) : ∀ᶠ q in E.T.𝒰, ∀ t ∈ Icc (1 / 8 : ℝ) (2 * r + 2),
    ν * S.size O 𝓑 s e ((t + θ) • p q) q ≤ δ + ν * S.size O 𝓑 s e ((t - θ) • p q) q := by
  have near (a b : 𝓑) (h : (0 : ℝ) ≤ level a ∧ (level b : ℝ) ∈ Icc ↑(level a) (level a + 4 * θ)) :=
    (has.tendsto built grid (e := e) b.2 (h.1.trans h.2.1)).eventually_lt ((has.tendsto built grid (e := e) a.2 h.1).const_add (δ : ℝ≥0∞)) <| by
    have top : (level b : ℝ) ≤ 2 * r + 3 := mod_cast grid.le b b.2
    have z : (0 : ℝ) ≤ e := mod_cast small.1
    have := mesh.1
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add δ.coe_nonneg (by positivity), ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
    grw [mul_pow_le (x := max (level a - e : ℝ) 0) (θ := 4 * θ) (L := 2 * r + 3) (m := m) _ (le_max_right ..) (by grind) (max_le (by linarith) (by positivity))
      (by linarith [r.cast_nonneg (α := ℝ)]) ⟨(D.rank a).coe_nonneg, D.small a⟩ Λ.coe_nonneg ((grid.rank a a.2 b b.2 (mod_cast h.2.1)).trans (by gcongr; linarith [h.2.2])), mul_add]
    exact add_lt_add_of_lt_of_le (lt_of_le_of_lt (by generalize 2 * frank n - 2 = k; grw [le]; simp only [Join.Short.slope]; push_cast; linarith) lt) le_rfl
  filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b => eventually_imp_distrib_left.2 (near a b)] with q near t i
  obtain ⟨a, ma, x, x'⟩ := grid.dense (t - 2 * θ) (by grind)
  obtain ⟨b, mb, y, y'⟩ := grid.dense (t + θ) (by grind)
  refine le_trans ?_ ((near ⟨a, ma⟩ ⟨b, mb⟩ (by grind)).le.trans ?_) <;> gcongr <;> refine size_mono ?_ q
  exacts [mem_of_eq_of_mem (by push_cast; module) (Divisors.add_mem (Divisors.smul_mem (sub_nonneg.2 y) (O.nef q).1) (flat q (t + θ))),
    mem_of_eq_of_mem (by push_cast; module) (Divisors.add_mem (Divisors.smul_mem (sub_nonneg.2 x') (O.nef q).1) (flat q (θ - t)))]

omit built has grid le small flat in
theorem gauge_side {M : Formal _ S.k} (x : Row _ S.k M.Ω) (q) (a : Deg H) : letI G := (S.side O 𝓑 M x ν q).G; letI ℓ a := ν * S.size O 𝓑 x.src (M.e + x.deg) a q
    Gauged.gauge (G.row a) ⊥ ≤ ℓ a ∧ ℓ a ≠ ∞ ∧ ∀ b : Deg H, a.1 ≤ b.1 → Gauged.gauge (G.row b) (G.row a) + ℓ a ≤ ℓ b := by
  refine ⟨?_, ENNReal.mul_ne_top (by simp) ((S.finite q x.src).mono (S.sublattice_le_lattice 𝓑 q _) _), fun b l => ?_⟩
  · refine ((QuaternionForms.Gauge.anti_right _ Submodule.pi_univ_bot.le).trans_eq ((QuaternionForms.Gauge.pi ..).trans (Fin.sum_const ..))).trans ((nsmul_eq_mul ..).trans_le (mul_le_mul_right ?_ _))
    exact (QuaternionForms.Gauge.anti_right _ (Submodule.map_bot _).le).trans (QuaternionForms.Gauge.map_le _ ((S.carrier q).mat x.q) ..)
  have st := S.stable O (S.short 𝓑 x M.e q)
  refine ((add_le_add (O.gauge_copies (ν := ν) Gauged.gauge st st b a).le le_rfl).trans_eq (mul_add ..).symm).trans (mul_le_mul_right ?_ _)
  exact (add_le_add (QuaternionForms.Gauge.map_le _ ((S.carrier q).mat x.q) ..) le_rfl).trans (QuaternionForms.Gauge.add_of_le _ ((S.stable O ((S.restrictedGeneratorSheaf 𝓑 x.src q).twist _)).mono l) bot_le).le

omit built has grid le small flat in
theorem finite_side {M : Formal _ S.k} (x : Row _ S.k M.Ω) (q) : (S.side O 𝓑 M x ν q).G.IsFinite := fun a => ne_top_of_le_ne_top (gauge_side x q a).2.1 (gauge_side x q a).1

omit has grid le small flat in
set_option maxHeartbeats 800000 in
theorem eventually_small_equations {M : Formal _ S.k} {x : Row _ S.k M.Ω} (good : E.terms.Good {x}) {ι : Type} [Finite ι] {g : ι → E.I × ℕ → Deg H} {k R : ℕ} (lt : R < N)
    (clears : ∀ i, ∀ j ∈ Icc 1 k, D.Clears R j fun q => O.deg q (j • O.h q + g i q)) {η : ℝ≥0} (pη : 0 < η)
    (unit : ∀ᶠ q in E.T.𝒰, (∀ i, 0 ≤ (g i q).1) ∧ ∃ u : X.self.Fnˣ, u.1 ∈ X.self.secs ↑(O.h q - p q) ∧ u⁻¹.1 ∈ X.self.secs ↑(p q - O.h q)) :
    ∀ᶠ q in E.T.𝒰, letI A := S.side O 𝓑 M x ν q; ∃ J ≤ A.G, (∀ j ∈ Icc 1 k, ∀ a : Deg H, a.1 ∈ range (g · q |>.1) → A.G.row (j • p q) ≤ J.row (j • p q + a)) ∧
      Gauged.gauge (J.row ((R + 1) • p q)) (A.N.row ((R + 1) • p q)) ≤ η := by
  have sound : S.IsSound := by obtain ⟨B⟩ := built; exact B.isSound
  have null := sound.moved (M := ⟨M.e, {x}, M.rel⟩) good lt (fun i : ι × Icc 1 k => clears i.1 _ i.2.2) (A := S.short 𝓑 x M.e) (gap_eq_zero fun q => S.short_le 𝓑 x M.e M.rel q _)
  filter_upwards [unit, (ENNReal.Tendsto.const_mul (a := ν) (null ▸ tendsto_gap _ _) (by simp)).eventually_le_const (u := (η : ℝ≥0∞)) (by simpa)] with q ⟨pos, u, mem⟩ small
  refine (O.exists_row_le_of_unit Gauged.gauge _ (S.stable O ((S.carrier q).bot (E.ω q) M)) mem (forall_mem_range.2 pos) ?_).imp fun _ => .imp_right <| .imp_right fun h =>
    h.trans (le_trans (by rw [map_nsmul, O.h_eq]; rfl) small)
  rintro j i a ⟨l, e⟩ s m
  obtain rfl := Subtype.ext e
  obtain ⟨y, mem, e⟩ := O.val q m
  rw [map_sub, map_nsmul, O.h_eq] at mem
  exact Submodule.map_le_iff_le_comap.1 (le_iSup₂_of_le _ ⟨(l, ⟨j, i⟩), rfl⟩ (le_iSup₂_of_le y mem (le_of_eq (congrArg₂ Submodule.map
    (congrArg (onColumns M.Ω ((D.times q).act TestsBoundedBy.odd)) e.symm) (by rw [map_nsmul, O.h_eq]; rfl)))))

end Middle.Input.Sheet
end FormsAsCovers.Summit.Robustness
