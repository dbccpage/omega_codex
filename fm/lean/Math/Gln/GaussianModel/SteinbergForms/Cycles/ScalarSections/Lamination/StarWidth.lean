import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.ForestModule
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.InverseFromScalarSections

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms Filter Topology Function Finset
open SteinbergRankThree (AdicField)

variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (S : Variety K 𝔾 Lam.Point) (R : Minors.Roots K V) {g : V → 𝔾} (F : Forest 𝔾 V E) {u w z : V → Width} {t : Width}

variable (V) in
structure Star where
  root : V
  leaves : Finset V
  cell : V → Cell 𝔾
  supp {a} : a ∈ leaves → (cell a).supp ⊆ S.nhd

variable {S}

namespace Star

variable (X : Star V S)

def all : Finset V := insert X.root X.leaves

def total : (V → Width) →ₗ[ℝ] Width := ∑ a ∈ X.all, .proj a

omit [Fintype V] in
theorem total_apply (w) : X.total w = ∑ a ∈ X.all, w a := by simp [total]

omit [Fintype V] in
theorem total_single {a} (m : a ∈ X.all) (t) : X.total (Pi.single a t) = t := by simp [total_apply, m]

def slack : Width := S.bound • ∑ a ∈ X.leaves, (X.cell a).peak

omit [Fintype V] [DecidableEq V] in
theorem slack_nonneg : 0 ≤ X.slack := smul_nonneg S.bound_pos.le (sum_nonneg fun _ _ => Cell.peak_nonneg _)

def mass (w : V → Width) : ℝ := (∏ a, Lam.cellUnit (R.label a).toCuts) * (∏ a ∈ X.leaves, (X.cell a).area) * ∏ a ∈ X.allᶜ, 𝔾.vol (w a)

structure In : Prop where
  small (e) : S.Small (F.cell e)
  edge {a} : a ∈ X.leaves → ∃ e, F.src e = X.root ∧ F.tip e = a ∧ F.cell e = X.cell a

variable {R F X}

theorem mass_nonneg (p : 0 ≤ w) : 0 ≤ X.mass R w := mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => (Lam.cellUnit_pos _).le)
  (prod_nonneg fun _ _ => Cell.area_nonneg _)) (prod_nonneg fun a _ => 𝔾.vol_nonneg (p a))

theorem mass_congr (h : ∀ a ∉ X.all, u a = w a) : X.mass R u = X.mass R w := by
  unfold mass; congr 1; exact prod_congr rfl fun a m => by rw [h a (mem_compl.1 m)]

omit [Fintype V] in
theorem total_nonneg (p : 0 ≤ w) : 0 ≤ X.total w := X.total_apply w ▸ sum_nonneg fun a _ => p a

namespace In

variable (k : X.In F) (h : IsLam S)
include k

omit [Fintype V] in
theorem exists_edges : ∃ a : Finset E, a.image F.tip = X.leaves ∧ ∀ e ∈ a, F.src e = X.root ∧ F.cell e = X.cell (F.tip e) :=
  ⟨univ.filter (F.tip · ∈ X.leaves), by ext a; have := @k.edge a; grind, fun e m => by
    obtain ⟨f, a, b, c⟩ := k.edge (mem_filter.1 m).2; exact F.injective b ▸ ⟨a, b ▸ c⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem root_notMem : X.root ∉ X.leaves := fun m => let ⟨e, a, b, _⟩ := k.edge m; F.edge_source_ne_target e (a.trans b.symm)

theorem slack_le (m : w ∈ (mod S R g F).dom) : X.slack ≤ X.total w := by
  obtain ⟨a, i, c⟩ := k.exists_edges
  rw [slack, ← i, sum_image F.injective.injOn, ← sum_congr rfl fun e m => congrArg _ (c e m).2, total_apply]
  exact (smul_le_smul_of_nonneg_left (F.le_load fun e m => .inl (c e m).1) S.bound_pos.le).trans
    ((m _).2.trans (single_le_sum (fun a _ => (m a).1.le) (mem_insert_self ..)))

include h

theorem size (m : w ∈ (mod S R g F).dom) : (mod S R g F).size w ≤ X.mass R w * 𝔾.vol (X.total w + X.slack) ∧
    ((∀ e, F.tip e ∈ X.leaves) → X.mass R w * 𝔾.vol (X.total w - X.slack) ≤ (mod S R g F).size w) := by
  obtain ⟨T, wide, e, s⟩ := h.exists_size k.small m
  obtain ⟨a, i, c⟩ := k.exists_edges
  have b := wide.excess_forestDiagonalSum (a := a) fun e m => by rw [(c e m).1, (c e m).2, i]; exact ⟨X.supp (i ▸ mem_image_of_mem _ m), k.root_notMem⟩
  have u : 0 < ∏ a, (T a).unit := prod_pos fun a _ => (T a).unit_pos
  have p := div_nonneg (prod_nonneg (s := univ) fun a _ => (Lam.cellUnit_pos (R.label a).toCuts).le) u.le
  have eq (r : ℝ) : X.mass R w * 𝔾.vol (X.total w + r • ∑ a ∈ X.leaves, (X.cell a).peak) = (∏ a, Lam.cellUnit (R.label a).toCuts) / (∏ a, (T a).unit) *
      ((∏ v, (T v).unit) * (∏ e ∈ a, (F.cell e).area) * ∏ v ∈ (a.image F.tip)ᶜ, 𝔾.vol (F.total w a r v)) := by
    rw [i, ← prod_erase_mul _ _ (mem_compl.2 k.root_notMem), ← compl_insert, prod_congr (s₁ := (insert X.root X.leaves)ᶜ) (g := fun v => 𝔾.vol (w v)) rfl
      fun v m => by rw [Forest.total, filter_false_of_mem fun e n => by grind [mem_compl]]; simp, Forest.total, filter_true_of_mem fun e m => (c e m).1,
      mass, total_apply, all, sum_insert k.root_notMem]
    simp +contextual only [c, ← i, prod_image F.injective.injOn, sum_image F.injective.injOn, sum_add_distrib, smul_sum, add_assoc]
    field_simp
  simp only [e] at b
  refine s ▸ ⟨(mul_le_mul_of_nonneg_left ((excess_mono₃ le_rfl (sup_mono (subset_univ a))).trans b.2) p).trans (eq _).ge, fun all => ?_⟩
  obtain rfl : a = univ := eq_univ_of_forall fun e => F.injective.mem_finset_image.1 (i ▸ all e)
  rw [slack, sub_eq_add_neg, ← neg_smul, eq]; exact mul_le_mul_of_nonneg_left b.1 p

theorem size_le (m : u ∈ (mod S R g F).dom) (e : ∀ a ∉ X.all, u a = w a) {c : ℝ} (l : X.total u + X.slack ≤ c • t) :
    (mod S R g F).size u ≤ c ^ (2 * 𝔾.m) * (X.mass R w * 𝔾.vol t) :=
  (k.size h m).1.trans ((mul_le_mul_of_nonneg_left (𝔾.vol_mono (add_nonneg (total_nonneg (nonneg_of_dom m)) X.slack_nonneg) l)
    (mass_nonneg (nonneg_of_dom m))).trans_eq (by rw [𝔾.vol_smul, mass_congr e, mul_left_comm]))

theorem grows (p : 0 ≤ z) (e : ∀ a ∉ X.all, z a = 0) : (mod S R g F).Grows z (2 * 𝔾.m + 1) := fun w m => by
  have a := X.total_nonneg (nonneg_of_dom m); have b := X.total_nonneg p; have c := X.slack_nonneg
  refine ⟨X.mass R w * 𝔾.vol (X.total w + X.total z + X.slack), mul_nonneg (mass_nonneg (nonneg_of_dom m)) (𝔾.vol_nonneg (by positivity)), fun n => ?_⟩
  grw [k.size_le h (w := w) (c := n + 1) (t := X.total w + X.total z + X.slack) ((h.good k.small).add_mem m (nsmul_nonneg p n)) (by simp +contextual [e])]
  · exact le_of_eq (by ring)
  rw [map_add, map_nsmul, ← sub_nonneg]
  exact (add_nonneg b (nsmul_nonneg (add_nonneg a c) n)).trans_eq (by module)

variable (all : ∀ e, F.tip e ∈ X.leaves)
include all

theorem exists_moves (m : w ∈ (mod S R g F).dom) (p : 0 ≤ z) (e : ∀ a ∉ X.all, z a = 0) (l : (X.total w - X.total z - 2 • X.slack).Pos) (q : t.Pos) :
    ∃ u ∈ (mod S R g F).dom, (∀ a ∉ X.all, u a = w a) ∧ X.total u + X.total z = X.total w + t ∧ (cox R).Moves (mod S R g F) w (u + z) := by
  obtain ⟨a, i, c⟩ := k.exists_edges
  obtain rfl : a = univ := eq_univ_of_forall fun e => F.injective.mem_finset_image.1 (i ▸ all e)
  have load : X.total (S.bound • F.load) = 2 • X.slack := by
    simp only [map_smul, F.load_eq, map_sum, map_add, c _ (mem_univ _), X.total_single (mem_insert_self ..), X.total_single (mem_insert_of_mem (all _)),
      slack, ← i, sum_image F.injective.injOn, sum_add_distrib]
    module
  have n : (0 : ℝ) < #X.all := Nat.cast_pos.2 (insert_nonempty ..).card_pos
  let f (t : Width) (a) := if a ∈ X.all then (#X.all : ℝ)⁻¹ • t else 0
  have tf (t) : X.total (f t) = t := by rw [total_apply, sum_ite_of_true fun _ => id, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n.ne']
  have pf {t : Width} (p : t.Pos) (a) (m : a ∈ X.all) : (f t a).Pos := by simpa [f, m] using p.smul (inv_pos.2 n)
  let u := X.all.piecewise (S.bound • F.load + f (X.total w - X.total z - 2 • X.slack)) w
  have d : u ∈ (mod S R g F).dom := fun a => by
    simp only [u, piecewise]; split
    exacts [⟨fun j => add_pos_of_nonneg_of_pos (smul_nonneg S.bound_pos.le (F.load_nonneg a) j) (pf l a ‹_› j), le_add_of_nonneg_right (pf l a ‹_›).le⟩, m a]
  have tu : X.total (u + z) = X.total w := by
    rw [map_add, total_apply, sum_congr (f := u) rfl fun a m => piecewise_eq_of_mem X.all _ w m, ← total_apply, map_add, load, tf]; abel
  refine ⟨u + f t, (h.good k.small).add_mem d fun a => ?_, by simp +contextual [u, f], by rw [← tu, map_add, map_add, tf, add_right_comm], ?_⟩
  · by_cases c : a ∈ X.all; exacts [(pf q a c).le, by simp [f, c]]
  rw [add_right_comm]
  exact h.moves k.small X.leaves (fun a m => (k.edge m).imp fun _ c => ⟨c.1, c.2.1⟩) m ((h.good k.small).add_mem d p)
    (by simpa only [total_apply, Star.all, sum_insert k.root_notMem] using tu.symm) (fun a (o : a ∉ X.all) => by simp [u, f, o, e]) (pf q)

variable [LinearOrder I] [Fintype I] {ρ : I → ℕ} {v : I → V → Width} {b : Finset I}

theorem coh_le (m : w ∈ (mod S R g F).dom) (n : u ∈ (mod S R g F).dom) (move : (cox R).Moves (mod S R g F) w u) (out : ∀ a ∉ X.all, u a = w a ∧ ∀ i, v i a = 0)
    (free : ∀ i, (cox R).Free (⊤ : Submonoid (cox R).R) (v i)) (one : #b ≤ 1) (two : ∀ i ∉ b, ρ i = 2) (pos : 1 ≤ ρ) {c θ : ℝ}
    (le : X.total w ≤ X.total u) (hi : X.total w + (2 * 𝔾.m + 2) • X.total (∑ i ∈ bᶜ, v i) ≤ c • t)
    (near : X.total u + 2 • X.slack ≤ X.total w + θ • t) : ∀ᶠ x in (cox R).regulars v b, (cox R).Onto (mod S R g F) ρ v x b u → ∀ p : Finset ℤ,
      ∑ k ∈ p, (cox R).coh (mod S R g F) ρ v x w k ≤ ∑ k ∈ p, (cox R).coh (mod S R g F) ρ v x u k +
        .ofReal ((∏ i ∈ b, ρ i : ℕ) * ((2 * 𝔾.m + 1) * ((c + θ) ^ (2 * 𝔾.m) - c ^ (2 * 𝔾.m))) * (X.mass R w * 𝔾.vol t)) := by
  have G := h.good (R := R) (g := g) k.small
  obtain ⟨B, l, good, size, key⟩ := move.exists_coker G m n
  have z := (Cox.free_sum free bᶜ).nonneg
  have off : ∀ a ∉ X.all, (∑ i ∈ bᶜ, v i) a = 0 := by simp +contextual [out]
  filter_upwards [good.total_le_of_grows (D := 2 * 𝔾.m + 1) (w := u) free one two pos (fun y m => (k.grows h z off y (upper_dom m n)).imp fun c r =>
    ⟨r.1, fun n => by grw [← r.2 n, G.size_anti (N' := ⟨_, B, _⟩) rfl l]⟩) (le_refl u), Cox.eventually_deg] with x q d o p
  have q := q (o.mono rfl l le_rfl) (p.image (· - 1))
  rw [sum_image (by simp [Set.InjOn]), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at q
  grw [sum_le_sum fun k _ => key I ρ v x d k, sum_add_distrib, q]
  replace z := nsmul_nonneg z (2 * 𝔾.m + 2)
  have a := (k.size h (G.add_mem n z)).1; have e := (k.size h (G.add_mem m z)).2 all
  rw [mass_congr (w := w) fun a o => by simp [out a o], map_add, map_nsmul] at a e
  have s := X.slack_nonneg; have y := X.total_nonneg z
  rw [map_nsmul] at y
  generalize (2 * 𝔾.m + 2) • X.total (∑ i ∈ bᶜ, v i) = Y at *
  have r := mul_le_mul_of_nonneg_left (𝔾.vol_sub_le (a := X.total w + Y - X.slack) (b := X.total u + Y + X.slack) (c := c) (θ := θ) (t := t)
    (sub_nonneg.2 (le_add_of_le_of_nonneg (k.slack_le m) y)) (by grw [sub_le_self _ s, le, ← s, add_zero]) ((sub_le_self _ s).trans hi)
    (le_trans (le_of_eq (by abel)) (sub_le_iff_le_add'.2 near))) (X.mass_nonneg (R := R) (nonneg_of_dom m))
  refine add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _
  grw [show Mod.size _ _ ≤ X.mass R w * (((c + θ) ^ (2 * 𝔾.m) - c ^ (2 * 𝔾.m)) * 𝔾.vol t) from (eq_sub_of_add_eq (size _ z)).trans_le (by linarith)]
  exact le_of_eq (by push_cast; ring)

end In

end Star

end SteinbergForms.Scalar
