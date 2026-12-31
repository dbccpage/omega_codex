import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.LiftLengths

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d e m C k q : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E₀ E E₁ E' : Stage F} {K : Rounding F.first}
  {Δ : Deform F} {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {a b θ σ b₀ b₁ : ℚ≥0} {c : Fin m → ℝ} {B : Finset ℚ≥0} {τ ω ξ η M : ℝ} {π : ∀ n, Shifted (E.M n) 0}

variable (K e a B b₁ π) in
def Level (N : (K.on E).Sub) (ξ : ℝ) : Prop := ∀ s ∈ ({0, 1} : Finset ℚ≥0), ∀ b ∈ B,
  exc (apex a 1 + Dir.one.by s + b • ray) (crown K π) (principal N) / b ^ e ≤ exc (apex a 1 + Dir.one.by s + b₁ • ray) (crown K π) (principal N) / b₁ ^ e + ξ

theorem Level.fault {N x Z s t} (h : Level e K a b₁ B π N ξ) (mod : IsModule (K.family E) (apex a 2⁻¹ + b₀ • ray) (principal N)) (i : s ∈ ({0, 1} : Finset ℚ≥0))
    (D : Densities (σ := σ) (k := q) e ray (apex (a + s) (2⁻¹ + t)) (part K π) B b₀ b₁ x Z η) (big : (e + 2) * σ ≤ b) (mem : ∀ j ≤ e + 1, b + (j : ℕ) * σ ∈ B)
    (size : ∀ b ∈ B, (b₀ ≤ b ∧ b ≤ b₁) ∧ (b : ℝ) ^ e ∈ Set.Ioc 0 M) (pos : 0 ≤ (2⁻¹ + t) * ξ + η) :
    fault x (apex (a + s) (2⁻¹ + t) + b • ray) (N ⊓ part K π) (part K π) ≤ 2 ^ (e + 1) * (((2⁻¹ + t) * ξ + η) * M) := by
  have eq {b} (l : b₀ ≤ b) : exc (apex (a + s) (2⁻¹ + t) + b • ray) (principal (part K π)) (principal (N ⊓ part K π)) =
      (2⁻¹ + t) * exc (apex a 1 + Dir.one.by s + b • ray) (crown K π) (principal N) := by
    have n := (mod.add (fine K E) ((b - b₀) • ray)).add (fine K E) (Dir.one.by s)
    rw [add_ray _ l, add_right_comm] at n
    obtain ⟨_, j, -⟩ := n.isDef
    have eq t := (isModule_crown K π j.has).excess_add_eq_mul_of_isModule (fine K E) n t
    have base := (n.add (fine K E) (Dir.slow.by t)).bot (fine K E)
    simp only [apex_one, show (apex (a + s) 2⁻¹ + b • ray) .slow = 2⁻¹ by simp [apex, ray], add_right_comm _ (b • ray), apex_slow] at eq base
    have one := eq 2⁻¹
    rw [halves] at one
    rw [principal_inf, excess_inf_right₂, excess_eq_zero_of_le (I := principal (part K π) ⊓ principal N) inf_le_left, add_zero, ← excess_sup_bot base, ← crown, eq, apex_one, one]; push_cast; ring
  refine (D.fault b (by simpa using mem 0) big _).trans ((sum_le_card_nsmul _ _ (((2⁻¹ + t) * ξ + η) * M) fun U _ => ?_).trans_eq (by simp))
  have m := mem #U (by simpa using card_le_univ U)
  obtain ⟨⟨u, v⟩, p, l⟩ := size _ m
  rw [eq u, eq (u.trans v), mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ p).1 (h s i _ m)) (show (0 : ℝ) ≤ 2⁻¹ + t by positivity), mul_le_mul_of_nonneg_left l pos]

theorem HasLifts.sum_whole [∀ E, Δ.Fits (K.family E)] (h : HasLifts F θ m C c ν) (lin : IsLinear K Δ) (c₀ : Lat.Copy E₀ E) (c₁ : Lat.Copy E E₁) (L : Lift (θ • ray) m C ν E₁ E')
    {g} (p : (K.family E).Has g) (u) : ∑ σ, whole Δ (K.family E') g u (crown K fun n => L.hom σ (c₁.hom (corner c₀ n))) =
      ∑ i, c i * whole Δ (K.family E) (g + (i.1 + 1) • θ • ray) u (crown K (corner c₀)) := by
  have := lin (κ := Bool ⊕ Fin m) (E := Sum.elim (fun _ => E') fun _ => E) (π := (·.casesOn (fun σ n => L.hom σ (c₁.hom (corner c₀ n))) fun _ => corner c₀))
    (g := Sum.elim (fun _ => g) fun i => g + (i.1 + 1) • θ • ray) (s := Sum.elim (fun _ => -1) c)
    (·.casesOn (L.isProj_hom (isLike_corner (c₀.trans c₁)).1) fun _ => (isLike_corner c₀).1) (·.casesOn (fun _ => p) fun _ => p.add _) (by simp [ray]) (fun n a k => ?_) u
  · exact neg_add_eq_zero.1 (.trans (by rw [← neg_one_mul, mul_sum]; rfl) ((Fintype.sum_sum_type _).symm.trans this))
  refine (Fintype.sum_sum_type _).trans (show ∑ σ, -1 * breadth (fun n => L.hom σ (corner (c₀.trans c₁) n)) n (F.deg g n + a) +
    ∑ i : Fin m, c i * breadth (corner c₀) n (F.deg (g + (i.1 + 1) • θ • ray) n + a) = 0 from ?_)
  simp only [L.breadth_hom _ _ n _ (convex_add g n k), (isLike_corner c₀).eq n (convex_add _ n k), neg_one_mul, sum_neg_distrib, ← mul_div_assoc, ← sum_div, neg_div, neg_add_eq_zero]
  have e := h.sum n ((E₀.sheaf n).twist _ (convex_add (F := F) g n k)).cx
  rw [show GradedComplexes.hilbert _ = _ from (E₀.sheaf n).hilbert_twist (convex_add (F := F) g n k)] at e
  refine congrArg (· / _) (e.trans (sum_congr rfl fun i _ => congrArg _ (.trans (congrArg (E₀.sheaf n).hilbert ?_) ((E₀.sheaf n).hilbert_eq (convex_add _ n k)))))
  rw [F.deg_add, deg_nsmul, AddMonoidHom.id_apply]; abel

def node (θ b : ℚ≥0) (i : Fin m) : ℚ≥0 := b + (i.rev.1 + 1 + m : ℕ) * θ

theorem source_node (g : Point) (θ b) (i : Fin m) : source (θ • ray) (g + b • ray) i + m • θ • ray = g + node θ b i • ray := by
  rw [source_up, node, add_smul b, mul_smul, Nat.cast_smul_eq_nsmul, add_assoc g]

theorem HasLifts.staysAt [∀ E, Δ.Fits (K.family E)] (lifts : HasLifts F θ m C c ν) (lin : IsLinear K Δ) {c₀ : Lat.Copy E₀ E} {c₁ : Lat.Copy E E₁} (L : Lift (θ • ray) m C ν E₁ E')
    {Z : ∀ b, Fin q → (K.on E).Scalar ((b - b₀) • ray)} {V : ℕ → (K.on E).Part} {U : ℕ → (K.on E').Part} {N : ℕ → (K.on E).Sub} {R : ℕ → (K.on E').Sub} {ξ y : ℕ → ℝ} (prep : c₁.IsPrepared)
    (total : k * ω = steep d - (steep d)⁻¹) (opt : Optimal K Δ (apex a 1 + b₀ • ray) ω k c₀ V τ) (mono : Monotone V) (zero : V 0 = (K.family E).bot) (pos : 0 < b₀)
    (h : ∀ j < k, Carried e (apex a 1) B b₁ Z (corner c₀) (c₁.trans L.copy) (V j) (U j) (N j) (R j) (ξ j)) (has : (K.family E).Has (apex a 1 + b • ray))
    (mem : ∀ i : Fin m, node θ b i ∈ B) (size : ∀ b ∈ B, (b₀ ≤ b ∧ b ≤ b₁) ∧ (b : ℝ) ^ e ∈ Set.Ioc 0 M)
    (narrow : ω * exc (apex a 1 + b₀ • ray) (crown K (corner c₀)) (K.family E).bot ≤ η * b₀ ^ e) (tiny : (k + 1) * τ ≤ η * b₀ ^ e ∧ (k + 1) * (m * (q * τ)) ≤ η)
    (hom : ∃ c, ∀ b ∈ Set.Ioc 0 b₁, |whole Δ (K.family E) (apex a 1 + b • ray) (steep d)⁻¹ (crown K (corner c₀)) - c * b ^ e| ≤ η * b₀ ^ e)
    (length : ∀ j < k, ∑ σ, exc (apex a 1 + b • ray + m • θ • ray) (principal (part K fun n => L.hom σ (c₁.hom (corner c₀ n)))) (principal (L.sub K σ (R j))) ≤
      ∑ i, c i * exc (apex a 1 + b • ray + (i.1 + 1 + m) • θ • ray) (crown K (corner c₀)) (principal (N j)) + y j) (σ) {j} (l : j < k) :
    StaysAt Δ (apex a 1 + b • ray + m • θ • ray) ((steep d)⁻¹ + j * ω) (crown K fun n => L.hom σ (c₁.hom (corner c₀ n))) (principal (L.sub K σ (R j)) ⊔ (K.family E').bot)
      (ω * ∑ j ∈ range k, y j + (2 * m + ∑ i, |c i|) * M * (ω * ∑ j ∈ range k, ξ j) + (4 * (∑ i, |c i|) * M + 2) * η + steep d * (m * (2 * (ξ j * M)))) := by
  have rev (f : Point → ℝ) : ∑ i, c i * f (apex a 1 + b • ray + (i.1 + 1 + m) • θ • ray) = ∑ i : Fin m, c i.rev * f (apex a 1 + node θ b i • ray) :=
    (Equiv.sum_comp Fin.revPerm _).symm.trans (sum_congr rfl fun i _ => by rw [← source_node, source_up]; rfl)
  refine L.staysAt (source_add _ _) lin (ray_slow θ) (fun _ => has.add _) (has.add _) (source_node _ θ b) mem (fun i => (size _ (mem i)).1.1) (fun i => (size _ (mem i)).2) total h
    (isLike_corner c₀).1 mono zero (fun _ => (opt.copy (prep.trans L.copy) (h · · |>.copies)).isLowInEveryCopy_of_lt) ?_ σ l
  have s := L.sum_le (c := (c ·.rev)) (ε := 2 * η) (source_add _ (apex a 1 + b • ray)) lin (ray_slow θ) (fun _ => has.add _) (source_node _ θ b) mem
    (fun i => (size _ (mem i)).1.1) (fun i => (size _ (mem i)).2) total h ?_ (fun i => ?_) fun j l => rev (exc · (crown K (corner c₀)) (principal (N j))) ▸ length j l
  · rw [lifts.sum_whole lin c₀ c₁ L (has.add _)]
    rw [← rev (whole Δ _ · _ _), show ∑ i : Fin m, |c i.rev| = _ from Equiv.sum_comp Fin.revPerm (|c ·|)] at s
    simp only [add_assoc (apex a 1 + b • ray), ← add_smul, add_comm m]; linarith [tiny.2]
  · have u := slack_le (fine K E) (def_crown _ (opt.1 j l).1.has) zero l.pos fun _ => opt.best
    have v := (Stays.of_stable_chain lin (opt.1 j l).1.has (isLike_corner c₀).1 total (.of_le zero.le) (fun _ _ x _ => .of_le (mono x)) fun j l => ⟨(opt.1 j l).2, opt.isLowInEveryCopy_of_lt l⟩).1
    have z := (opt.best l).lows.nonneg
    rw [abs_div, abs_of_pos (a := (b₀ : ℝ) ^ e) (by positivity), div_le_iff₀ (by positivity), abs_le]
    constructor <;> linarith [tiny.1, mul_nonneg k.cast_nonneg z]
  · obtain ⟨_, hom⟩ := hom
    obtain ⟨u, v⟩ := (size _ (mem i)).1
    have x := abs_le.1 (abs_div_sub_le pos u (hom _ ⟨pos.trans_le u, v⟩))
    have y := abs_le.1 (abs_div_sub_le pos le_rfl (hom _ ⟨pos, u.trans v⟩))
    exact abs_le.2 ⟨by linarith, by linarith⟩

end FormsAsCovers.Summit.Products.First
