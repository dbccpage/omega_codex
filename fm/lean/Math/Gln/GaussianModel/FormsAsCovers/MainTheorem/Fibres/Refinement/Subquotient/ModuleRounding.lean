import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.EvenModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.UniformModulus
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.JetAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.RoundScale

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)

variable {P P' A' F K : Type} [OpField F] [Divisors P] [Divisors P'] [Ring A'] [Ring K] [Algebra ℚ K] [BigLength K] {d d' : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J : Site ↪ Site} {a b h o Φ z z' : Deg H} {e ε l l' : ℝ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {near} {Z ρ}
  {F' : Tests.Filtration (convex P') d' A'} {w w' : P' → ℝ} {O : Finer.Over (Y.all.deg H)} {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)} {y y' : Deg H}
  {Q : Subquotient L J near} {α : Acts F' w w' O (Y.all.cox H) y y'} {φ : O.B' →+* ℕ → Y.flat.Fn} {A : Language.Rich (O.axes (Y.all.axes H))}

local notation "𝐭" => twists Φ z z'

theorem Fits.combine {R m p : ℝ} {u v} {n N : ℕ} (x : Fits R m p u) (y : Fits R m p v) (pos : 0 ≤ R) (le : n ≤ N) : Fits ((N + 1) * R) m p (u + n • v) := by
  obtain ⟨⟨a : 0 ≤ u.1, b : 0 ≤ u.2.1, c : 0 ≤ u.2.2⟩, f : 0 ≤ v.1, g : 0 ≤ v.2.1, h : 0 ≤ v.2.2⟩ := And.intro x.nonneg y.nonneg
  refine ⟨add_nonneg x.1 (nsmul_nonneg y.1 n), ?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> simp only [nsmul_eq_mul]
  · grw [x.wall, y.wall, ← show (1 : ℝ) ≤ N + 1 by simp]; linarith
  · grw [le, x.fast, y.fast]; linarith
  grw [le, x.slow, y.slow]; linarith

omit [NeZero d] in
theorem same_over (𝔸 𝔹 : Axes (Y.all.deg H) d) [k : Transport.Same 𝔸 𝔹] : Transport.Same (O.axes 𝔸) (O.axes 𝔹) := by
  obtain ⟨x, y⟩ := k
  refine ⟨fun i => (x i).imp fun n m => ?_, fun i => (y i).imp fun n m => ?_⟩ <;> simpa only [Ideal.map_span, ← Set.range_comp, map_pow] using! Ideal.mem_map_of_mem O.hom m

variable (α) in
def sections : Set O.B' := O.hom '' Transport.injective Y H ∪ .range (α.form · |>.x)

irreducible_def roundCount (d R : ℕ) [NeZero d] : ℕ := ((eventually_rounding d R).and (eventually_gt_atTop 0)).exists.choose
irreducible_def roundingFlawIndex (d R : ℕ) [NeZero d] : ℕ := (exists_germ_defect_bound d ((roundCount d R + 1) * R)).choose
irreducible_def flawCostConstant (d R : ℕ) [NeZero d] : ℝ := roundCount d R * (exists_germ_defect_bound d ((roundCount d R + 1) * R)).choose_spec.choose

theorem roundCount_pos (R) : 0 < roundCount d R := roundCount_def d R ▸ ((eventually_rounding d R).and (eventually_gt_atTop 0)).exists.choose_spec.2
theorem flawCostConstant_pos (R) : 0 < flawCostConstant d R := flawCostConstant_def d R ▸ mul_pos (Nat.cast_pos.2 (roundCount_pos R)) (exists_germ_defect_bound ..).choose_spec.choose_spec.1

omit [NeZero d] in
theorem thick_twist {q : Deg H → ℝ} {x} (l : RamanujanBound.len (V.obj (a + o + b)) + q (a + o + b) ≤ RamanujanBound.rank (V.act (a + o) (a + o + b) x) + ε + q (a + o)) :
    letI M := (GrMod.twistF O.deg _ o).obj V; RamanujanBound.len (M.obj (a + b)) + q (a + b + o) ≤ RamanujanBound.rank (M.act a (a + b) x) + ε + q (a + o) := by rwa [add_right_comm a] at l

omit [NeZero d] in
theorem Subquotient.IsModule.ends (mod : Q.IsModule O φ V) {x : Axes.Form O.deg} (zero : φ x.x = 0) (g) : Ends x ((GrMod.twistF O.deg _ g).obj V) := fun a b e =>
  have key (c) (e : a + g + x.g = c) : V.act (a + g) c x.x = 0 := e ▸ mod.kill x zero _
  key _ (e ▸ add_right_comm ..)

variable (f : Q.Feeds z z' l l' α φ) (mod : Q.IsModule O φ V) (t : Q.IsTrue a o T Z ρ) (slant : Slant X Φ.1 z.1 z'.1 e) (legs : AreLegs z z' T)
include f

omit [NeZero d] in
theorem Subquotient.Feeds.units {x g} (m : x ∈ sections α) (deg : x ∈ O.deg g) : ∃ y ∈ near g, (φ x = fun _ => y) ∧ ∃ s ∈ Y.all.sec g, IsUnit s ∧
    ∀ c ∈ Q.good, (Q.K (c + g)).comap (act L c _ y) ≤ (Q.K (c + g)).comap (act L c _ (FibreRefinement.left Y J s)) := by
  have same {h y} (k : x ∈ O.deg h) (e : φ x = fun _ => y) (u : IsUnit y) : h = g :=
    DirectSum.degree_eq_of_mem_mem O.deg k deg fun z => u.ne_zero (by simpa [z] using (congrFun e 0).symm)
  obtain ⟨_, ⟨h, s, sec, u, rfl⟩, rfl⟩ | ⟨E, rfl⟩ := m
  · obtain rfl := same (O.mem (Tests.Filtration.of_mem ..)) (f.left h s sec) (u.map _)
    exact ⟨_, Q.mem sec, f.left h s sec, s, sec, u, fun _ _ => le_rfl⟩
  obtain ⟨y, m, e, u, inj⟩ := f.right E
  obtain rfl := same (α.form E).mem e u
  have one := Y.all.one (f.nonneg E)
  exact ⟨y, m, e, 1, one, isUnit_one, fun c k => (inj c k).trans ((Q.fixed (Q.wide (Q.mem one))).2 (add_sub_cancel_left ..))⟩

include mod t slant legs

set_option maxHeartbeats 800000 in
theorem Subquotient.Feeds.exists_rounds (nef : ∀ {g}, g ∈ A.nef ↔ IsConvex g.1) (moves : Rate.Moves O.deg .univ) (am : IsAmple A h) (inside : IsInside (b - a)) {v : ℝ × ℝ × ℝ} {R : ℕ}
    (fits : Fits R 1 1 v) (slow : 0 < v.2.2) (large : 2 ≤ R ∧ e ≤ R) {x I I'} (div : Lat.Divides Y x h (d • h.1)) (flaws : ∀ j ≤ roundingFlawIndex d R, ρ x h (b + j • h) ≤ I) (I0 : 0 ≤ I) (lt : I < I') :
    ∃ μ > 0, ∃ ν, Tendsto ν (𝓝[>] 0) (𝓝 0) ∧ (∀ δ, δ ≤ ν δ) ∧ ∀ᶠ m : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ W 𝓡, letI g := h + m • 𝐭 v + p • z
      (∀ c ∈ W, (∃ k ≤ R, ∃ u, Fits R m p u ∧ k • h + 𝐭 u = c) ∧ c ∈ A.nef ∧ R • g - c ∈ A.nef) → (∀ ρ ∈ 𝓡, φ ρ.x = 0 ∧ Dom A ((roundCount d R : ℝ)⁻¹ • h) ρ.g) →
        ∃ C, IsLight A 𝓡 (sections α) g (μ * (p * m)) C ν ∧ Rounds W ((GrMod.twistF O.deg _ (b + o)).obj V) C (flawCostConstant d R * I' * (p * m)) := by
  have round := ((eventually_rounding d R).and (eventually_gt_atTop 0)).exists.choose_spec.1
  have bound := (exists_germ_defect_bound d ((roundCount d R + 1) * R)).choose_spec.choose_spec.2 t mod f.left slant (large.2.trans (mod_cast Nat.le_mul_of_pos_left _ (by simp))) legs inside
    (nef.1 am.nef) div (roundingFlawIndex_def d R ▸ flaws) I0 lt
  have N0 := roundCount_pos (d := d) R
  rw [← roundCount_def] at round; rw [flawCostConstant_def]
  generalize (exists_germ_defect_bound d ((roundCount d R + 1) * R)).choose_spec.choose = C at bound ⊢
  clear flaws
  generalize roundCount d R = N at *
  have good := t.good inside; have ray := slant.twist fits.nonneg; have cv := nef.2 (slant.isConvex fits.nonneg)
  have cz : z ∈ A.nef := nef.2 (by simpa [twists] using slant.isConvex (u := (0, 1, 0)) (by simp [Prod.le_def]))
  obtain ⟨n, top⟩ : ∃ n : ℕ, n • h - (b + o) ∈ A.nef := let ⟨c, k⟩ := exists_dom am (b + o)
    ⟨⌈c⌉₊, Nat.cast_smul_eq_nsmul ℝ _ h ▸ (k.of_le am.nef (Nat.le_ceil c)).2⟩
  obtain ⟨μ, μ0, ν, lim, le, thin⟩ := exists_modulus ray (add_pos_of_pos_of_nonneg slow (mul_nonneg slant.nonneg fits.nonneg.1)) (nef.1 am.nef) t.fit.thick t.fit.big (t.base ray legs).1.1 (N + n)
  refine ⟨N * μ, by positivity, ν, lim, le, ?_⟩
  filter_upwards [bound, thin, eventually_ge_atTop 0] with m bound thin m0
  filter_upwards [bound, eventually_ge_atTop (m * m), eventually_ge_atTop (m * v.2.1), eventually_ge_atTop 0] with p bound l₁ l₂ p0 W 𝓡 rows ties
  have base := add_mem (A.nef.smul_mem m0 cv) (A.nef.smul_mem p0 cz); have big := add_assoc h _ _ ▸ am.add base
  have polar : Fits R m p (m • v + (0, p, 0)) := ⟨add_nonneg (smul_nonneg m0 fits.1) ⟨le_rfl, p0, le_rfl⟩, by dsimp; grw [fits.wall]; linarith only,
    by dsimp; grw [← large.1]; push_cast; linarith only [l₂], by dsimp; grw [fits.slow]; linarith only⟩
  have eq : h + m • 𝐭 v + p • z = h + 𝐭 (m • v + (0, p, 0)) := by ext; simp [twists]; ring
  have coarse : IsAmple (Y.all.rich H) (h + m • 𝐭 v + p • z) := big.imp fun _ => .imp_right nef.1
  have same := same_over (O := O) (Y.all.axes H) coarse.axes
  replace thin := thin p l₁
  rw [show h + twists (𝐭 v) z z' (m, p, 0) = h + m • 𝐭 v + p • z by simp [twists, add_assoc]] at thin
  obtain ⟨q, thick⟩ := mod.thick (a := h + m • 𝐭 v + p • z) (U := sections α) (ν := ν) (μ := μ * (p * m))
    (W := (· + (b + o)) '' {c | c - (h + m • 𝐭 v + p • z) ∈ A.nef ∧ N • (h + m • 𝐭 v + p • z) - c ∈ A.nef})
    (fun _ ⟨c, k, e⟩ => Set.mem_of_eq_of_mem (e.symm.trans (add_comm c _)) (Q.up good (nef.1 (by simpa using add_mem k.1 big.nef))))
    (Set.forall_mem_image.2 fun c k => thin _ (nef.1 (Set.mem_of_eq_of_mem (add_sub_right_comm ..) (add_mem k.1 (nef.2 (Q.round good)))))
      (nef.1 (Set.mem_of_eq_of_mem (by ext; simp; ring) (add_mem k.2 (add_mem top (nsmul_mem base n))))))
    fun x o g deg => let ⟨y, a, e, s, b, u, k⟩ := f.units o deg
      ⟨y, a, e, s, b, u, Set.forall_mem_image.2 fun c m => k _ (Set.mem_of_eq_of_mem (add_comm c _) (Q.up good (nef.1 (by simpa using add_mem m.1 big.nef))))⟩
  have flaws (c : Deg H) (mem : c ∈ insert (h + m • 𝐭 v + p • z) W) (i : ℕ) (li : i ≤ N) :
      Robustness.Ranks.koszulHomologyLength₃ (O.axes coarse.axes) (V.twist (b + o)) (c + i • (h + m • 𝐭 v + p • z)) ≤ C * I' * (p * m) := by
    obtain ⟨k, lk, u, fits, e⟩ : ∃ k ≤ R, ∃ u, Fits R m p u ∧ k • h + 𝐭 u = c := mem.elim (fun e => ⟨1, by omega, _, polar, by rw [one_smul, ← eq, e]⟩) (rows c · |>.1)
    rw [Robustness.Hodge.koszulHomologyLength_twist, show c + i • (h + m • 𝐭 v + p • z) + (b + o) = b + o + (k + i) • h + 𝐭 (u + i • (m • v + (0, p, 0))) by rw [← e]; ext; simp [twists]; ring]
    exact bound (by simpa using polar.combine polar R.cast_nonneg N.zero_le) (by push_cast; exact fits.combine polar R.cast_nonneg li) (k + i) (by nlinarith only [lk, li, large.1]) coarse.axes eq
  obtain ⟨C, rounds, tied, size, loss⟩ := @round ⟨⟨A, ⟨K⟩⟩, moves, _, big, ⟨sections α, 𝓡, ∅⟩⟩ (O.axes coarse.axes) same rfl W ((GrMod.twistF O.deg _ (b + o)).obj V) (μ * (p * m))
    (C * I' * (p * m)) ν (rows · · |>.2) {
    le := fun _ => le _
    thick := ⟨(q <| · + (b + o)), fun c m => ⟨(thick _ ⟨c, m, rfl⟩).1, fun s g δ x y _ d e =>
      thick_twist (V := V) (q := q) ((thick (c + (b + o)) ⟨c, m, rfl⟩).2 x y (nef.1 d.2) ⟨_, e, add_right_comm c g (b + o)⟩)⟩⟩
    flaw := flaws
    kill := fun ρ m => ⟨((ties ρ m).2.add (dom_smul (.refl base) (abs_zero.trans_le (inv_nonneg.2 N.cast_nonneg)))).congr ((smul_add ..).symm.trans (congrArg _ (add_assoc ..).symm)) (by simp),
      fun _ => mod.ends (ties ρ m).1 (b + o) _ _ rfl⟩ }
  exact ⟨C, (mul_assoc _ μ _).symm ▸ ⟨tied, size, loss, fun _ => le _⟩, by simpa only [mul_assoc] using rounds⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
