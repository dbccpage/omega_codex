import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.Calculus

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology MeasureTheory Real ValuedField Square

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {ι κ : Type} [Finite ι] [Finite κ] {Φ : HugePrime Q W} {S S' : Set Site} {ψ d : Posn → ℝ} {θ ε : ℝ} {R R' : Posn → Φ.K.Mod ι} {T : Posn → Φ.K.Mod κ}

theorem Family.analytic (r : Φ.Family S R) (h : ∀ ψ : Posn → ℝ, Profile ψ → Continuous ψ → ∃ C, ∀ ε > 0, ∀ᶠ F in wide Q S, ∃ Z, Φ.IsTaylor F ψ (C * ε) R Z) :
    Φ.Analytic S R := ⟨r.lies, r.le, r.continuous, fun {ψ ε} p c e =>
  have ⟨C, h⟩ := h ψ p c; have ⟨δ, d, l⟩ := Taylor.exists_small (C * ·) (c := ε) (by simpa)
  (h δ d).mono fun _ => .imp fun _ z => z.mono l.le⟩

variable (Φ) in
theorem exists_deeper (p : Profile ψ) (c : Continuous ψ) (k : Continuous d) : ∃ φ : Posn → ℝ, Profile φ ∧ Continuous φ ∧ ψ ≤ φ ∧ ∀ u, ψ u ≠ 0 → d u ≤ Φ.depth φ u := by
  obtain ⟨χ, one, -, s, m⟩ := exists_continuous_one_zero_of_isCompact p.compact isClosed_empty (Set.disjoint_empty _)
  have f : Continuous fun u => |d u| / (Φ.unit * exp u.1) := k.abs.div₀ (by fun_prop) fun _ => (Φ.scale_pos _).ne'
  refine ⟨_, p.sup ((Profile.of_continuous χ.continuous s fun u => (m u).1).mul f fun u => div_nonneg (abs_nonneg _) (Φ.scale_pos u).le),
    c.sup (f.mul χ.continuous), le_sup_left, fun u n => (le_abs_self _).trans ((div_le_iff₀' (Φ.scale_pos u)).1 ?_)⟩
  simp [one (subset_tsupport ψ n)]

theorem eventually_isTaylor_of_lies (c : S'.Countable) (o : ∀ u, Lies S (R u)) (o' : ∀ u, Lies S' (R u)) (h : ∀ᶠ F in wide Q S', ∃ Z, Φ.IsTaylor F ψ ε R Z) :
    ∀ᶠ F in wide Q S, ∃ Z, Φ.IsTaylor F ψ ε R Z := by
  refine eventually_wide_iff.2 ((eventually_wide_iff.1 h).imp fun w h F l d => ?_)
  obtain ⟨g, fix, e⟩ := exists_copy (S := S ∩ S') (c.mono Set.inter_subset_right) F.countable c (d.symm.mono_left inf_le_left)
  obtain ⟨Z, z⟩ := h (F.copy g) (by simpa) (by simpa using e.symm)
  exact ⟨perm g⁻¹ Z, (isTaylor_copy g).1 (by simpa only [perm_perm_inv, fun u => Lies.fixed (Lies.inter (o u) (o' u)) fix])⟩

namespace Analytic

protected theorem old {X : L.Sub ι} (o : On S X) : Φ.Analytic S fun _ => lat (Φ.old X) :=
  (Family.const (lies_lat.2 (Φ.on_baseSubspace o)) (by simp)).analytic fun ψ p _ => ⟨0, fun ε _ => by
    filter_upwards [eventually_wide S (mass ψ), eventually_off S] with F m s using ⟨X, by simpa using isTaylor_baseSubspace (On.mono o s) p m⟩⟩

theorem top : Φ.Analytic S fun _ => (ball 0 : Φ.K.Mod ι) := by simpa using Analytic.old (Φ := Φ) (X := (⊤ : L.Sub ι)) (Class.top (On S))

theorem bot : Φ.Analytic S fun _ => (⊥ : Φ.K.Mod ι) := by simpa using Analytic.old (Φ := Φ) (X := (⊥ : L.Sub ι)) (Class.bot (On S))

protected theorem ball (k : Continuous d) (n : ∀ u, 0 ≤ d u) : Φ.Analytic S fun u => (ball (d u) : Φ.K.Mod ι) := by
  refine (Family.ball k n).analytic fun ψ p c => ⟨1, fun ε e => (eventually_wide S (mass ψ)).mono fun F m => ?_⟩
  have f : Continuous (ψ ⊓ fun u => d u / (Φ.unit * exp u.1)) := c.inf (k.div₀ (by fun_prop) fun _ => (Φ.scale_pos _).ne')
  have q := p.of_le f.aestronglyMeasurable (fun u => le_inf (p.nonneg u) (div_nonneg (n u) (Φ.scale_pos u).le)) inf_le_left
  refine ⟨_, (isTaylor_K q f p (by simpa) (by simpa)).congr fun u => ?_⟩
  simp [depth, mul_min_of_nonneg _ _ (Φ.scale_pos u).le, mul_div_cancel₀ _ (Φ.scale_pos u).ne', min_comm]

variable (a : Φ.Analytic S R)
include a

theorem mono (l : S ⊆ S') : Φ.Analytic S' R := ⟨(a.family.mono l).lies, a.le, a.continuous, fun p c e => wide_anti l (a.taylor p c e)⟩

theorem of_lies (c : S.Countable) (o : ∀ u, Lies S' (R u)) : Φ.Analytic S' R :=
  ⟨o, a.le, a.continuous, fun p k e => eventually_isTaylor_of_lies c o a.lies (a.taylor p k e)⟩

theorem congr (e : ∀ u, R u = R' u) : Φ.Analytic S R' := funext e ▸ a

theorem eventually (p : Profile ψ) (c : Continuous ψ) (e : 0 < ε) : ∀ᶠ F in wide Q S, Φ.Family F.sitesᶜ R ∧ ∃ Z, Φ.IsTaylor F ψ ε R Z :=
  ((eventually_off S).mono fun _ => a.family.mono).and (a.taylor p c e)

protected theorem move (g : Equiv.Perm Site) : Φ.Analytic (g '' S) fun u => move g (R u) := by
  refine (a.family.move g).analytic fun ψ p c => ⟨1, fun ε e => eventually_wide_iff.2 ((eventually_wide_iff.1 (a.taylor p c e)).imp fun w h F l d => ?_)⟩
  obtain ⟨Z, z⟩ := h (F.copy g⁻¹) (by simpa) ((Set.disjoint_image_iff g.injective).1 (by simpa [Set.image_image]))
  exact ⟨perm g Z, (isTaylor_copy g⁻¹).1 (by simpa)⟩

theorem map (f : Mat ι κ) : Φ.Analytic S fun u => (R u).map f :=
  (a.family.map f).analytic fun _ p c => ⟨_, fun _ e => (a.eventually p c e).mono fun _ ⟨r, _, z⟩ => ⟨_, z.map r p c f⟩⟩

theorem prod (b : Φ.Analytic S T) : Φ.Analytic S fun u => (R u).prod (T u) :=
  (a.family.prod b.family).analytic fun _ p c => ⟨2, fun ε e => ((a.eventually p c e).and (b.eventually p c e)).mono
    fun _ ⟨⟨r, _, z⟩, t, _, v⟩ => ⟨_, two_mul ε ▸ z.prod v r t p⟩⟩

theorem sup (b : Φ.Analytic S R') : Φ.Analytic S fun u => R u ⊔ R' u := ((a.prod b).map _).congr fun _ => (Lin.Sub.sup_eq_map ..).symm

theorem sup_ball (n : 0 ≤ θ) : Φ.Analytic S fun u => R u ⊔ ball θ := a.sup (.ball continuous_const fun _ => n)

theorem inf_comap (b : Φ.Analytic S T) (f : Mat ι κ) (l : ∀ u, ball (d u) ≤ T u) (k : Continuous d := by fun_prop) : Φ.Analytic S fun u => R u ⊓ (T u).comap f := by
  refine Family.analytic (by simpa [l] using a.family.inf_comap b.family k f) fun ψ p c => ?_
  obtain ⟨φ, q, c, le, deep⟩ := Φ.exists_deeper p c k
  refine ⟨(extent φ + 1) * (2 * extent φ + 3), fun ε e => ((a.eventually q c e).and (b.eventually q c e)).mono fun F ⟨⟨r, _, z⟩, t, _, v⟩ => ?_⟩
  rw [mul_assoc]
  refine ⟨_, ((z.inf_comap v r t q c f (by linarith)).smaller (r.inf_comap t (Φ.continuous_depth c) f) q c p le).congr fun u => ?_⟩
  by_cases n : ψ u = 0
  · simp only [depth, n, mul_zero, fun X => sup_eq_right.2 ((inf_le_left (b := X)).trans (a.le u))]
  · rw [sup_eq_left.2 ((ball_le_ball (deep u n)).trans (l u))]

theorem inf (b : Φ.Analytic S R') (l : ∀ u, ball (d u) ≤ R' u) (k : Continuous d := by fun_prop) : Φ.Analytic S fun u => R u ⊓ R' u := by
  simpa using a.inf_comap b 1 l

theorem comap (f : Mat κ ι) (l : ∀ u, ball (d u) ≤ R u) (k : Continuous d := by fun_prop) : Φ.Analytic S fun u => ball 0 ⊓ (R u).comap f := top.inf_comap a f l

omit a

theorem finsetSup {β : Type*} {s : Finset β} {R : Posn → β → Φ.K.Mod ι} (h : ∀ b ∈ s, Φ.Analytic S (R · b)) : Φ.Analytic S fun u => s.sup (R u) := by
  induction s using Finset.cons_induction with
  | empty => exact bot
  | cons b s _ k => simpa using (h b (by simp)).sup (k fun b m => h b (by simp [m]))

theorem finsetInf {β : Type*} {s : Finset β} {R : Posn → β → Φ.K.Mod ι} (h : ∀ b ∈ s, Φ.Analytic S (R · b)) (l : ∀ b ∈ s, ∀ u, ball (d u) ≤ R u b)
    (k : Continuous d := by fun_prop) : Φ.Analytic S fun u => ball 0 ⊓ s.inf (R u) := by
  induction s using Finset.cons_induction with
  | empty => simpa using top
  | cons b s _ i =>
    exact ((i (fun b m => h b (by simp [m])) fun b m => l b (by simp [m])).inf (h b (by simp)) (l b (by simp))).congr fun _ => by simp [inf_comm, inf_left_comm]

theorem of_near (c : S.Countable) (o : ∀ u, Lies S (R u)) (l : ∀ u, R u ≤ ball 0) (h : ∀ θ > 0, ∀ r : ℝ, ∀ ε > 0, ∃ S' R', S'.Countable ∧ Φ.Analytic S' R' ∧
    ∀ u : Posn, |u.1| ≤ r → len (R u) (R' u ⊔ ball θ) ≤ ε ∧ len (R' u) (R u ⊔ ball θ) ≤ ε) : Φ.Analytic S R := by
  have f : Φ.Family S R := ⟨o, l, fun θ => continuous_of_locally_uniform_approx_of_continuousAt fun u U m => by
    obtain ⟨ε, e, s⟩ := uniformity_basis_edist_nnreal_le.mem_iff.1 m
    obtain ⟨S', R', -, a, k⟩ := h (max θ 1) (by simp) (|u.1| + 1) (ε / 2) (by positivity)
    refine ⟨_, (continuous_fst.abs.tendsto u).eventually_le_const (lt_add_one _), _, (a.continuous θ).continuousAt, fun y m => s ?_⟩
    have := l y; have := a.le y
    rw [Set.mem_ofPred_eq, edist_eq_len (by dsimp only; within) (by dsimp only; within), Taylor.len_sup_sup_right, Taylor.len_sup_sup_right, ENNReal.ofReal_le_coe]
    have i : len (R y) (R' y ⊔ ball θ) ≤ len (R y) (R' y ⊔ ball (max θ 1)) := by gcongr; simp
    have j : len (R' y) (R y ⊔ ball θ) ≤ len (R' y) (R y ⊔ ball (max θ 1)) := by gcongr; simp
    linarith [k y m]⟩
  refine f.analytic fun ψ p k => ⟨1 + (extent ψ + 1), fun ε e => ?_⟩
  obtain ⟨r, -, s⟩ := p.exists_bound
  replace s (u : Posn) (n) := u.abs_fst_le.trans_lt (s u n)
  obtain ⟨θ, top⟩ := (Φ.continuous_depth k).bddAbove_range_of_hasCompactSupport p.compact.mul_left
  obtain ⟨S', R', c', a, near⟩ := h (max θ 1) (by simp) r _ (mul_pos e (Φ.scale_pos (-r, 0)))
  refine eventually_isTaylor_of_lies (c.union c') o (fun u => Lies.inl (o u)) ?_
  filter_upwards [(a.mono Set.subset_union_right).eventually p k e, eventually_off _] with F ⟨f', Z, z⟩ d
  have b {X Y : Φ.K.Mod ι} {u} (n : ψ u ≠ 0) (x : X ≤ ball 0) (h : len X (Y ⊔ ball (max θ 1)) ≤ ε * (Φ.unit * exp (-r))) :
      len X (Y ⊔ ball (Φ.depth ψ u)) ≤ ε * (Φ.unit * exp u.1) := by
    have := Φ.unit_pos; grw [← (abs_lt.1 (s u n)).1, ← h]; gcongr; exact le_max_of_le_left (top ⟨u, rfl⟩)
  rw [one_add_mul]
  exact ⟨Z, z.near f' (f.mono (Set.union_subset_iff.1 d).1) p e.le (fun u n => b n (a.le u) (near u (s u n).le).2) fun u n => b n (l u) (near u (s u n).le).1⟩

end Analytic
end RankTwoForms.Integers.HugePrime
