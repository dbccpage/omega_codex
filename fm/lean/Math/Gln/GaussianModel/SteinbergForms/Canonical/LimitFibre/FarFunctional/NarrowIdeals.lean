import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.SmallDepth
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.SectionLifting

noncomputable section
namespace SteinbergForms.Canonical.Limit
open Filling Lifting Finset Filter Topology CategoryTheory RamanujanBound Degrees Nets
open scoped NNRat
variable {n q : ℕ}

theorem exists_shift (ι : Type) {U μ} (h : μ ∈ Nets.within (Fin 2) U) (W : ℕ) : ∃ V : ℕ, ∀ {A : Nets (Fin 2) n} {S : ι → A.Parts} {ν ν'} (F : Functional S ν W),
    (∀ p, ν' p = ν p + μ) → ∃ G : Functional S ν' V, (F.IsLong → G.IsLong) ∧ ∀ {C : LenCat ℚ} (N : A.Mod C), G N.ranks = F N.ranks + μ fun a => len (N.obj a) := by
  obtain ⟨V, l, b⟩ := ((eventually_ge_atTop U).and ((window (Fin 2) U).eventually_all.2 fun a _ =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop |μ (Pi.single a 1)|)).exists
  refine ⟨W + V, fun {A S ν ν'} F e => ?_⟩
  let G (ρ : A.degrees.Block → ℝ) := F ρ + μ fun a => ρ (.single (A.degrees.one_mem a))
  have g {C : LenCat ℚ} (N : A.Mod C) : G N.ranks = F N.ranks + μ fun a => len (N.obj a) := by simp [G]
  have add {C : LenCat ℚ} {M N P : A.Mod C} : M.Ext N P → μ (fun a => len (N.obj a)) = μ (fun a => len (M.obj a)) + μ fun a => len (P.obj a)
    | ⟨_, _, s⟩ => (congrArg μ (funext s.len_eq)).trans (μ.map_add _ _)
  have v (C) := (F.valid' C).mono (W.le_add_right V)
  refine ⟨⟨G, fun c ρ => (congrArg₂ (· + ·) (F.smul c ρ) (μ.map_smul c _)).trans (mul_add ..).symm, fun C => ⟨⟨fun {N} t => ?_, fun t s => ?_⟩, fun t k => ?_⟩⟩,
    fun long C k N P t s => ?_, g⟩
  · grw [g, abs_add_le, F.valid.abs_le t, ← sum_within h, abs_sum_le_sum_abs, Nat.cast_add, add_mul]
    gcongr; · exact A.size_mono N le_self_add
    grw [← show A.size U N ≤ A.size (W + V) N from A.size_mono N (by omega), Nets.size, mul_sum]
    exact sum_le_sum fun a m => by grw [abs_mul, b a m, abs_of_nonneg (len_nonneg _)]
  · simp only [g, add s]; exact le_trans (le_of_eq (congrArg _ (by ring))) ((v C).ext t s)
  · simpa [g, e] using (v C).side t k
  refine le_trans (le_of_eq (congrArg _ ?_)) ((long C k N P t s).trans ?_)
  · change G _ - G _ - ∑ j ∈ _, G _ = _
    simp only [g, sum_add_distrib, sum_congr rfl fun j m => eq_sub_of_add_eq (add (s j (mem_range.1 m))).symm, sum_range_sub' fun j => μ fun a => len ((N j).obj a)]; ring
  · gcongr; exacts [add_nonneg (defect_nonneg ..) (sum_nonneg fun _ _ => defect_nonneg ..), le_self_add, A.defect_mono _ le_self_add, A.defect_mono _ le_self_add]

theorem long_of_chains {A : Nets (Fin 2) n} {S : Unit → A.Parts} {C D : LenCat ℚ} {Φ : TorsCat S C ⥤ D} [Φ.Additive] {W} (chain : Chains W Φ) :
    Long S W (Nets.extend fun N => len (Φ.obj N)) := fun k N P tor ext => by
  have : Nonempty (TorsCat S C) := ⟨_, tor⟩
  have a (j) (l : j ≤ k) : ∃ X : TorsCat S C, N j = X.obj := ⟨⟨_, tor.chain ext j l⟩, rfl⟩
  have b (j) (l : j < k) : ∃ X : TorsCat S C, P j = X.obj := ⟨⟨_, ((tor.chain ext j l.le).ext (ext j l)).1⟩, rfl⟩
  choose! X a using a
  choose! Y b using b
  have s (j) (l : j < k) : ∃ (u : Y j ⟶ X j) (v : X j ⟶ X (j + 1)), Mod.IsShort u.hom v.hom := by
    obtain ⟨u, v, s⟩ := a j l.le ▸ a _ l ▸ b j l ▸ ext j l; exact ⟨ObjectProperty.homMk u, ObjectProperty.homMk v, s⟩
  choose! u v s using s
  rw [← sum_range_sub' fun j => Nets.extend _ (N j), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j m => ?_).trans ((chain k X Y u v s).trans (le_of_eq (by simp +contextual [a, b, sum_congr rfl fun j m => congrArg _ (b j (mem_range.1 m))]))))
  rw [mem_range] at m
  rw [a j m.le, a _ m, b j m, extend_eq (X _).2, extend_eq (X _).2, extend_eq (Y _).2, _root_.abs_le]
  constructor <;> linarith [shortError_spec (map_comp_zero Φ (s j m).zero)]

variable [NeZero n] [NeZero q] (n q)

theorem Marked.beta_le : ∃ W : ℕ, ∀ {A : Cox n} (γ : Marked A q) {η : ℚ≥0}, 0 < η → η * degree n q ≤ 3 → ∀ {C : LenCat ℚ} (N : A.scheme.nets.Mod C),
    (∀ p, N.Kills ((γ.weak (2 * η) η).parts.ideal p)) → |beta n q fun a => len (N.obj a)| ≤ W * A.scheme.nets.defect W N := by
  obtain ⟨b, small⟩ := Marked.small n q
  obtain ⟨W, shift⟩ := exists_shift (n := n) Empty (Scheme.beta_mem n q) 0
  obtain ⟨a, h⟩ := exists_formula Empty (Fin 2) n W
  obtain ⟨H, w, K, c, V, o, cut⟩ := exists_cuts (Fin 2) n (a + (b + n))
  obtain ⟨r, T, v, U, h⟩ := h (a + (b + n)) (by omega) H w K c V o
  refine ⟨U, fun {A} γ η pos le C N kill => ?_⟩
  obtain ⟨G, -, g⟩ := shift (A := A.scheme.nets) (S := nofun) (ν := 0) ⟨0, by simp, fun _ => ⟨⟨by simp, by simp⟩, by simp⟩⟩ fun _ => rfl
  replace g {C : LenCat ℚ} (N : A.scheme.nets.Mod C) := (g N).trans (zero_add _)
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => U * A.scheme.nets.defect U N + ∑ t ∈ T, |v t| * (ε * (#(window (Fin 2) (b + n)) • (V * A.scheme.nets.size V (moduleFromLevel H N (r + t))))))
    (.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun ε (p : 0 < ε) => ?_)
  obtain ⟨u, pu, small⟩ := small γ pos le ε p
  have mem (p w u) (h : 0 < w) : (γ.weak w u).parts.ϖ ∈ (γ.weak w u).parts.ideal p 0 :=
    Submodule.subset_span (R := ℚ) ⟨0, 0, _, γ.ϖ_mem u, γ.low_ϖ p u, by simp, by simpa, by simp, by rw [map_zero, add_zero]; rfl⟩
  obtain ⟨k, s, m, e⟩ := γ.exists_pow pu η
  choose D M P cut using fun t => cut (γ.weak 1 u).parts (moduleFromLevel H N (r + t)) k fun a =>
    γ.kills_principal (N := N) (d := 0) (fun a => kill true a 0 _ (mem _ _ _ (by positivity))) ⟨s, by simpa using m, e.symm⟩ _
  have := (abs_sub_abs_le_abs_sub ..).trans (h G (D := (D ·)) (N := N) nofun cut)
  simp only [g] at this
  refine (sub_le_iff_le_add.1 this).trans (add_le_add le_rfl ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun t _ => ?_)))
  have size : ∑ j ∈ range (2 * k), A.scheme.nets.size (b + n) (P t j) ≤ A.scheme.nets.size (b + n) (M t (2 * k)) := by
    rw [sum_congr rfl fun j m => let ⟨_, _, s⟩ := (cut t).ext j (mem_range.1 m); eq_sub_of_add_eq (A.scheme.nets.size_short (b + n) s).symm,
      sum_range_sub fun j => A.scheme.nets.size (b + n) (M t j)]
    exact sub_le_self _ (size_nonneg ..)
  grw [abs_mul, abs_sum_le_sum_abs, ← size.trans (sum_le_card_nsmul _ _ _ fun a _ => (cut t).bounded a), mul_sum _ _ ε]
  gcongr with j l; rw [mem_range] at l
  exact small _ (fun p => ((cut t).piece l).kills ((inherits_successor H N _).kills (kill p))) (fun a => (cut t).side j l a 0 _ (mem _ _ _ one_pos))
    (((A.scheme.nets.defect_mono _ (by omega)).trans ((cut t).regular j l).le).antisymm (defect_nonneg ..))

omit [NeZero q] in
theorem thin_of_le {Y : Scheme n} {γ : Y.Cut 0} {W : ℕ} (h : ∀ {C : LenCat ℚ} (N : Y.nets.Mod C), (∀ p, N.Kills (γ.parts.ideal p)) →
    |beta n q fun a => len (N.obj a)| ≤ W * Y.nets.defect W N) : γ.Thin q W := by
  intro C N reg kill
  have mem {a b s} (m : s ∈ Y.nets.hom a b) : s ∈ Y.forms.hom (Scheme.weight a) (Scheme.weight b) := by
    obtain rfl | ⟨d, rfl, h⟩ := Lifting.Forms.hom_cases m
    exacts [zero_mem _, Lifting.Forms.mem_hom (A := Y.forms) (d := Scheme.weight d) h (Scheme.weight.map_add a d).symm]
  refine abs_nonpos_iff.1 ((h (N.comap Y.nets.degrees (.id _) Scheme.weight mem) fun p a d s m => ?_).trans
    (mul_eq_zero_of_right _ (sum_eq_zero fun a m => sum_eq_zero fun k _ => ?_)).le)
  · change N.act (Scheme.weight a) (Scheme.weight (a + d)) s = 0
    rw [Scheme.weight.map_add]; exact kill p _ _ s m
  · have := reg (Scheme.weight a) (fun k => by simpa using mem_window.1 m k) k
    simp only [← Scheme.weight.map_add] at this; exact this

theorem Marked.thin : ∃ W : ℕ, ∀ {A : Cox n} (γ : Marked A q) {η : ℚ≥0}, 0 < η → η * degree n q ≤ 3 → (γ.weak (2 * η) η).Thin q W :=
  (Marked.beta_le n q).imp fun _ h _ γ _ pos le => thin_of_le n q (h γ pos le)

theorem Marked.exists_number : ∃ W : ℕ, ∀ {A : Cox n} (γ : Marked A q) {η : ℚ≥0}, 0 < η → η * degree n q ≤ 3 →
    ∃ F : Functional (fun _ : Unit => (γ.weak (2 * η) η).parts) (farSides n q) W, F.IsLong := by
  obtain ⟨U, thin⟩ := Marked.thin n q
  obtain ⟨V, K, c, -, h⟩ := Scheme.exists_weak_sections n q U
  obtain ⟨W, l, b⟩ := ((eventually_ge_atTop V).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop K)).exists
  refine (exists_shift (n := n) Unit (U := V) (μ := -Lifting.sides n q V c false)
    (neg_mem (add_mem (sum_mem fun a m => Submodule.smul_mem _ _ fun _ h => h a m) (zero_mem _))) (7 * W)).imp fun _ shift A γ η pos le => ?_
  choose ρ s using h (γ.weak (2 * η) η) (thin γ pos le)
  choose D Φ _ t chain using fun x : Stage => (s x.cat).tower l b
  obtain ⟨F, long, -⟩ := exists_functional (fun x => (t x).valid) (Ultrafilter.of_le _) fun x => copies_extend (Φ x) fun _ e => by simp [len_congr e]
  exact (shift F fun p => by simp [Lifting.sides]).imp fun _ h => h.1 (long fun x => long_of_chains (chain x))

end SteinbergForms.Canonical.Limit
