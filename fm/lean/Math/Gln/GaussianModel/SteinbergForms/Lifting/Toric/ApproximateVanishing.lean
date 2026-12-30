import Gln.GaussianModel.SteinbergForms.Lifting.Toric.BlowupRounding

noncomputable section
namespace SteinbergForms.Lifting.Toric
open CategoryTheory Limits RamanujanBound Finset Degrees Exp Scheme
open scoped NNRat Pointwise

variable {n k D : ℕ} {Y : Scheme n}

def hodge : Weight →ₗ[ℚ≥0] Class n := .inl .. ∘ₗ signed

theorem hodge_apply (w) : (hodge w : Class n) = (signed w, 0) := rfl

@[fun_prop] theorem continuous_signed : Continuous signed := continuous_pi fun k => continuous_subtype_val.comp (continuous_apply k)

theorem hodge_nef (w) : hodge w ∈ nef n := ⟨_, gives_pure w⟩

theorem mono_hodge (e : Exp n) : Y.mono e ∈ rees Y (hodge e.deg) :=
  rees_anti (mono_rees Y e) rfl fun v => show 0 ≤ lin e v by rw [lin_apply]; positivity

theorem smul_nef {g} (h : g ∈ nef n) {t : ℚ} (p : 0 ≤ t) : t • g ∈ nef n := nn_smul ⟨t, p⟩ g ▸ Submodule.smul_mem _ _ h

abbrev Letter (n k : ℕ) := (Fin n × Fin n) × Fin (k + 1)

def letter (p : Fin (k + 1) → Exp n) (B : Weight) (t : ℚ≥0) (a : Letter n k) : Exp n := pure B a.1.1 a.1.2 + t • p a.2

variable {p : Fin (k + 1) → Exp n} {g : Class n}

theorem gives_letter (h : Gives (univ.image p) g) (B t) : Gives (univ.image (letter p B t)) (hodge B + t • g) := by
  convert! (gives_pure B).add (h.smul t) using 1; ext; simp [mem_add, mem_smul_finset, letter]

theorem word_rees (h : Gives (univ.image p) g) (B t) (σ : Fin D → Letter n k) : Y.mono (∑ i, letter p B t (σ i)) ∈ rees Y (D • (hodge B + t • g)) := by
  induction D with
  | zero => simpa [Y.mono_zero] using one_rees Y
  | succ D ih =>
    have m := mem_image_of_mem (letter p B t) (mem_univ (σ 0))
    rw [Fin.sum_univ_succ, Y.mono_add, succ_nsmul']
    exact rees_mul (rees_anti (mono_rees Y _) ((gives_letter h B t).deg m) ((gives_letter h B t).le m)) (ih _)

variable [NeZero n]

variable (Y) in
def blowup (V : Words (Letter n k) (D + 1)) (c : Fintype.card (Letter n k) = D) (h : Gives (univ.image p) g) {d} (e : signed d = g.1) (B : Weight)
    {τ : ℚ≥0} {u} (l : τ • d ≤ u) : Window V.r Y where
  Ω := {α | α + τ • g ∈ nef n ∧ hodge B + τ • g - α ∈ nef n}
  H := (D + 1) • (hodge (B + 1) + (2 * τ) • g)
  w := (D + 1) • (B + 1 + (2 * τ) • d)
  signed_w := by rw [map_nsmul, map_add, map_smul, e]; rfl
  x := V.word (letter p (B + 1) (2 * τ))
  mem _ := word_rees h ..
  base α := weightOf (α + hodge u)
  base_eq a b := by
    have pos {α} (m : α + τ • g ∈ nef n) : 0 ≤ (α + hodge u).1 := (nef_nonneg m).trans fun k => by
      simpa [hodge_apply, ← e, NNRat.smul_def] using NNRat.coe_le_coe.2 (l k)
    simp [signed_weightOf (pos a.1), signed_weightOf (pos b.1)]
  generates {α β} j r := by
    have G := gives_letter h (B + 1) (2 * τ)
    have diff : β - α + hodge B + (2 * τ) • g ∈ nef n := by
      obtain ⟨a, b⟩ | rfl := r
      · convert add_mem a.2 b.1 using 1; classes
      · simpa using add_mem (hodge_nef B) ((nef n).smul_mem (2 * τ) ⟨_, h⟩)
    convert V.generates (p := letter p (B + 1) (2 * τ)) (fun l => rees Y (β - α + ((j + 1) * (D + 1) + l) • (hodge (B + 1) + (2 * τ) • g))) fun l => ?_ using 1
    · congr 1; classes
    · congr 2; classes
    rw [← add_assoc, succ_nsmul, ← add_assoc]
    refine rees_le_multiples G (u := 1) (fun _ => one_pos) ?_
    convert add_mem diff (nsmul_mem (show _ ∈ nef n from ⟨_, G⟩) (j * (D + 1) + l)) using 1
    rw [c, ← hodge_apply, map_add]; classes

variable (q : ℕ) [NeZero q] {S : Fin 2 → Finset (Fin n)}

variable (S) in
def Near (W : ℕ) (K : ℝ) (U : ℚ≥0 → Chow n) (s : Weight) : Prop := ∀ ⦃Y : Scheme n⦄ {C : LenCat ℚ} {N : Y.forms.Mod C} {χ κ ε u σ c}, Regular W N χ →
  Stratum N q κ S ε → Flat N W S u σ c → 0 < ε → ((κ + 1) * ε) • s ≤ u ⊓ σ → u ≤ 1 →
    ∀ r, |χ (ch n (signed u) * U ((κ + 1) * ε) * (r * β n q))| ≤ bound (r * β n q) * (K * c)

theorem near_single {i} (e : S 0 ∩ S 1 = {i}) : Near q S (n + 1) 1 1 (term q i).deg := by
  intro Y C N χ κ ε u σ c reg st flat _ small le r
  have dead : IsAnnihilatedByMonomial N (((κ + 1) * ε) • term q i) := by
    obtain ⟨s, ms, z⟩ := st.incident le_rfl i; obtain ⟨c, mem, rfl⟩ := mem_multiples.1 ms
    refine (Submodule.sub_mem_iff_left _ (sum_mem fun k _ => ?_)).1 z
    convert ann_mul (st.bad (bad_term q (i := k.1) (by simp [e, k.2])) le_rfl) (rees_le Y (signed.map_smul ..) (mem k)) using 2
    simp only [deg_smul, deg_term]; module
  have m := mem_inter.1 (e.ge (mem_singleton_self i))
  refine abs_le_bound (χ := χ ∘ₗ .mulLeft ℝ _) (fun a => ?_) _
  have := flat ![a.1, a.2] 0 (((κ + 1) * ε) • term q i) (le_trans (node_le a) (cast_le n.le_succ))
    (.smul (fun k j p => by simp [term_eq, good_coord m.1 k j p, good_coord m.2 k j p]) _) (by rw [zero_add, deg_smul]; exact small.trans inf_le_right)
  rw [dead.2, isoError_eq, rank_zero, add_zero, mul_zero, sub_zero] at this
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, Pi.one_apply, mul_one, mul_comm, ← AddChar.map_add_eq_mul, ← map_add,
    ← reg.len (by push_cast; exact add_le_add (node_le a) le), abs_of_nonneg (len_nonneg _), one_mul]
  exact le_of_add_le_of_nonneg_left this (len_nonneg _)

omit [NeZero q] in
theorem Flat.words {C : LenCat ℚ} {N : Y.forms.Mod C} {W H κ : ℕ} {u σ B d s v : Weight} {c ε τ} (flat : Flat N W S u σ c) (reg : Segre W N)
    (st : Stratum N q κ S ε) {F : Fan S} (hp : univ.image p = F.P) (V : Words (Letter n k) D) (lr : V.r ≤ W) (lH : H ≤ W) (eH : D • B = H)
    (deg : ∀ j, (p j).deg = d) (es : D • τ • d = s) (big : ε ≤ τ) {b} (lb : weight b + V.r • (H : Weight) ≤ W) (lv : v + V.r • s ≤ σ)
    (le : weight b + u + v ≤ W) {γ : ℕ → Weight} (e : ∀ j, γ j = weight b + u + v + j • (H + s)) :
    N.homology γ (fun i => Y.mono (V.word (letter p B τ) i)) ≤ 2 ^ V.r * c := by
  have split i : V.word (letter p B τ) i = V.word (fun a => pure B a.1.1 a.1.2) i + V.word (fun a => τ • p a.2) i := sum_add_distrib
  rw [funext e]; simp only [split]
  refine flat.homology reg lr lH (fun i => (V.deg (fun _ => deg_pure _ _ _) i).trans eH)
    (fun i => (V.deg (fun a => by rw [deg_smul, deg]) i).trans es) (fun i => ?_) (fun i j => ?_) lb lv le
  · by_cases! g : ∀ j, Good S (p (V.σ i j).2); · exact .inl (.sum fun j => (g j).smul _)
    obtain ⟨j, g⟩ := g
    exact .inr ((st.bad ((F.cases _ (by simp [← hp])).resolve_left g) big).mono
      (single_le_sum (f := fun j => τ • p (V.σ i j).2) (fun _ _ => zero_le) (mem_univ j)))
  · obtain ⟨m, g⟩ : ∃ m, Good S (p m) := by simpa [← hp] using F.good
    obtain ⟨x, e⟩ := V.onto fun _ => ((i, j), m)
    refine ⟨x, ?_, .sum fun _ => e ▸ g.smul _⟩
    simp only [Words.word, e, sum_const, card_fin, ← eH, pure, smul_add, Pi.smul_apply, smul_assoc]

set_option maxHeartbeats 600000 in
theorem exists_near (ne : ∀ k, (S k).Nonempty) :
    ∃ W K U s, IsUnit (U 0) ∧ (∀ (χ : Chow n →ₗ[ℝ] ℝ) r, Continuous fun ρ => χ (r * U ρ)) ∧ Near q S W K U s := by
  by_cases two : #(S 0 ∩ S 1) = 1
  · obtain ⟨i, e⟩ := card_eq_one.1 two; exact ⟨_, _, 1, _, isUnit_one, fun χ r => continuous_const (y := χ (r * 1)), near_single q e⟩
  obtain ⟨F, rules⟩ := Fan.exists_rules q ne two
  obtain ⟨k, p, hp⟩ := F.gives.exists_family
  have mem j : p j ∈ F.P := by simp [← hp]
  obtain ⟨d, hd⟩ : ∃ d, signed d = F.g.1 := ⟨_, F.gives.deg (mem 0)⟩
  have deg j : (p j).deg = d := signed_injective ((F.gives.deg (mem j)).trans hd.symm)
  obtain ⟨D, card⟩ : ∃ D, Fintype.card (Letter n k) = D := ⟨_, rfl⟩
  obtain ⟨V⟩ : Nonempty (Words (Letter n k) (D + 1)) := inferInstance
  obtain ⟨w, K, c, pos, one, round⟩ := exists_rounding V.two
  obtain ⟨H, eH⟩ : ∃ H, H = (D + 1) * (n + 2 + 1) := ⟨_, rfl⟩
  obtain ⟨s, es⟩ : ∃ s, s = ((D + 1) * 2 * (2 * k + 3)) • d := ⟨_, rfl⟩
  refine ⟨V.r + H + (n + (w + V.r) * H) + 1, 2 * K * (w * 2 ^ V.r), fun ρ => ∑ l ∈ range w, c l • ch n (signed (l • (H + ρ • s))),
    (w + V.r) • s + (2 * k + 3) • d, isUnit_sum one _, fun χ r => ?_, fun Y C N χ κ ε u σ t reg st flat ε₀ small le r => ?_⟩
  · simp only [mul_sum, map_sum, mul_smul_comm, χ.map_smul]
    exact continuous_finsetSum _ fun l _ => ((continuous_character₃ χ r).comp (f := fun ρ : ℚ≥0 => signed (l • (H + ρ • s))) (by fun_prop)).const_smul (c l)
  set ρ : ℚ≥0 := (κ + 1) * ε with hρ
  have τu : ((2 * k + 3) * ρ) • d ≤ u := le_trans (le_add_self.trans' (le_of_eq (by module))) ((smul_add ..).ge.trans (small.trans inf_le_left))
  let E := blowup Y V card (hp ▸ F.gives) hd (n + 2 : ℕ) τu
  obtain ⟨R⟩ := round E.levels (E.mod N)
  have split i : ∃ a e, E.x i = letter p ((n + 2 : ℕ) + 1) (2 * ((2 * k + 3) * ρ)) a + e ∧
      Y.mono e ∈ rees Y (E.H - hodge ((n + 2 : ℕ) + 1) - (2 * ((2 * k + 3) * ρ)) • F.g) :=
    ⟨V.σ i 0, _, Fin.sum_univ_succ fun j => letter p _ _ (V.σ i j),
      rees_congr (word_rees (hp ▸ F.gives) _ _ fun j : Fin D => V.σ i j.succ) (by simp only [E, blowup]; generalize hodge (n := n) _ = x; classes)⟩
  have inside {a : Weight} {g} (l : a ≤ (n + 2 : ℕ)) (x : ((2 * k + 3) * ρ) • F.g + g ∈ nef n) (y : ((2 * k + 3) * ρ) • F.g - g ∈ nef n) :
      hodge a + g ∈ E.Ω := by
    obtain ⟨b, e⟩ := exists_add_of_le l
    exact ⟨by convert add_mem (hodge_nef a) x using 1; abel, by convert add_mem (hodge_nef b) y using 1; rw [e, map_add]; abel⟩
  obtain ⟨μ, euler⟩ := exists_polynomial (Y := Y) (W := n + 2) R.M hodge le_self_add fun y a b e l all =>
    Window.regular R (g := hodge b) (fun i => e i ▸ mono_hodge _) (fun i => by
      obtain ⟨a, x, eq, m⟩ := split i; obtain ⟨j, l⟩ := all a.1.1 a.1.2
      obtain ⟨f, h⟩ := exists_add_of_le (l.trans (pure_mono (b := (n + 2 : ℕ) + 1) le_self_add _ _))
      refine ⟨j, f + (2 * ((2 * k + 3) * ρ)) • p a.2 + x, by rw [eq, letter, h]; abel, ?_⟩
      rw [Y.mono_add, Y.mono_add]; rw [← deg_pure (_ + 1) a.1.1 a.1.2, h, deg_add, e, map_add] at m
      exact rees_congr (rees_mul (rees_mul (mono_hodge f) (mono_smul_rees (F.gives.deg (mem _)) (F.gives.le (mem _)) _)) m) (by abel))
      (fun j => by rw [succ_nsmul, ← add_assoc, map_add]) fun j o => add_zero (hodge (n := n) (a + j • b)) ▸
        inside (le_trans (by gcongr) l) (by simpa using (nef n).smul_mem _ F.mem_nef) (by simpa using (nef n).smul_mem _ F.mem_nef)
  have zero : μ (r * β n q) = 0 := by
    obtain ⟨x, e⟩ := geom_dvd (n := n) q (ε := ε) (by positivity); set G := geom n (ch n _ - 1) _
    suffices μ (ch n 1 * G * (ch n (-1) * r * x)) = 0 by
      rw [← this, e]; congr 1; linear_combination (r * G * x) * (by simpa using (ch n).map_add_eq_mul 1 (-1) : 1 = ch n 1 * ch n (-1))
    refine (apply_eq (μ ∘ₗ .mulLeft ℝ _) _).trans (sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_)
    have half {g} (h : F.g + g ∈ nef n) {l : ℤ} (b : |l| ≤ 2 * (k + 1)) : ((2 * k + 3) * ρ) • F.g + (ε • g + l • ρ • F.g) ∈ nef n := by
      have : (0 : ℚ) ≤ l + 2 * (k + 1) := mod_cast neg_le_iff_add_nonneg.1 (abs_le.1 b).1
      convert add_mem ((nef n).smul_mem ε h) (smul_nef F.mem_nef (t := κ * ε + (l + 2 * (k + 1)) * ρ) (by positivity)) using 1; rw [hρ]; classes
    refine .trans (congrArg μ ?_) (rules _ (Window.rules R st mem (o := hodge (node a + 1)) (fun i => ?_) fun {g} h l b => ?_)
      ((ch n).compAddMonoidHom (DistribSMul.toAddMonoidHom _ (ε : ℚ))) (μ ∘ₗ .mulLeft ℝ (ch n (signed (node a) + 1))) fun v h => ?_)
    · change _ * G * _ = _ * G; rw [AddChar.map_add_eq_mul]; ring
    · obtain ⟨a, x, eq, m⟩ := split i
      refine ⟨a.2, pure ((n + 2 : ℕ) + 1) a.1.1 a.1.2 + ((4 * k + 5) * ρ) • p a.2 + x, by rw [eq, letter, hρ]; generalize pure _ _ _ = z; module, ?_⟩
      rw [Y.mono_add, Y.mono_add]
      exact rees_congr (rees_mul (rees_mul (mono_hodge _) (mono_smul_rees (F.gives.deg (mem _)) (F.gives.le (mem _)) _)) m)
        (by rw [deg_pure, hρ]; generalize hodge (n := n) _ = x; classes)
    · rw [add_assoc]
      refine inside (by push_cast; exact add_le_add (node_le a) fun _ => one_le_two) (half h.1 b) ?_
      convert half (sub_eq_add_neg F.g g ▸ h.2) (l := -l) (by rwa [abs_neg]) using 1; rw [hρ]; classes
    have abs j : |ε * v j| ≤ 1 := by
      have a := nef_nonneg h.1 j; have b := nef_nonneg h.2 j; simp [← hd] at a b
      have : ε * d j ≤ 1 := le_trans (mul_le_mul_left ((le_mul_of_one_le_left zero_le le_add_self).trans
        (le_mul_of_one_le_left zero_le (le_add_left (by simp)))) _) (τu.trans le j)
      grw [abs_mul, abs_le.2 ⟨by linarith, b⟩]; simpa using NNRat.coe_le_coe.2 this
    obtain ⟨b, e⟩ : ∃ b, signed b = signed (node a) + 1 + (ε : ℚ) • v := ⟨_, signed_weightOf (n := n) (g := (_, 0)) fun j => by
      simp; linarith [(abs_le.1 (abs j)).1, (node a j).coe_nonneg]⟩
    rw [show hodge (node a + 1) + ε • (v, 0) = (hodge b : Class n) by rw [nn_smul, hodge_apply, hodge_apply, e]; ext <;> simp,
      euler b fun j => NNRat.coe_le_coe.1 ?_, e]
    · exact congrArg μ ((ch n).map_add_eq_mul ..)
    · have := congrFun e j; have l : (node a j : ℚ) ≤ n := mod_cast node_le a j
      simp at this ⊢; linarith [(abs_le.1 (abs j)).2]
  rw [← sub_zero (χ _), ← zero]
  refine abs_le_bound (χ := χ ∘ₗ .mulLeft ℝ _ - μ) (fun a => ?_) _
  have base : E.base (hodge (node a)) = node a + u := weightOf_eq (map_add ..)
  have step : E.w = H + ρ • s := by ext1; simp [E, blowup, eH, es]; ring
  have tiny : (w + V.r) • ρ • s ≤ u ⊓ σ := le_trans (by rw [smul_add, smul_comm]; exact le_self_add) small
  have int (l : ℕ) : weight (![a.1.1, a.2.1] + l • (H : Fin 2 → ℕ)) = node a + l • (H : Weight) := by
    rw [map_add, map_nsmul]; rfl
  have parts (l : ℕ) : node a + u + l • (H + ρ • s) = node a + l • (H : Weight) + u + l • ρ • s := by module
  have win {l} (m : l ∈ range w) : node a + u + l • (H + ρ • s) ≤ (V.r + H + (n + (w + V.r) * H) + 1 : ℕ) := by
    have o : l ≤ w + V.r := le_add_right (mem_range.1 m).le
    rw [parts]; refine le_trans ?_ (cast_le (W := n + (w + V.r) * H + 1 + 1) (by have := V.two; omega))
    rw [Nat.cast_succ, Nat.cast_succ]
    exact add_le_add_three (within (node_le a) o le_rfl) le ((nsmul_le_nsmul_left zero_le o).trans (tiny.trans (inf_le_of_left_le le)))
  have near := Window.len_near R pos.le (hodge (node a))
  rw [euler _ (le_trans (node_le a) (cast_le le_self_add)), base, step, abs_sub_comm] at near
  refine le_trans (le_of_eq ?_) (near.trans ?_)
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_sum, sum_mul, map_sum]; congr! 3 with l m
    rw [reg.len (win m), signed.map_add, signed.map_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, mul_smul_comm, smul_mul_assoc, map_smul,
      mul_rotate (ch n (signed (node a)))]; rfl
  rw [mul_assoc (2 * K)]; gcongr
  refine (sum_le_card_nsmul _ _ (2 ^ V.r * t) fun l m => ?_).trans (by simp [mul_assoc])
  have o : l + V.r ≤ w + V.r := by simpa using (mem_range.1 m).le
  exact flat.words q reg.segre st hp V (H := H) (B := (n + 2 : ℕ) + 1) (τ := 2 * ((2 * k + 3) * ρ)) (s := ρ • s) (by omega) (by omega)
    (by rw [eH, nsmul_eq_mul]; push_cast; ring) deg (by rw [es]; module) ((le_mul_of_one_le_left zero_le le_add_self).trans
      ((le_mul_of_one_le_left zero_le (le_add_left (by simp))).trans (le_mul_of_one_le_left zero_le one_le_two)))
    (b := ![a.1.1, a.2.1] + l • (H : Fin 2 → ℕ)) (v := l • ρ • s)
    (by rw [int, add_assoc, ← add_smul]; exact (within (node_le a) o le_rfl).trans (cast_le (by omega)))
    (add_smul l V.r (ρ • s) ▸ (nsmul_le_nsmul_left zero_le o).trans (tiny.trans inf_le_right)) (by rw [int, ← parts]; exact win m)
    fun j => by rw [int]; module

end SteinbergForms.Lifting.Toric
