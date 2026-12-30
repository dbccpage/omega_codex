import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.LocalLiftExtension
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.ZoneEdges
import Gln.GaussianModel.SteinbergForms.Leaf.Morse.Main

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Finset
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Pointwise MatrixGroups Topology
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {U Ω : Set (Pt n)} {u v w χ H h Θ : Pt n → ℝ≥0} {ε : ℝ≥0}

theorem _root_.SteinbergForms.Leaf.PeriodApproxReading.Has.div {S : PeriodApproxReading n ε} {f g} (a : S.Has w f) (b : S.Has w g) (p : Above U w) (e : ∀ᶠ z in S.F, z ∈ U ∧ ‖g z‖₊ = w z) :
    ∃ t ∈ S.R, ∀ᶠ z in S.F, ‖(f / g) z - t z‖₊ < 1 := by
  obtain ⟨⟨q, l, f', x, a⟩, ⟨r, k, g', y, b⟩, c, o, C⟩ := And.intro a (And.intro b p)
  refine ⟨_, mul_mem x (S.inv y ⟨c, o, ?_⟩), ?_⟩ <;> filter_upwards [a, b, e, S.slack_mem] with z a b ⟨m, e⟩ s <;> have C := C z m <;> rw [← e] at a b C
  · rwa [nn_eq_of_lt (b.2.trans_lt (mul_lt_of_lt_one_left (o.trans_le C) (max_lt k s.2)))]
  exact (nn_div_sub_le (nnnorm_pos.1 (o.trans_le C)) (max_lt k s.2) (a.2.trans (mul_le_mul_left le_sup_left _)) b.2
    (mul_le_of_le_of_le_one le_sup_right (by simpa using div_le_one_of_le₀ a.1 zero_le))).trans_lt (max_lt (max_lt l s.2) (max_lt k s.2))

variable (L) in
theorem bump_on (three : 3 ≤ n) (hχ : Vertical χ) (χ1 : 1 ≤ χ) (e : Ω = {z | χ z ≤ pw (-1)}) (bd : Bounded Ω) (sub : Ω ⊆ U) (hv : Vertical v) (v1 : 1 ≤ v)
    (sup : ∀ z, 1 < v z → χ z = 1) (C : IsCutoff U ε H h) (gw : GoodWeight U ε w) (aw : Above U w) (gΘ : GoodWeight U ε Θ) (aΘ : Above U Θ)
    {J : Type} [Fintype J] {τ : J → Pt n → ℝ≥0} (hτ : ∀ j, Vertical (τ j)) (R : ℝ) {η : ℝ} (p : 0 < η) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a ∈ Set.Icc 0 R, ∀ b ∈ Set.Icc 0 R, ∀ (e : J → ℝ) (ρ : Pt n → ℝ≥0), (∀ j, |e j| ≤ δ) →
      (∀ z, 1 < v z → ρ z = w z ^ a * (Θ z * (H z / h z)) ^ b * ∏ j, τ j z ^ e j) → (∃ b : J → ℝ, ∀ z, ρ z = ∏ j, τ j z ^ b j) → Above .univ ρ →
      ∀ φ : L.Fun, φ.LocallyNear Ω ρ → ∃ (x : Bop K) (ψ : L.Fun), Shrinks x (η * δ) ∧ (ψ - op x • φ).IsBoundedByPow .univ Ω ρ ∧ ψ.LocallyNear Ω fun z => ρ z / v z ^ δ := by
  have S : {z | 1 < v z} ⊆ Ω := fun z m => e ▸ (sup z m).trans_le (negPower_zero ▸ negPower_anti (by simp))
  have m1 : Vertical fun _ : Pt n => pw (-1) := by simpa using Vertical.pw (n := n) (-1)
  have sp : Special Ω := e ▸ hχ.special m1
  let g := ![H, w, Θ, h]
  have this (k) : ∃ δ, (k ≠ 3 → δ = ε) ∧ GoodWeight U δ (g k) ∧ Above U (g k) := by
    fin_cases k; exacts [⟨ε, by simp, C.good, C.above.mono fun z _ => C.le z⟩, ⟨ε, by simp, gw, aw⟩, ⟨ε, by simp, gΘ, aΘ⟩, C.lower.imp fun _ h => ⟨by simp, h, C.above⟩]
  choose δ D good ab using this
  choose ρ V E using fun k => (good k).exists_vertical (ab k) bd sub
  choose f F gen using fun k => ((good k).subset sub).nearly sp ((ab k).subset sub)
  have B := L.bump three hv v1 (bd.subset S) V (f := f) (fun k a m => by
      obtain ⟨q, l, t, c, N⟩ := (F k a m).2 _ S (bd.subset S)
      exact ⟨q, l, t, c, fun V m => (N V m).imp_right (.imp fun _ h => ⟨h.1, fun z m => E k (S m.1) ▸ h.2 z m⟩)⟩)
    (fun k z m => (E k (S m)).trans (gen k z (S m))) (fun z m => by rw [E _ (S m), E _ (S m)]; exact C.le z) (fun 𝒰 m t T o => by
      have O : Ω ∈ 𝒰 := m.mono fun _ m => S m.1
      choose k K a A b B N T using T
      have r (i) (a) (m : a ∈ f (k i)) : ∀ᶠ S in readingsFilter Ω ε, S.Has (g (k i)) a := D _ (K i) ▸ (F _ a m).1
      have := eventually_all.2 fun i => (r i _ (A i)).and (r i _ (B i))
      rw [readingsFilter, inf_comm, eventually_inf_principal] at this
      obtain ⟨S, ⟨e, L⟩, r⟩ := ((C.thin 𝒰 (mem_of_superset O sub) (m.mono fun z m => (E 3 (S m.1)).ge.trans_lt (m.2.trans_eq (E 0 (S m.1))))).and_eventually
        (this.filter_mono inf_le_right)).exists
      specialize r (e.le O)
      choose s x y using fun i => (r i).1.div (r i).2 (ab _) (e ▸ (N i).mp (mem_of_superset O fun z m h => ⟨sub m, h.trans (E _ m)⟩))
      have := L _ s x (o.of_near fun i => T i ▸ e ▸ y i); omega)
    (τ := fun j : Option J => j.elim χ τ) (by rintro (_ | _); exacts [hχ, hτ _]) R p
  filter_upwards [B, self_mem_nhdsWithin] with δ B (_ : 0 < δ) a x b y f ρ' l N ⟨d, D⟩ ⟨c, o, A⟩ φ P
  obtain ⟨C, Φ⟩ := φ.exists_le
  obtain ⟨M, m⟩ := pow_unbounded_of_one_lt (C / c) (show 1 < pw (-1) from negPower_zero ▸ powNeg_lt_powNeg_iff.2 (by simp))
  obtain ⟨x, r, s, a, b⟩ := B ![0, a, b, b] (·.elim 0 f) (fun z => ρ' z * χ z ^ M) (fun k => by fin_cases k; exacts [⟨le_rfl, x.1.trans x.2⟩, x, y, y])
    (by rintro (_ | _); exacts [by simpa using le_of_lt ‹_›, l _]) 1 one_pos (fun z m => by simp [N z m, sup z m, E _ (S m), g, NNReal.mul_rpow, mul_assoc])
    ⟨(·.elim M d), by simp [D, mul_comm]⟩ φ <| .cover (s := univ) (V := ![Ω, {z | pw (-1) ≤ χ z}]) fun z _ => by
      obtain k | k := le_total (χ z) (pw (-1))
      · exact ⟨0, mem_univ _, e ▸ k, sp, P.mono Set.inter_subset_right fun z _ => le_mul_of_one_le_right' (one_le_pow₀ (χ1 z))⟩
      exact ⟨1, mem_univ _, k, m1.special hχ, (Φ.mono le_top le_top fun z k => ((div_lt_iff₀' o).1 m).le.trans (mul_le_mul' (A z k.1) (pow_le_pow_left' k.2 _))).near.locally⟩
  have R : (op x • φ - r - op x • φ).IsBoundedByPow .univ Ω ρ' := sub_sub_cancel_left (op x • φ) r ▸
    a.neg.mono le_top le_top fun z _ => by by_cases m : 1 < v z <;> simp [m, sup]
  refine ⟨x, _, s, R, .cover (s := univ) (V := ![{z | χ z ≤ 1}, {z | v z ≤ 1}]) fun z _ => ?_⟩
  obtain k | k := lt_or_ge 1 (v z)
  · exact ⟨0, mem_univ _, (sup z k).le, hχ.special .one, b.mono le_top fun z m => by simp [(χ1 z).antisymm' m.2]⟩
  · exact ⟨1, mem_univ _, k, hv.special .one, ((P.integral s.1).congr R).mono Set.inter_subset_left fun z m => by simp [(v1 z).antisymm' m.2]⟩

variable (L Ω) in
def Lowers (v w : Pt n → ℝ≥0) (η : ℝ) : Prop := w ≤ v ∧ ∀ φ : L.Fun, φ.Invariant Ω v → φ.LocallyNear Ω v →
  ∃ (x : Bop K) (ψ : L.Fun), Shrinks x η ∧ (ψ - op x • φ).IsBoundedByPow .univ Ω v ∧ ψ.Invariant Ω w ∧ ψ.LocallyNear Ω w

theorem Lowers.chain {ρ : ℕ → Pt n → ℝ≥0} {η k} (h : ∀ j < k, L.Lowers Ω (ρ j) (ρ (j + 1)) η) : L.Lowers Ω (ρ 0) (ρ k) (k * η) := by
  induction k with
  | zero => exact ⟨le_rfl, fun φ a b => ⟨1, φ, by simpa using .one, by simpa using .zero, a, b⟩⟩
  | succ k i =>
    rw [Nat.forall_lt_succ_right] at h; obtain ⟨⟨l, i⟩, m, h⟩ := h.imp_left i
    refine ⟨m.trans l, fun φ a b => ?_⟩
    obtain ⟨x, χ, s, c, a, b⟩ := i φ a b
    obtain ⟨y, ψ, t, d, a⟩ := h χ a b
    exact ⟨x * y, ψ, by simpa [add_mul] using s.mul t, (d.mono le_top le_rfl fun z _ => l z).tri (by simpa [smul_sub, mul_smul] using c.integral t.1), a⟩

variable (L) in
theorem exists_lowers (three : 3 ≤ n) (s : Steady U) (C : IsCutoff U ε H h) {k : ℕ} (o : k ≠ 0) (gw : GoodWeight U ε (w ^ k)) (aw : Above U w)
    (gΘ : GoodWeight U ε Θ) (vΘ : Vertical Θ) (Θ1 : 1 ≤ Θ) (out : ∀ z, Θ z ≤ pw (-2) → z ∈ U) {Y} (b : Bounded Y) (i : ∀ z ∈ Y, Θ z = 1 ∧ H z = h z) :
    ∃ Ω v, Bounded Ω ∧ Y ⊆ Ω ∧ Ω ⊆ U ∧ Ω.EqOn v w ∧ ∀ T ≥ 1, ∀ η > 0, ∃ ρ, L.Lowers Ω v ρ η ∧ ∀ z ∈ Y, ρ z = w z * pw T := by
  classical
  have p1 : 1 ≤ pw (-1) := negPower_zero ▸ negPower_anti (by simp)
  have out' (z) (l : Θ z ≤ pw (-1)) := out z (l.trans (by simp))
  obtain ⟨u, E⟩ : ∃ u : Pt n → ℝ≥0, ∀ z, u z = max 1 (pw (-1) / Θ z * (h z / H z)) := ⟨_, fun _ => rfl⟩
  have r (z) : h z / H z ≤ 1 := div_le_one_of_le₀ (C.le z) zero_le
  have one {z x} (l : pw (-1) ≤ Θ z) (r : x ≤ 1) : max 1 (pw (-1) / Θ z * x) = 1 := max_eq_left (mul_le_one' (div_le_one_of_le₀ l zero_le) r)
  have su (z) (m : 1 < u z) : Θ z ≤ pw (-1) := le_of_not_ge fun l => m.ne' ((E z).trans (one l (r z)))
  have eu (z) (m : 1 < u z) : u z = pw (-1) / Θ z * (h z / H z) := by have := E z; grind
  have u1 : 1 ≤ u := fun z => E z ▸ le_sup_left
  have hu : Vertical u := .of_local fun V a => by
    obtain ⟨_, g⟩ := C.lower
    obtain ⟨⟨f, x, A⟩, g, y, B⟩ := And.intro (g.exists_vertical C.above (a.1.subset Set.inter_subset_left) Set.inter_subset_right)
      (C.good.exists_vertical (C.above.mono fun z _ => C.le z) (a.1.subset Set.inter_subset_left) Set.inter_subset_right)
    refine ⟨_, Vertical.one.sup (((Vertical.pw (-1)).div vΘ).mul (Vertical.one.inf (x.div y))), fun z m => ?_⟩
    obtain l | l := le_total (Θ z) (pw (-1)); · simp [E, A ⟨m, out' z l⟩, B ⟨m, out' z l⟩, r]
    simpa only [E, one l (r z), Rat.cast_neg, Rat.cast_one] using! one l (min_le_left 1 (f z / g z))
  obtain ⟨v, V, P⟩ := hu.exists_bumps u1 (fun z => E z ▸ max_le p1 (mul_le_of_le_of_le_one (div_le_self zero_le (Θ1 z)) (r z))) (fun γ z => by
    have (γ : SL(n, ℚ_[ℓ])) (z) : u z ≤ u (γ • z) := (le_or_gt (u z) 1).elim (·.trans (u1 _)) fun m => by
      have m := out' z (su z m); rw [E, E, gΘ.3 γ z m, C.good.3 γ z m, C.lower.choose_spec.3 γ z m]
    exact (this γ z).antisymm' (by simpa using this γ⁻¹ (γ • z))) s fun z m => out' z (su z m)
  obtain ⟨⟨B, bB, pr⟩, D, cD, co⟩ := And.intro C.proper (L.cocompact L.isOpen_window L.nonempty_window)
  choose f F part bf eq using fun j => (V j).1.part (bB.compact_smul cD)
  have f1 (j z) : 1 ≤ f j z := by obtain e | e := part j z; exacts [e.ge, e ▸ (V j).1.2 z]
  have fv (j z) : f j z ≤ v j z := by obtain e | e := part j z; exacts [e ▸ (V j).1.2 z, e.le]
  have fu {j z} (m : 1 < f j z) := m.trans_le ((fv j z).trans ((V j).2 z))
  obtain ⟨χ, hχ, χ1, bd, sub, I⟩ := s.exists_exhaustion vΘ out (b.union (sup_induction (s := range (n + 1)) (p := Bounded) (b.subset bot_le) (fun _ h _ => h.union) fun j _ => bf j))
  generalize eΩ : {z | χ z ≤ pw (-1)} = Ω at bd sub
  have O {z} (e : χ z = 1) : z ∈ Ω := eΩ ▸ e.trans_le p1
  have YΩ : Y ⊆ Ω := fun z m => O (I z (.inl m) ((i z m).1.trans_le p1))
  replace I (j) (l : j < n + 1) (z) (m : 1 < f j z) := I z (.inr (le_sup (f := fun j => {z | 1 < f j z}) (mem_range.2 l) m)) (su z (fu m))
  have ak : Above U (w ^ k) := let ⟨_, p, l⟩ := aw; ⟨_, pow_pos p k, fun z m => pow_le_pow_left' (l z m) k⟩
  obtain ⟨g, vg, ⟨c, p, ag⟩, eg⟩ : ∃ g, Vertical g ∧ Above .univ g ∧ Ω.EqOn g (w ^ k) := by
    obtain ⟨⟨g, a, e⟩, c, p, l⟩ := And.intro (gw.exists_vertical ak bd sub) ak
    obtain ⟨q, -, d⟩ := exists_negPower_between p
    exact ⟨_, (Vertical.pw q).sup a, ⟨_, negPower_pos q, by simp⟩, fun z m => (congrArg _ (e m)).trans (max_eq_right (d.le.trans (l z (sub m))))⟩
  have ew (z) (m : z ∈ Ω) : g z ^ (k : ℝ)⁻¹ = w z := by rw [eg m]; exact NNReal.pow_rpow_inv_natCast _ o
  refine ⟨Ω, _, bd, YΩ, sub, ew, fun T t η e => ?_⟩
  let τ : Bool ⊕ Fin (n + 1) → Pt n → ℝ≥0 := Sum.elim (cond · g u) (v ·)
  obtain ⟨A, a, N⟩ := ((eventually_gt_atTop 0).and <| (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat T,
    (eventually_gt_atTop 0).mono fun A a => show 0 < T / A by positivity⟩).eventually <| (range (n + 1)).eventually_all.2 fun j m =>
      L.bump_on three hχ χ1 eΩ.symm bd sub (F j) (f1 j) (I j (mem_range.1 m)) C gw ak ((GoodWeight.pw 1).mul gΘ) (.mul (.const (negPower_pos _)) ⟨1, one_pos, fun z _ => Θ1 z⟩)
        (τ := τ) (by rintro ((_ | _) | j); exacts [hu, vg, (V j).1.1]) T (η := η / T / (n + 1)) (by positivity)).exists
  have d : 0 < T / A := by positivity
  have TA : A * (T / A) = T := by field_simp
  generalize T / A = δ at N d TA
  let ρ (a j : ℕ) (z) := g z ^ (k : ℝ)⁻¹ / u z ^ (a * δ) / (∏ i ∈ range j, v i z) ^ δ
  suffices ∀ a < A, ∀ j < n + 1, L.Lowers Ω (ρ a j) (ρ a (j + 1)) (η / T / (n + 1) * δ) by
    refine ⟨ρ A 0, ?_, fun z m => ?_⟩
    · convert Lowers.chain (ρ := (ρ · 0)) (k := A) fun a l => show L.Lowers Ω _ _ ((n + 1 : ℕ) * (η / T / (n + 1) * δ)) by
        convert Lowers.chain (this a l) using 1; ext1 z; simp [ρ, P, add_mul, NNReal.rpow_add (one_pos.trans_le (u1 z)).ne', div_div] using 1
      exacts [by simp [ρ], by rw [← TA]; push_cast; field_simp]
    · simp [ρ, ew z (YΩ m), TA, E, i z m, (C.above.pos (sub (YΩ m))).ne', p1, negPower_rpow, negPower_neg T]
  intro a l j m
  have v1 (i z) : 1 ≤ v i z := (V i).1.2 z
  have S (z) : ρ a (j + 1) z = ρ a j z / v j z ^ δ := by simp only [ρ, prod_range_succ, NNReal.mul_rpow, div_div, mul_assoc]
  have Q (z) : ρ a j z = g z ^ (k : ℝ)⁻¹ * (u z)⁻¹ ^ (a * δ) * ∏ i : Fin (n + 1), v i z ^ if i < j then -δ else 0 := by
    rw [Fin.prod_univ_eq_prod_range (fun i => v i z ^ if i < j then -δ else 0), ← prod_subset (range_mono m.le) (by simp +contextual [not_lt_of_ge]),
      prod_congr rfl fun i m => by rw [ite_eq_left (mem_range.1 m)]]
    simp [ρ, div_eq_mul_inv, NNReal.rpow_neg, NNReal.inv_rpow, NNReal.finsetProd_rpow]
  refine ⟨fun z => (S z).trans_le (div_le_self zero_le (NNReal.one_le_rpow (v1 ..) d.le)), fun φ x y => ?_⟩
  obtain ⟨X, ψ, sh, le, ne⟩ := N j (mem_range.2 m) (k : ℝ)⁻¹ ⟨by simp, k.cast_inv_le_one.trans t⟩ (a * δ) ⟨by positivity, by grw [l, TA]⟩
    (Sum.elim 0 fun i => if i < j then -δ else 0) (ρ a j) (by rintro (_ | _) <;> simp [apply_ite abs, apply_ite (· ≤ δ), abs_of_pos d, d.le]) (fun z q => by
      rw [Q, eg (O (I j m z q)), eu z (fu q)]; simp [τ, negPower_neg, mul_comm])
    ⟨Sum.elim (cond · (k : ℝ)⁻¹ (-(a * δ))) fun i => if i < j then -δ else 0, by simp [Q, τ, NNReal.rpow_neg, NNReal.inv_rpow]⟩
    ⟨c ^ (k : ℝ)⁻¹ / pw (-1) ^ (a * δ) / (∏ _ ∈ range j, pw (-1)) ^ δ, by have := negPower_pos (-1); positivity, fun z _ => by
      have l : u z ≤ pw (-1) := E z ▸ max_le p1 (mul_le_of_le_of_le_one (div_le_self zero_le (Θ1 z)) (r z))
      exact div_le_div₀ zero_le (div_le_div₀ zero_le (by grw [ag z trivial]) (NNReal.rpow_pos (one_pos.trans_le (u1 z))) (by gcongr))
        (NNReal.rpow_pos (prod_pos fun i _ => one_pos.trans_le (v1 i z))) (by gcongr with i; exact ((V i).2 z).trans l)⟩ φ y
  refine ⟨X, (exists_step (eΩ ▸ hχ.special (by simpa using Vertical.pw (n := n) (-1))) bd (V j).1 (F j) (part j) (fun z q => O (I j m z q)) (fun g z q => ?_)
    (fun z e => by simp [S, e]) (fun γ z a b => ?_) (x.integral sh.1) (y.integral sh.1) le
    (ne.mono (fun _ => And.left) fun z m => by rw [S, m.2.antisymm (fv ..)])).imp fun _ => .intro sh⟩
  · have l := q.trans_le ((V j).2 z); have M := out' z (su z l)
    obtain ⟨β, b⟩ := pr z M <| by
      grw [eu z l, div_le_self zero_le (Θ1 z), negPower_neg, one_lt_inv_mul₀ (negPower_pos _), lt_div_iff₀ ((C.above.pos M).trans_le (C.le z))] at l; exact l
    obtain ⟨γ, x, y⟩ := co g β⁻¹
    refine ⟨γ⁻¹, by simpa [Set.mem_inv_smul_set_iff], ?_⟩
    rw [map_inv, Set.mem_inv_smul_set_iff]; exact q.trans_eq ((eq j ⟨_, y, _, b, by simp [mul_smul]⟩).trans ((V j).1.inv ..)).symm
  · simp only [ρ, ← P, (V _).1.inv, eg a, eg (Set.mem_smul_set_iff_inv_smul_mem.1 b), gw.3 _ z (sub a), and_self]

end SteinbergForms.Leaf.Setting
