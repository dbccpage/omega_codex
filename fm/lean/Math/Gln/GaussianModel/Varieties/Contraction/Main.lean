import Gln.GaussianModel.Varieties.Contraction.TestVanishing
import Gln.GaussianModel.Varieties.Contraction.Seminorms

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Filter Topology Module RamanujanBound Function Finset Local.Value GaussianCohomology GaussianFoundations.Laurent
open Jets (rlen)
open Finsupp (linearCombination)

attribute [local irreducible] Local.Value.eval Local.Value.map Local.Mod.tensAct Local.Value.sub Local.Value.part Local.Value.mark Germs.dim Germs.defect
  Layout.Kernel.value Layout.Kernel.part Layout.Kernel.δ Layout.meet Ord.generic

variable {A F R J : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] [Fintype J] {S : Blocks}
  (X : Variety A) [e : Embedded X S] [Jets.Base X] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {γ : Germs F R} {side : S.ι → Bool}

theorem eventually_cut_omega (_ : ∀ k, S.moving k) : ∀ᶠ a in atTop, ∀ s, (∀ k, 0 < s k) → ∀ E : Ord X, E.Regular s a → E.Cut s a → ∀ d ≥ a, (E.omega d).Cut s a := eventually_cut X

variable {X} (g : Good X γ side Weil.curve) [Nonempty S.ι] [Transfer.Rational A]

theorem Ord.Sound.mono {E : Ord X} {s a b} (h : E.Sound s a) (l : a ≤ b) : E.Sound s b := fun v k =>
  (h v (l.trans <| k · ·)).imp (fun h n p c k => h n p c (by omega)) fun h n p d x c y => h n p d (l.trans x) c (l.trans y)

theorem IsMean.mono {a b D} (h : IsMean b D) (l : a ≤ b) : IsMean a D := ⟨h.1.imp fun _ h w m => (h w m).imp_right fun h _ m => l.trans (h _ m), h.2⟩

theorem IsMean.cons {a b D} (h : IsMean a D) (l : a ≤ b) : IsMean a (D.mapDomain (b :: ·)) := ⟨h.1.elim fun n h => ⟨n + 1, fun w m => by
  obtain ⟨w, k, rfl⟩ := mem_image.1 (Finsupp.mapDomain_support m); simpa [l] using h w k⟩, (Finsupp.sum_mapDomain_index (by simp) (by simp)).trans h.2⟩

theorem Ord.mem_act {D G} {E : Ord X} (m : E ∈ (act D G).support) : ∃ w ∈ D.support, ∃ F ∈ G.support, w.foldr (fun d E => E.omega d) F = E := by
  classical
  rw [act, Finsupp.sum, LinearMap.sum_apply] at m
  exact (Finsupp.mem_support_finsetSum _ m).imp fun _ => .imp_right fun m => mem_image.1 (Finsupp.mapDomain_support (Finsupp.support_smul m))

namespace Layout
variable {G : Local A} {L : Layout S G} {z : G.O} {Λ : Type} [Ring Λ] [BigLength Λ] {w : ℕ}

theorem Regular.within {M : G.Mod Λ _} {N} (h : L.Regular X w z M N) {a n : ℕ} (x : n ≤ a) (y : a + n ≤ w) {r} (l : size S w N ≤ r) : L.Within X z a n r 0 M N := ⟨h.1, fun i k => by
  rw [abs_le] at k; lift i to ℕ using by omega
  exact ⟨(single_le_sum (f := fun a : ℕ => rlen Λ (N a)) (fun _ _ => realLength_nonneg) (mem_range.2 (by omega))).trans l, h.2 i (by omega) (by omega)⟩⟩

variable (L X w z) in
structure Probe : Type 1 where
  Λ : Type
  [ring : Ring Λ] [big : BigLength Λ]
  M : G.Mod Λ (L.integral X)
  N : ℤ → Submodule Λ M
  regular : L.Regular X w z M N

attribute [instance] Probe.ring Probe.big

def Probe.zero [Central z] [L.Divisible] (Q : G.Value Λ) : L.Probe X z w := ⟨Λ, _, _, (Graded.bot (M := L.sec X Q)).spared, fun _ _ _ =>
  have := (Graded.bot (z := z) (L := L) (M := L.sec X Q)).fin
  ((Graded.bot (z := z) (L := L) (M := L.sec X Q)).axes.dfc_eq_zero_of_koszul_exact fun s m => (show s = 0 from funext fun U => m.1 U trivial) ▸ zero_mem _).le⟩

variable (L X z w) in
def Matches (μ : L.Func X) (d b : ℕ) (E : Ord X →₀ ℝ) (ε : ℝ) : Prop := ∀ {Λ α : Type} [Ring Λ] [BigLength Λ] [Fintype α] {Q : G.Value Λ} {P N}, Q.Fine z P →
  L.Graded X z ((L.sec X Q).pi α) N → (∀ c, N c ≤ .pi .univ fun _ => L.top X Q P c) → (∀ i ∈ range (w + S.width + 2), L.degreeDefect X _ (N ·) (i + b : ℕ) ≤ 0) →
  |μ _ N - linearCombination ℝ (L.meet X Q (N (d + b : ℕ)) (d + b)) E| ≤ ε * ∑ i ∈ range (w + S.width + 2), rlen Λ (N (i + b : ℕ))

theorem Follows.toMatches [Central z] {μ : L.Func X} {k d E ε H} (h : L.Follows X μ (z ^ (k + 1)) w d E ε H) (b) : L.Matches X z w (Func.twist μ b) d b E ε := fun f gr le reg =>
  (h b ⟨f.whole, fun q m => by rw [pow_succ, map_mul, End.mul_apply, f.kill q m, map_zero], f.fin⟩ (gr.pow k) le).trans <| by
    rw [sum_eq_zero fun i (l : i ∈ range (w + 1)) => (reg i (by grind)).antisymm (gr.degreeDefect_nonneg _), mul_zero, add_zero]
    exact le_of_eq (congrArg _ (sum_congr rfl fun _ _ => by rw [Nat.cast_add]))

variable (X) in
theorem Kernel.exists_pairing_le (tw c C) (v : List ℕ) (d : ℕ) : ∃ B ≥ 0, ∀ {G : Local A} {L : Layout S G} (K : L.Kernel X tw c C) {z} [Central z] {Λ : Type} [Ring Λ] [BigLength Λ]
    {M : G.Mod Λ _} {N} (a) (E : Ord X), E.word = v → L.Sheaf X z M N → |K.pairing M N a d E| ≤ B * rlen Λ (N (a + tw 1)) := by
  obtain ⟨B, B0, le⟩ := exists_meet_le X v
  obtain ⟨H, H0, top⟩ := ((eventually_ge_atTop 0).and (eventually_rlen_top_le X (d - tw 1 + tw 1 : ℤ))).exists
  refine ⟨B * (H * |C 1|), by positivity, @fun G L K z _ Λ _ _ M N a E q h => ?_⟩
  have f := K.fine_smooth h a (d - tw 1); have p := K.fine_part (h.fine (a + tw 1)) 1
  have := f.fin; have := (fine_top (L := L) (X := X) p (d - tw 1 + tw 1 : ℤ)).fin
  have st : ((L.sec X (K.value M)).pi Unit).Stable (.pi .univ fun _ => K.smooth M N a (d - tw 1)) := fun _ _ m a u => f.whole _ _ (m a u)
  obtain ⟨x, m, len⟩ := K.exists_ratio (Λ := Λ) (z := z) 1
  refine (abs_of_nonneg (by unfold pairing meet; exact realLength_nonneg)).trans_le ((le L d E q le_rfl st st).1.trans ?_)
  grw [realLength_pi, Fintype.sum_unique, (realLength_mono inf_le_left).trans (top L p), len (h.fine _), mul_le_mul_of_nonneg_right (m.2.trans (le_abs_self _)) realLength_nonneg]
  exact le_of_eq (by ring)

end Layout

variable {g} in
theorem Good.Rounds.toMatches {w d B t G} (h : g.Rounds w d B t G) (b) : (g.L t).Matches X (g.v t).π w (fun _ _ => 0) d b G (B + 1) := fun f gr le reg => by
  obtain ⟨H, h⟩ := h 1 one_pos
  obtain ⟨μ, test, near, -⟩ := h 0
  rw [add_mul]
  refine (abs_sub_le ..).trans (add_le_add ?_ (Layout.Follows.toMatches near b f gr le reg))
  rw [zero_sub, abs_neg]; refine (test.bounded ((gr.pow 0).twist b)).trans_eq (congrArg _ (sum_congr rfl fun _ _ => ?_)); rw [Nat.cast_add]

variable [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] [γ.HasModels] (Y : Variety Qbar) [Embedded Y S]

set_option maxHeartbeats 2000000 in
theorem contraction (mov : ∀ k, S.moving k) (top : ↑g.filter ≤ (atTop : Filter ℕ)) (even : g.Even) (Z : Variety A) [Embedded Z (Weil.curve.blocks false)] [Jets.Base Z] (W : J → g.Special)
    (span : Submodule.span ℝ (.range fun j => γ.cl Y ((W j).moved ∪ (W j).fixed)) = ⊤) (marks : Set S.Mark) (x : J → ℝ)
    (cycle : γ.IsCycle ((·, fun _ : Unit => 1) '' marks)) (eq : γ.cl Y ((·, fun _ : Unit => 1) '' marks) = ∑ j, x j • γ.cl Y ((W j).moved ∪ (W j).fixed)) (a l : ℕ) :
    ∃ Θ, IsMean a Θ ∧ (∀ w ∈ Θ.support, l ≤ w.length) ∧ ∀ᶠ b : ℕ in atTop, ∃ (D : List ℕ →₀ ℝ) (w : ℕ) (K : ℝ) (p : ℕ → Seminorm ℝ (Ord X →₀ ℝ)), IsMean a D ∧
      (∀ v, ∃ C, ∀ t (E : Ord X), E.word = v → p t (.single E 1) ≤ C) ∧ ∀ ε > 0, ∃ T ⊆ marks, T.Finite ∧ ∃ η > 0, ∀ᶠ t in g.filter,
      letI s := (g.v t).scale side
      ∀ G : Ord X →₀ ℝ, (∀ E ∈ G.support, E.Cut s a ∧ E.Sound s a ∧ ∀ d ∈ E.word, 0 < d) →
        letI c j := linearCombination ℝ (fun E : Ord X => E.generic s γ ((W j).at t) b) (Ord.act Θ G)
        p t (Ord.act D G) ≤ K * ∑ j, |c j| + ε * p t G ∧
        ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (Q : (g.v t).Value Λ), Q.op (g.v t).π = 0 → FinLen Λ Q →
          (∀ {α : Type} [Fintype α] (N), (g.L t).Graded X (g.v t).π (((g.L t).sec X Q).pi α) N → (∀ c, N c ≤ .pi .univ fun _ => (g.L t).top X Q ⊤ c) →
            (∀ d ∈ Finset.Icc a w, (g.L t).degreeDefect X _ (N ·) d = 0) →
            |linearCombination ℝ ((g.L t).meet X Q (N b) b) (Ord.act Θ G)| ≤ K * p t G * ∑ d ∈ .Icc a w, rlen Λ (N d)) ∧
          ∀ N, (g.L t).Graded X (g.v t).π (((g.L t).sec X Q).pi Unit) N → (∀ c, N c ≤ .pi .univ fun _ => (g.L t).top X Q ⊤ c) →
            (∀ d ∈ Finset.Icc a w, (g.L t).degreeDefect X _ (N ·) d = 0 ∧
            N d ≤ (g.L t).sol X Q ⊤ ((·, fun _ => 1) '' T) d ∧ (γ.dim ((·, fun _ : Unit => 1) '' marks) d - η) * rlen Λ Q ≤ rlen Λ (N d)) →
            |linearCombination ℝ ((g.L t).meet X Q (N b) b) (Ord.act Θ G) - rlen Λ Q * ∑ j, x j * c j| ≤ ε * p t G * rlen Λ Q := by
  classical
  have dvd t : (g.L t).Divisible := ⟨fun m p => ((g.v t).dvd m p).mono fun i h k => g.units_eq mov t i ▸ h.mul_right _⟩
  have un t i : ∃ n > 0, (g.L t).u i = n • (g.v t).scale side := ⟨_, (g.v t).pos i, g.units_eq mov t i⟩
  obtain ⟨a₀, low, cut, link, chain⟩ := ((eventually_gt_atTop a).and ((eventually_cut X).and ((eventually_link X).and (eventually_chain X)))).exists
  obtain ⟨l', ⟨tw, c, C, tw1, chain⟩, long⟩ := (chain.and (eventually_ge_atTop l)).exists
  choose K om using fun t => show ∃ K : (g.L t).Kernel X tw c C, K.IsOmega (a₀ + a₀) l' by
    choose B om le using fun i => chain _ ((g.L t).pos i)
    have q i := ((g.L t).card_power (.replicate l' (a₀ + a₀)) i).trans (congrArg _ List.length_replicate)
    exact ⟨{ chain := B, frame := (g.L t).power _, card_le := fun p i => q i ▸ le i p, pos := fun i => Nat.cast_pos.1 (q i ▸ pow_pos (Fibre.vol_pos ((g.L t).pos i)) _) }, rfl, om⟩
  obtain ⟨n, vanish, omega, room⟩ := ((g.eventually_vanish Y W top mov even Z span tw c C).and ((Layout.Kernel.eventually_omega X tw c C).and (eventually_ge_atTop a₀))).exists
  obtain ⟨u, ⟨d, hd, mean⟩, hu⟩ := ((Layout.Kernel.eventually_mean X tw c C (a₀.le_add_right a₀) l').and (eventually_ge_atTop n)).exists
  obtain ⟨w, ⟨Θ, mean, len, B, B0, round⟩, hw⟩ := (mean.and (eventually_ge_atTop (u + n))).exists
  have within {t} (P : (g.L t).Probe X (g.v t).π w) {r} := P.regular.within (r := r) hu hw
  have size0 {t} (P : (g.L t).Probe X (g.v t).π w) : 0 ≤ Layout.size S w P.N := sum_nonneg fun _ _ => realLength_nonneg
  choose H H0 bd using (Layout.Kernel.exists_pairing_le X tw c C · d)
  replace bd {t} (P : (g.L t).Probe X (g.v t).π w) E : |(K t).pairing P.M P.N u d E| ≤ H E.word * Layout.size S w P.N :=
    (bd _ (K t) u E rfl P.regular.1).trans (mul_le_mul_of_nonneg_left ((within P le_rfl).2 _ (by simpa [tw1])).1 (H0 _))
  choose p norm using fun t => exists_seminorm (fun P : (g.L t).Probe X (g.v t).π w => linearCombination ℝ ((K t).pairing P.M P.N u d)) size0 fun G =>
    ⟨∑ E ∈ G.support, |G E| * H E.word, fun P => (abs_sum_le_sum_abs ..).trans (.trans (sum_le_sum fun E _ =>
      (abs_mul ..).trans_le ((mul_le_mul_of_nonneg_left (bd P E) (abs_nonneg _)).trans (mul_assoc ..).ge)) (sum_mul ..).ge)⟩
  let V t := Finsupp.supported ℝ ℝ {E : Ord X | E.Cut ((g.v t).scale side) a ∧ E.Sound ((g.v t).scale side) a ∧ ∀ d ∈ E.word, 0 < d}
  have good {t G} (m : G ∈ V t) E (k : E ∈ (Ord.act Θ G).support) : (∀ d ∈ E.word, 0 < d) ∧ E.Cut ((g.v t).scale side) a₀ ∧ E.Sound ((g.v t).scale side) a₀ := by
    obtain ⟨v, x, E, y, rfl⟩ := Ord.mem_act k
    replace x := (mean.1.choose_spec v x).2
    clear k
    induction v with
    | nil => exact ⟨(m y).2.2, fun b l => (m y).1 b (low.le.trans l), (m y).2.1.mono low.le⟩
    | cons i v ih =>
      rw [List.forall_mem_cons] at x
      obtain ⟨p, c, s⟩ := ih x.2
      exact ⟨List.forall_mem_cons.2 ⟨by omega, p⟩, cut _ (g.scale_pos t) _ s.regular c i x.1, s.foldr (w := [i]) (by simp [x.1])⟩
  replace round {t G} (m : G ∈ V t) (le : p t G ≤ 1) : g.Rounds w d B t (Ord.act Θ G) := fun ε q => (round (g.v t).π (om t) (fun _ k => (m k).2.1.mono low.le) (un t)
    (fun r => ((norm t G 1 zero_le_one).1 le ⟨_, _, _, r⟩).trans_eq (one_mul _)) ε q).imp fun _ h k =>
      have ⟨μ, x, y⟩ := h (k + 1); ⟨_, x, y, fun b f => Place.nearlyProportionalToLength_weigh μ f b⟩
  refine ⟨Θ, mean.mono low.le, fun v m => long.trans (len v m), ?_⟩
  rw [← map_add_atTop_eq_nat d, eventually_map]
  filter_upwards [eventually_ge_atTop n, g.eventually_special mov top W, g.eventually_counts Y W top cycle eq.symm, g.eventually_tight cycle] with b hb special counts tight
  rw [add_comm b d]
  let num t j := linearCombination ℝ (fun E : Ord X => E.generic ((g.v t).scale side) γ ((W j).at t) (d + b)) ∘ₗ Ord.act Θ
  replace special {G : ℕ → _} (h : ∀ t, G t ∈ V t ∧ p t (G t) ≤ 1) :
      ∃ μ, g.Family W μ w b B (fun j t => num t j (G t)) ∧ ∀ t : ℕ, (g.L t).Matches X (g.v t).π w (μ t) d b (Ord.act Θ (G t)) (1 / (t + 1)) := by
    obtain ⟨μ, spec, counts⟩ := special (a := a₀) B0 (by omega) fun t => ⟨round (h t).1 (h t).2, fun E m => (good (h t).1 E m).imp_right (.imp_right (·.regular))⟩
    choose k H test follows using spec
    exact ⟨_, ⟨B0, fun t ε l => (((test t).mono l).adds B0.le (le_trans (by positivity) l)).twist b, counts⟩, fun t => Layout.Follows.toMatches (follows t) b⟩
  obtain ⟨D, D0, omega⟩ := ((eventually_ge_atTop 0).and ((range (w + S.width + 2)).eventually_all.2 fun i _ => omega u hu (i + b) (le_add_left hb))).exists
  have key {t G} (m : G ∈ V t) (P : (g.L t).Probe X (g.v t).π w) (μ : (g.L t).Func X) {ε} (ε0 : 0 ≤ ε) (h : (g.L t).Matches X (g.v t).π w μ d b (Ord.act Θ G) ε) :
      |μ _ ((K t).omega (g.v t).π P.M P.N u) - linearCombination ℝ ((K t).pairing P.M P.N u d) (Ord.act (Θ.mapDomain ((d + b) :: ·)) G)| ≤
        ε * ((w + S.width + 2 : ℕ) * D) * Layout.size S w P.N := by
    have f := (K t).fine_smooth P.regular.1 u u
    refine Eq.trans_le (congrArg (|_ - ·|) ?_) ((h f ((K t).graded_omega P.regular.1 u) (fun c => ((K t).omega_eq u c).trans_le (Submodule.pi_mono fun _ _ => inf_le_left))
      fun i l => (omega i l (K t) (within P le_rfl)).2).trans ?_)
    · rw [Ord.combination_act, Finsupp.linearCombination_mapDomain]
      refine (Ord.combination_act ((K t).pairing P.M P.N u d <| ·.omega (d + b)) Θ G).symm.trans (sum_congr rfl fun E k => congrArg (Ord.act Θ G E * ·) ?_)
      have s := (good m E k).2.2
      rw [(K t).omega_eq, Layout.Kernel.pairing, hd, show d - tw 1 = u by omega]
      exact (Layout.meet_omega (s [] nofun).2 (un t) (by omega) (by omega) ((g.L t).splits s.regular (un t) (by omega))
        ((g.L t).splits (s [d + b] (by simp; omega)).1 (un t) (by omega)) (fun i => (g.L t).thick_eq X _ _ i ▸ (link d (by omega) (d + b) (by omega) _ ((g.L t).pos i)).1) f.whole
          fun _ m => ⟨Local.Value.mem_sub.2 fun _ => trivial, by simpa only [hd] using! m.1.2⟩).symm
    · grw [sum_le_card_nsmul _ _ _ fun i l => (omega i l (K t) (within P le_rfl)).1, card_range, nsmul_eq_mul]; exact le_of_eq (by ring)
  have main := exists_contracts (l := g.filter) V p (fun t => (p t).comp (Ord.act (Θ.mapDomain ((d + b) :: ·)))) num (C := (B + 1) * ((w + S.width + 2 : ℕ) * D))
    (fun t G m l => (norm t _ _ (by positivity)).2 fun P => by simpa only [zero_sub, abs_neg] using key m P (fun _ _ => 0) (ε := B + 1) (by positivity) ((round m l).toMatches b)) fun G h zero ε ε0 => by
      obtain ⟨μ, fam, near⟩ := special h
      replace fam : g.Family W μ w b B 0 := ⟨B0, fam.2, fun j => (fam.3 j).imp fun _ => .imp_right fun k ε p => (k _ (half_pos p)).mono fun _ k =>
        (k.and (Metric.tendsto_nhds.1 (zero j) _ (half_pos p))).mono fun _ k => Place.Near.shift k.1 ((add_le_add le_rfl k.2.le).trans_eq (add_halves ε))⟩
      refine (eventually_forall (P := fun t (_ : (g.L t).Probe X (g.v t).π w) => True) (fun t => ⟨.zero (g.deep t 0), trivial⟩) fun P _ => ?_).mono
        fun t k => (norm t _ ε ε0.le).2 (k · trivial)
      choose r r0 le eq using fun t => show ∃ r > 0, Layout.size S w (P t).N ≤ r ∧ (Layout.size S w (P t).N = 0 ∨ Layout.size S w (P t).N = r) from
        (size0 (P t)).eq_or_lt'.elim (fun z => ⟨1, one_pos, z.trans_le zero_le_one, .inl z⟩) (⟨_, ·, le_rfl, .inr rfl⟩)
      filter_upwards [Metric.tendsto_nhds.1 (vanish u hu b hb K fam r0 fun t => within (P t) (le t)) _ (half_pos ε0),
        top ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ((w + S.width + 2 : ℕ) * D)).eventually_le_const ((zero_mul _).trans_lt (half_pos ε0)))] with t x y
      obtain z | z := eq t
      · exact ((norm t _ _ (apply_nonneg ..)).1 le_rfl (P t)).trans_eq (by rw [z, mul_zero, mul_zero])
      have k := key (h t).1 (P t) (μ t) (ε := 1 / (t + 1)) (by positivity) (near t)
      replace x := (abs_div_sub_le (r0 t)).1 x.le
      rw [z, abs_le] at k ⊢; rw [abs_le] at x
      constructor <;> linarith only [k.1, k.2, x.1, x.2, mul_le_mul_of_nonneg_right y (r0 t).le]
  obtain ⟨K₀, main, big⟩ := (main.and (eventually_ge_atTop (B + 1))).exists
  have window {i} (l : i < w + 2 * S.width + 3) : i + b ∈ Icc a (w + 2 * S.width + 3 + b) := mem_Icc.2 (by omega)
  refine ⟨_, w + 2 * S.width + 3 + b, K₀, p, (mean.mono low.le).cons (b := d + b) (by omega),
    fun v => ⟨H v, fun t E q => (norm t _ _ (H0 v)).2 fun P => by simpa only [q, Finsupp.linearCombination_single, one_smul] using bd P E⟩, fun ε ε0 => ?_⟩
  obtain ⟨σ, dims⟩ := ((Set.finite_lt_nat (w + 2 * S.width + 3)).eventually_all.2 fun i _ => eventually_ge_atTop (γ.dim (ofMarks F marks) (i + b : ℕ))).exists
  obtain ⟨K₁, fills⟩ := exists_fills X w B0.le σ
  obtain ⟨δ, δ0, δ1, lt⟩ := exists_small ((w + S.width + 2 : ℕ) * (σ + 1) + (K₁ + 1)) ε0
  obtain ⟨T, sub, counts, tight⟩ := ((eventually_parts marks).and ((tendsto_image_parts _ marks).eventually
    ((counts w B B0 (ofMarks _ marks) (map_ofMarks rfl _) δ δ0).and (tight _ (map_ofMarks rfl _) (w + 2 * S.width + 3) δ δ0)))).exists
  have one t := map_ofMarks (f := g.term t) rfl T
  refine ⟨T, sub.2, sub.1, δ, δ0, ?_⟩
  filter_upwards [main ε ε0, tight, top (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const δ0), eventually_forall (P := fun t G => G ∈ V t ∧ p t G ≤ 1)
    (Q := fun t G => ∃ μ : (g.L t).Func X, (∀ ε ≥ (1 / (t + 1) : ℝ), (g.L t).Adds X μ _ _ B ε) ∧ (g.L t).Matches X (g.v t).π w μ d b (Ord.act Θ G) (1 / (t + 1)) ∧
      (g.v t).Near δ (∑ j, x j * num t j G) fun Q N => μ (((g.L t).sec X Q).pi Unit) ((g.L t).sol X Q N ((ofMarks _ T).map (g.term t))))
    (fun t => ⟨0, zero_mem _, by simp⟩) fun G h => have ⟨μ, fam, near⟩ := special h; (counts μ _ fam).mono fun t k => ⟨μ t, fam.2 t, near t, k⟩] with t main tight (small : _ ≤ δ) last G m
  refine ⟨main G m, @fun Λ _ _ Q z _ => ?_⟩
  have f : Q.Fine (g.v t).π ⊤ := ⟨fun _ _ => id, by simp [z], .of_le (moduleLength_submodule_le _)⟩
  have all : rlen Λ (⊤ : Submodule Λ Q) = rlen Λ Q := congrArg _ (moduleLength_congr Submodule.topEquiv)
  refine ⟨@fun α _ N gr le reg => ?_, fun N gr le h => ?_⟩
  · refine (le_mul_seminorm (p t) ((normSeminorm ℝ ℝ).comp (linearCombination ℝ _ ∘ₗ Ord.act Θ)) (E := V t) (fun G m l => ?_) m).trans_eq (mul_right_comm ..)
    have := (round m l).toMatches b f gr le fun i l => (reg _ (window (by rw [mem_range] at l; omega))).le
    rw [zero_sub, abs_neg] at this
    exact this.trans (mul_le_mul big (sum_le_sum_of_injOn (· + b) (add_left_injective b).injOn (image_subset_iff.2 fun i l => window (by rw [mem_range] at l; omega)) (fun _ _ => le_rfl)
      fun _ _ _ => realLength_nonneg) (sum_nonneg fun _ _ => realLength_nonneg) (le_trans (by positivity) big))
  refine Eq.trans_le (congrArg (|_ - _ * ·|) (LinearMap.sum_apply univ (fun j => x j • num t j) G).symm) ((le_mul_seminorm (p t)
    ((normSeminorm ℝ ℝ).comp (linearCombination ℝ _ ∘ₗ Ord.act Θ - rlen Λ Q • ∑ j, x j • num t j)) (E := V t) (fun G m l => ?_) m).trans_eq (mul_right_comm ..))
  obtain ⟨μ, adds, near, count⟩ := last G ⟨m, l⟩
  rw [one] at tight count
  have := (Place.graded_sol (L := g.L t) (X := X) f (ofMarks _ T)).fin
  have x₁ := (near f gr le fun i l => (h _ (window (by rw [mem_range] at l; omega))).1.le).trans (mul_le_mul small (sum_le_card_nsmul _ _ ((σ + 1) * rlen Λ Q) fun i l => by
    have l : i < w + 2 * S.width + 3 := by rw [mem_range] at l; omega
    refine (realLength_mono (h _ (window l)).2.1).trans ((sub_le_iff_le_add'.1 (le_of_abs_le (tight i l f).1)).trans ?_)
    rw [← add_mul, all]; exact mul_le_mul_of_nonneg_right (add_le_add (dims i l) δ1) realLength_nonneg) (sum_nonneg fun _ _ => realLength_nonneg) δ0.le)
  have x₂ := fills ⟨δ0.le, δ1⟩ (adds δ small) tight f gr fun i l => have k := h _ (window l); ⟨dims i l, k.2.1, all ▸ k.2.2, k.1.trans_le (mul_nonneg δ0.le realLength_nonneg)⟩
  change |linearCombination ℝ _ (Ord.act Θ G) - rlen Λ Q * (∑ j, x j • num t j) G| ≤ _
  rw [LinearMap.sum_apply, mul_comm (rlen Λ Q)]; nth_rw 1 [← all]; rw [abs_sub_comm] at x₁
  refine ((abs_sub_le ..).trans
    ((add_le_add x₁ ((abs_sub_le ..).trans (add_le_add x₂ (count Q ⊤ f.kill f.whole f.fin.1)))).trans ?_))
  rw [all, card_range, nsmul_eq_mul]; linear_combination mul_le_mul_of_nonneg_right lt.le (realLength_nonneg : 0 ≤ rlen Λ Q)

end GaussianVarieties.Contract
