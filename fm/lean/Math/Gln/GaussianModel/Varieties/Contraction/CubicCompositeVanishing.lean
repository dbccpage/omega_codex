import Gln.GaussianModel.Varieties.Contraction.Cubic
import Gln.GaussianModel.Varieties.Contraction.ConvolutionComposition

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Filter Topology Module RamanujanBound Function Finset Local Local.Value GaussianCohomology GaussianFoundations.Laurent
open Jets (rlen)

attribute [local irreducible] Value.eval Value.map Mod.tensAct Value.sub Value.part Value.mark Layout.Kernel.value Layout.Kernel.part Layout.Kernel.δ rlen Germs.dim Germs.defect

variable {A α β K K' : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Fintype α] [Fintype β] {S S' T : Blocks}

theorem tendsto_curry {I J N : Type} {l l'} {k : Filter N} {f : I → J} (h : Tendsto f l l') : Tendsto (fun p : I × N => (f p.1, p.2)) (l.curry k) (l'.curry k) := fun _ m => h m

instance instNeBotProdCurry_gaussianModel_1 {I J : Type} (l : Filter I) (k : Filter J) [l.NeBot] [k.NeBot] : (l.curry k).NeBot := (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (by simpa))

namespace Chain
variable [Ring K] [Algebra Qbar K] [Ring K'] [Algebra Qbar K'] {Z : Variety A} [Embedded Z T] [Jets.Base Z] {tw : ℕ → ℤ} {c : ℕ} (B : Chain Z 1 tw c) (d d' : ℕ)
  (ψ : Problem (S.prod T) K α) (φ : Problem (T.prod S') K β)

theorem map_comp (f : K →ₐ[Qbar] K') : (B.comp d d' ψ φ).map f = B.comp d d' (ψ.map f) (φ.map f) := by
  simp only [comp, sliced, Problem.map, Set.biUnion_union, Set.image_union, Set.biUnion_image2, Set.biUnion_range, Set.image_iUnion, Set.biUnion_image, Set.image_image,
    Prod.map, comp_def, id, map_smul, apply_ite f, map_zero, Pi.single_apply, map_one]

theorem tendsto_comp : Tendsto (fun p : Problem .. × Problem .. => B.comp d d' p.1 p.2) (parts ψ ×ˢ parts φ) (parts (B.comp d d' ψ φ)) := by
  refine tendsto_parts (((eventually_parts ψ).prod_mk (eventually_parts φ)).mono fun p ⟨a, b⟩ =>
    ⟨.biUnion (((a.1.image2 _ Set.finite_univ).union (b.1.image2 _ Set.finite_univ)).union (Set.finite_range _)) fun _ _ => Set.toFinite _,
      Set.biUnion_subset_biUnion_left (by gcongr; exacts [a.2, b.2])⟩) fun w m => ?_
  obtain ⟨c, (⟨x, m, k⟩ | ⟨x, m, k⟩) | k, n⟩ := Set.mem_iUnion₂.1 m
  · exact ((eventually_mem_parts m).prod_inl _).mono fun _ m => Set.mem_biUnion (.inl (.inl ⟨x, m, k⟩)) n
  · exact ((eventually_mem_parts m).prod_inr _).mono fun _ m => Set.mem_biUnion (.inl (.inr ⟨x, m, k⟩)) n
  · exact .of_forall fun _ => Set.mem_biUnion (.inr k) n

end Chain

namespace Shallow
variable {F R : Type} {X : Variety A} [Embedded X S] [Jets.Base X] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {γ : Germs F R} {side : S.ι → Bool}
  (g : Shallow X γ side Weil.curve) (μ : ∀ t, (g.L t).Func X)

def Counts (W : Problem S F α) (x : ℕ → ℝ) : Prop := ∀ V : Problem S g.lifts α, V.map g.germ = W → ∀ ε > 0, ∀ᶠ U : Problem .. in parts V, ∀ᶠ t in g.filter,
  (g.v t).Near ε (x t) fun Q N => μ t (((g.L t).sec X Q).pi α) ((g.L t).sol X Q N (U.map (g.term t)))

theorem exists_steady {T' : Blocks} (Y Y' : Variety A) [Embedded Y T] [Embedded Y' T'] [Jets.Base Y] [Jets.Base Y'] {s s'} {K : ∀ t, Layout T (g.v t).toLocal}
    {K' : ∀ t, Layout T' (g.v t).toLocal} (mem : {T, T'} ⊆ ({S, Weil.curve.blocks false} : Set Blocks)) (h : ∀ t, (g.v t).IsUnitLayout s (K t)) (k : ∀ t, (g.v t).IsUnitLayout s' (K' t))
    {W : Problem (T.prod T') F α} (σ : F → g.lifts) (c : γ.IsCycle ((W.map σ).map g.germ)) : ∃ m : ℕ, ∀ a b n : ℕ, m + n ≤ a → m + n ≤ b → ∀ᶠ D in atTop, ∀ ρ > 0,
    ∀ᶠ U : Problem .. in parts W, ∀ᶠ t in g.filter, ∀ a' b' : ℤ, |a' - a| ≤ n → |b' - b| ≤ n → (K t).Steady Y (K' t) Y' ((U.map σ).map (g.term t)) (g.v t).π a' b' D ρ := by
  obtain ⟨x, c⟩ := eventually_atTop.1 c
  obtain ⟨m, l⟩ := eventually_atTop.1 (((eventually_gt_atTop 0).and (T.prod T').eventually_divides).and
    (eventually_all.2 fun k => tendsto_natCast_atTop_atTop.eventually_ge_atTop (x k)))
  refine ⟨m, fun a b n p q => ?_⟩
  filter_upwards [(Icc (a - n) (a + n)).eventually_all.2 fun a' _ => (Icc (b - n) (b + n)).eventually_all.2 fun b' _ =>
    eventually_ge_atTop (γ.dim (∅ : Problem (T.prod T') F α) (Sum.elim a' b'))] with D le ρ ρ0
  filter_upwards [eventually_parts W, (tendsto_image_parts _ W).eventually <| (Icc (a - n) (a + n)).eventually_all.2 fun a' x => (Icc (b - n) (b + n)).eventually_all.2 fun b' y =>
    (g.tendsto_defect (W.map σ) (Sum.elim a' b')).eventually_lt_const ((c _ (by rw [mem_Icc] at x y; rintro (k | k) <;> exact (l _ (by omega)).2 _)).trans_lt ρ0)] with U u lt
  exact g.eventually_steady Y Y' mem h k (u.1.image _) (fun d _ => (l d (by omega)).1) fun a x b y => ⟨(γ.dim_anti (Set.empty_subset _)).trans (le a x b y), lt a x b y⟩

variable (Z : Variety A) [Embedded Z (Weil.curve.blocks false)] [Jets.Base Z] {tw : ℕ → ℤ} {c : ℕ}

local notation "𝕋" => Weil.curve.blocks false
local notation "𝕃" v:max => Layout.fixed (Place.toLocal v) (Weil.curve.blocks false)

variable {Z} in
abbrev _root_.GaussianVarieties.Contract.Chain.free [Ring K] [Algebra Qbar K] (B : Chain Z 1 tw c) (d d' : ℕ) (φ : Problem (.prod 𝕋 S) K β) : Problem S K ((Unit × β) × B.Middle d d') :=
  Prod.map (fun m k => m (.inr k)) id '' B.comp d d' (∅ : Problem (S.prod 𝕋) K Unit) φ

theorem _root_.GaussianVarieties.Contract.Chain.map_free [Ring K] [Algebra Qbar K] [Ring K'] [Algebra Qbar K'] (B : Chain Z 1 tw c) (d d') (φ : Problem (.prod 𝕋 S) K β) (f : K →ₐ[Qbar] K') :
    (B.free d d' φ).map f = B.free d d' (φ.map f) := by
  rw [Chain.free, Chain.free, ← show Problem.map f (∅ : Problem (S.prod 𝕋) K Unit) = ∅ from Set.image_empty _, ← B.map_comp]; exact Set.image_comm fun _ => rfl

theorem _root_.GaussianVarieties.Contract.Chain.tendsto_free [Ring K] [Algebra Qbar K] (B : Chain Z 1 tw c) (d d') (φ : Problem (.prod 𝕋 S) K β) :
    Tendsto (B.free d d') (parts φ) (parts (B.free d d' φ)) :=
  have t := (B.tendsto_comp d d' (∅ : Problem (S.prod 𝕋) K Unit) φ).comp ((tendsto_parts (f := fun _ => ∅) (by simp) (by simp)).prodMk tendsto_id)
  ((tendsto_image_parts (Prod.map (fun m k => m (.inr k)) id) _).comp t :)

set_option maxHeartbeats 400000 in
variable (X) in
theorem exists_curveThetaIntegral (B : Chain Z 1 tw c) : ∃ n : ℕ, ∀ (s : Finset ℕ) (H D : ℝ), 0 < H → 0 < D → ∃ C > 0, ∀ {β : Type} [Fintype β] {v : Place A} {L : Layout S v.toLocal} {μ : L.Func X}
    {φ : Problem _ v.Coef β} {a ε ρ} (Λ : Type) [Ring Λ] [BigLength Λ], L.Adds X μ v.π s H ε → 0 ≤ ε → ε ≤ ρ → ρ ≤ D →
    (∀ b ∈ s, ∀ a' b' : ℤ, |a' - a| ≤ n → |b' - b| ≤ n → (𝕃 v).Steady Z L X φ v.π a' b' D ρ) →
    (𝕃 v).Curved (Λ := Λ) Z v.π (fun M N => μ _ ((B.kernel _).conv L X φ M N a)) a n C (C * ρ) ∧
      ∀ {σ δ M N} {M' : v.Mod Λ _} {N'}, (𝕃 v).Within Z v.π a n σ δ M N → L.Graded X v.π M' N' →
        (∃ f, M'.Hom ((B.kernel _).out β L X M) f ∧ Injective f ∧ ∀ c, (N' c).map f = (B.kernel _).conv L X φ M N a c) →
        |μ M' N' - μ _ ((B.kernel _).conv L X φ M N a)| ≤ C * δ + C * ρ * σ := by
  obtain ⟨n, B₁, p₁, conv⟩ := Layout.Kernel.exists_conv Z X tw c (Fintype.card <| B.V ·)
  obtain ⟨m, B₂, p₂, adds⟩ := Layout.Kernel.exists_adds Z X tw c (Fintype.card <| B.V ·)
  refine ⟨n + m, fun s H D H0 D0 => ⟨6 * #s * (B₁ + B₂) * (H + 1) * (D + 1) + 1, by positivity, @fun β _ v L μ φ a ε ρ Λ _ _ test ε0 ερ ρD st => ?_⟩⟩
  have ρ0 := ε0.trans ερ
  have tame {σ δ} {M : v.Mod Λ _} {N} (w : (𝕃 v).Within Z v.π a (n + m) σ δ M N) b (k : b ∈ s) : (𝕃 v).Tame Z L X φ v.π M N (n + m) a b σ δ D ρ := ⟨w.1, ρ0, st b k, w.2⟩
  have pos {σ δ} {M : v.Mod Λ _} {N} (w : (𝕃 v).Within Z v.π a (n + m) σ δ M N) : 0 ≤ σ ∧ 0 ≤ δ :=
    have := fun g => (w.1.fine g).fin
    (w.2 a (by simp; positivity)).imp realLength_nonneg.trans w.1.axes.nonneg.trans
  refine ⟨⟨fun w => ?_, fun w hom lin w₁ w₂ => ?_⟩, fun w gr ⟨f, hom, inj, eq⟩ => ?_⟩ <;> obtain ⟨σ0, δ0⟩ := pos w
  · have k b m := (conv (B.kernel _) ((tame w b m).mono X le_self_add)).1
    refine (test.bounded ((B.kernel _).graded_conv L X φ w.1 a)).trans ((mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ k) H0.le).trans ?_)
    clear * - ρD σ0 H0 D0 p₁ p₂
    grw [nsmul_eq_mul, ρD, ← sub_nonneg]; ring_nf; positivity
  · refine (adds (B.kernel _) test H0.le ε0 hom lin ⟨w.1, fun b m => (tame w b m).mono X le_add_self⟩ ⟨w₁.1, fun b m => (tame w₁ b m).mono X le_add_self⟩
      ⟨w₂.1, fun b m => (tame w₂ b m).mono X le_add_self⟩).trans ?_
    clear * - ερ ρD ρ0 σ0 δ0 H0 D0 p₁ p₂ ε0
    grw [ερ, add_le_add_right ρD D, ← sub_nonneg]; ring_nf; positivity
  · have k b m := conv (B.kernel _) ((tame w b m).mono X le_self_add)
    refine (test.iso gr ((B.kernel _).graded_conv L X φ w.1 a) hom inj eq).trans ((sum_le_card_nsmul _ _ _ fun b m =>
      add_le_add (mul_le_mul_of_nonneg_left (k b m).2.1 (by positivity)) (mul_le_mul_of_nonneg_left (k b m).1 (by positivity))).trans ?_)
    clear * - ερ ρD ρ0 σ0 δ0 H0 D0 p₁ p₂ ε0
    grw [nsmul_eq_mul, ερ, add_le_add_right ρD D, ← sub_nonneg]; ring_nf; positivity

theorem exists_iso_free (B : Chain Z 1 tw c) {v : Place A} (L : Layout S v.toLocal) (φ : Problem _ v.Coef β) {Λ : Type} [Ring Λ] [BigLength Λ] {Q : v.Value Λ} {N}
    (f : Q.Fine v.π N) {a : ℤ} {d : ℕ} (eq : a + tw 1 = d) (m : ℕ) :
    letI M := (𝕃 v).weak Z (((𝕃 v).sec Z Q).pi Unit) 1; letI P (g : ℤ) : Submodule Λ M := .pi .univ fun _ => (𝕃 v).top Z Q N (g + m : ℤ)
    (𝕃 v).Sheaf Z v.π M P ∧ ∃ f, ((L.sec X Q).pi _).Hom ((B.kernel _).out β L X M) f ∧ Injective f ∧
      ∀ c, (L.sol X Q N (B.free (d + m) d φ) c).map f = (B.kernel _).conv L X φ M P a c := by
  have e c : (𝕃 v).solOn Z Q ⊥ N (∅ : Problem (S.prod 𝕋) _ Unit) c = .pi .univ fun _ => (𝕃 v).top Z Q N c := inf_eq_left.2 (le_iInf₂ nofun)
  have h := Layout.sheaf_solOn (L := 𝕃 v) (X := Z) (x := ⊥) (W := (∅ : Problem (S.prod 𝕋) _ Unit)) (θ := 1) f (fun _ => whole_bot) nofun m
  have r := realises_solOn (x := ⊥) Z (∅ : Problem (S.prod 𝕋) _ Unit) (1 : v.Twist) f.whole (fun _ => whole_bot) (d + m) (a + tw 0 + m : ℤ)
  rw [e, e, show ((d + m : ℕ) : ℚ) = (a + tw 1 + m : ℤ) by rw [eq]; rfl] at r
  simp only [e, show ∀ g : ℤ, (g + m : ℚ) = (g + m : ℤ) by simp] at h
  obtain ⟨j, hom, inj, k⟩ := Realises.exists_iso (M := (𝕃 v).weak Z (((𝕃 v).sec Z Q).pi Unit) 1)
    (N' := fun g => .pi .univ fun _ => (𝕃 v).top Z Q N (g + m : ℤ)) (j := id) (j' := id) (θ := 1)
    B r h eq f.whole (fun _ => whole_bot) rfl L X φ fun _ => rfl
  rw [show φ.map id = φ from Set.image_id _] at k
  exact ⟨h, j, hom, inj, fun c => .trans (by rw [Layout.sol, Value.sol, iInf_image]; rfl) (k c)⟩

set_option maxHeartbeats 800000 in
theorem exists_odd (tw' : ℕ → ℤ) (c' : ℕ) (C' : ℕ → ℝ) : ∃ n : ℕ, ∀ {α β : Type} [Fintype α] [Fintype β] (B : Chain Z 1 tw c) {ψ : Problem (S.prod 𝕋) F α} {φ : Problem (.prod 𝕋 S) F β},
    γ.IsCycle (ψ.map Marked.evens) → γ.IsCycle φ → ∀ᶠ d : ℕ in atTop, ∃ V : Problem _ g.lifts _, V.map g.germ = B.comp d d (ψ.map Marked.evens) (φ.map Marked.odds) ∧
    ∀ᶠ m in atTop, ∀ {μ : ∀ t, (g.L t).Func X} {s a x} {r : ℕ → ℝ} (K : ∀ t, (g.L t).Kernel X tw' c' C') {Λ : ℕ → Type} [∀ t, Ring (Λ t)] [∀ t, BigLength (Λ t)]
    {M : ∀ t, (g.v t).Mod (Λ t) _} {N : ∀ t, _}, g.Adds μ s → (∀ b ∈ insert a s, m ≤ b) → (∀ t, 0 < r t) → (∀ t, (g.L t).Within X (g.v t).π a n (r t) 0 (M t) (N t)) →
    (∀ j : Fin 2, g.Counts μ (B.free (d + j) d φ) 0) →
    Tendsto (fun p : Problem .. × ℕ => μ p.2 _ ((K p.2).conv (g.L p.2) X (p.1.map (g.term p.2)) (M p.2) (N p.2) a) / r p.2) ((parts V).curry g.filter) (𝓝 x) → x = 0 := by
  obtain ⟨n₁, B₁, p₁, conv⟩ := Layout.Kernel.exists_conv X Z tw' c' C'
  obtain ⟨u, E, E0, room⟩ := Layout.Kernel.exists_room tw' C'
  obtain ⟨c₁, cubic⟩ := exists_cubic Z
  obtain ⟨c₂, free⟩ := eventually_atTop.1 (Layout.eventually_flaw_pi_top_nonpos Z)
  choose σ₁ g₁ comm using fun x => show ∃ y, g.germ y = Marked.evens x ∧ ∀ t o, Commute (g.term t y).unop.1 ((g.v t).odd o) from
    have ⟨_, m, k⟩ := g.evens x; ⟨⟨_, m⟩, rfl, k⟩
  choose σ₀ σ₂ g₀ g₂ odd using fun x => show ∃ y z, g.germ y = x ∧ g.germ z = Marked.odds x ∧ ∀ t, (g.v t).odd (g.term t y).unop = (g.term t z).unop from
    have ⟨_, _, m, n, k⟩ := g.odds x; ⟨⟨_, m⟩, ⟨_, n⟩, rfl, rfl, (k · |>.symm)⟩
  refine ⟨n₁ + u, @fun α β _ _ B ψ φ cψ cφ => ?_⟩
  have eφ : (φ.map σ₀).map g.germ = φ := by rw [map_map, funext g₀]; exact Set.image_id _
  obtain ⟨n, curveThetaIntegral⟩ := exists_curveThetaIntegral X Z B
  obtain ⟨m₁, st₁⟩ := g.exists_steady X Z subset_rfl g.isUnitLayout_at_each_place (fun t => (g.v t).isUnitLayout_at_each_place_fixed _) (W := ψ) σ₁ (by rwa [map_map, funext g₁])
  obtain ⟨m₂, st₂⟩ := g.exists_steady Z X (Set.pair_comm ..).le (fun t => (g.v t).isUnitLayout_at_each_place_fixed _) g.isUnitLayout_at_each_place σ₀ (eφ ▸ cφ)
  filter_upwards [eventually_ge_atTop ((tw 1).toNat + n + c₁ + c₂.toNat + n₁ + m₁ + m₂)] with d high
  obtain ⟨b, eq⟩ : ∃ b : ℕ, b + tw 1 = d := ⟨(d - tw 1).toNat, by omega⟩
  refine ⟨B.comp d d (ψ.map σ₁) (φ.map σ₂), by simp only [B.map_comp, map_map, g₁, g₂], ?_⟩
  filter_upwards [eventually_ge_atTop (m₁ + n₁ + m₂ + n)] with m large μ s a x r K Λ _ _ M N ⟨H, H0, ε, ε0, test⟩ le p h zero lim
  rw [forall_mem_insert] at le
  obtain ⟨D, D0, st₂⟩ := ((eventually_gt_atTop 0).and (s.eventually_all.2 fun k m => st₂ b k n (by omega) (by have := le.2 k m; omega))).exists
  obtain ⟨C, C0, curveThetaIntegral⟩ := curveThetaIntegral s H D H0 D0
  have cv ρ (q : ρ ∈ Set.Ioc 0 D) := (s.eventually_all.2 fun k m => st₂ k m ρ q.1).mono fun U st => ((s.eventually_all.2 st).and (ε0.eventually_le_const q.1)).mono fun t st =>
    curveThetaIntegral (Λ t) (test t).2 (test t).1 st.2 q.2 st.1
  clear curveThetaIntegral st₂
  obtain ⟨J, J0, top⟩ := ((eventually_gt_atTop 0).and (eventually_near (a := b) (n := n + 1) fun k _ => Layout.eventually_rlen_top_le Z k)).exists
  obtain ⟨J', J1, top'⟩ := ((eventually_gt_atTop 0).and (Layout.eventually_rlen_top_le X (a + tw' 1 : ℤ))).exists
  let Q t := ((g.L t).sec X ((K t).value (M t))).toValue
  let y t : _ → Submodule (Λ t) (Q t) := (g.L t).mark X _ ⊥
  let N₀ t : Submodule (Λ t) (Q t) := (K t).smooth (M t) (N t) a a
  have fine t : (Q t).Fine (g.v t).π (N₀ t) := (K t).fine_smooth (h t).1 a a
  have w t m : (Q t).Whole (y t m) := Layout.whole_mark whole_bot m
  have len t : rlen (Λ t) (N₀ t) ≤ J' * E * r t := by
    have := (Layout.fine_top (L := g.L t) (X := X) ((K t).fine_part ((h t).1.fine (a + tw' 1)) 1) (a + tw' 1 : ℤ)).fin
    refine (realLength_mono inf_le_left).trans ?_
    obtain ⟨x, m, q⟩ := (K t).exists_ratio (Λ := Λ t) (z := (g.v t).π) 1
    grw [top' _ ((K t).fine_part ((h t).1.fine _) 1), q ((h t).1.fine _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (m.2.trans (room 1 (by simp)).2) ((h t).2 _ (by have := room 1 (by simp); rw [add_sub_cancel_left]; omega)).1 realLength_nonneg E0.le) J1.le
  let θ t : (g.v t).Twist := ⟨_, (g.v t).odd_auxiliary_eq, (g.v t).odd_shift⟩
  let P (U : Problem (S.prod 𝕋) F α) t (k : ℤ) := (𝕃 (g.v t)).solOn Z (Q t) (y t) (N₀ t) ((U.map σ₁).map (g.term t)) k
  letI M' t := (𝕃 (g.v t)).weak Z (((𝕃 (g.v t)).sec Z (Q t)).pi α) (θ t)
  have sh U t : (𝕃 (g.v t)).Sheaf Z (g.v t).π (M' t) (P U t) := by
    simpa only [Nat.cast_zero, add_zero] using Layout.sheaf_solOn (L := 𝕃 (g.v t)) (X := Z) (W := (U.map σ₁).map (g.term t)) (θ := θ t) (fine t) (w t)
      (Set.forall_mem_image.2 (Set.forall_mem_image.2 fun _ _ _ => comm _ t)) 0
  have reg (k : ℤ) (l : k ≥ b - n - c₁) η (q : 0 < η) : ∀ᶠ U in parts ψ, ∀ᶠ t in g.filter, (𝕃 (g.v t)).degreeDefect Z (M' t) (P U t) k ≤ η * r t := by
    lift k to ℕ using by omega
    obtain ⟨D, st⟩ := (st₁ a k n₁ (by omega) (by omega)).exists
    refine (st _ (div_pos q p₁)).mono fun U st => st.mono fun t st => ?_
    have := (conv (K t) ⟨(h t).1, (div_pos q p₁).le, st, fun k _ => (h t).2 k (by omega)⟩).2.1
    rw [Layout.Kernel.conv_eq] at this
    exact this.trans_eq (by field)
  have lim' := cubic ((parts ψ ×ˢ parts φ).curry g.filter.1) (v := fun i => g.v i.2) (Λ := fun i => Λ i.2) (a := b) (n := n) (P := fun i => P i.1.1 i.2) (θ := fun i => θ i.2)
    (ν := fun i M N => μ i.2 _ ((B.kernel _).conv (g.L i.2) X ((Problem.map σ₀ i.1.2).map (g.term i.2)) M N b)) (fun i => p i.2) C0 (fun η q => ?_) (by omega)
    (fun i => ⟨fine i.2, len i.2, sh .., fun _ => inf_le_left⟩) fun k l η q => eventually_curry_iff.2 ((reg k l η q).prod_inl (parts φ))
  · have t : Tendsto (fun i : (Problem .. × Problem ..) × ℕ => (B.comp d d (i.1.1.map σ₁) (i.1.2.map σ₂), i.2)) ((parts ψ ×ˢ parts φ).curry g.filter)
        ((parts (B.comp d d (ψ.map σ₁) (φ.map σ₂))).curry g.filter) :=
      tendsto_curry ((B.tendsto_comp d d (ψ.map σ₁) (φ.map σ₂)).comp ((tendsto_image_parts _ ψ).prodMap (tendsto_image_parts _ φ)))
    replace lim := (lim.comp t).sub lim'
    simp only [comp_apply, ← sub_div, sub_zero] at lim
    refine abs_nonpos_iff.1 (Below.le (r := fun i : _ × ℕ => r i.2) ?_ (fun i => p i.2) lim)
    refine .of (fun i => p i.2) (C + C * (Fintype.card α * (J * (J' * E)))) fun η q => eventually_curry_iff.2 ?_
    refine ((eventually_near (a := b) (n := n) fun k l => reg k (by rw [abs_le] at l; omega) η q).prod_mk (cv _ ⟨lt_min q D0, min_le_right ..⟩)).mono fun U k => ?_
    filter_upwards [eventually_near k.1, k.2] with t reg cv
    have re := realises_solOn Z ((Problem.map σ₁ U.1).map (g.term t)) (θ t) (fine t).whole (w t) d (b + tw 0 : ℤ)
    rw [show (d : ℚ) = (b + tw 1 : ℤ) by rw [eq]; rfl] at re
    have iso := Realises.exists_iso (M := M' t) (N' := P U.1 t) B re (sh U.1 t) eq (fine t).whole (w t) Layout.mark_bot (g.L t) X U.2
      (j := (g.term t <| σ₀ ·)) (j' := (g.term t <| σ₂ ·)) (θ := θ t) (odd · t)
    rw [← map_map σ₀, ← map_map σ₂] at iso
    rw [Layout.Kernel.conv_eq _ _ (K t), B.map_comp]
    refine (cv.2 (σ := Fintype.card α * (J * (J' * E * r t))) ⟨sh U.1 t, fun k l => ⟨?_, reg k l⟩⟩ (Layout.graded_sol (fine t) (fun _ => w t _) _ _) iso).trans ?_
    · have := (Layout.fine_top (L := 𝕃 (g.v t)) (X := Z) (fine t) k).fin
      refine (realLength_mono inf_le_left).trans ?_
      grw [realLength_pi, top k (by omega) _ (fine t), len]; simp
    · have := p t; grw [min_le_left]; exact le_of_eq (by ring)
  obtain ⟨ρ, ρ0, lt⟩ := exists_pos_mul_lt (lt_min q D0) (C + C * J + 1)
  have : 0 < C * ρ ∧ 0 < C * ρ * J := ⟨by positivity, by positivity⟩
  rw [lt_min_iff] at lt
  refine Eventually.prod_inr (p := fun U => ∀ᶠ t in g.filter,
    (g.v t).Odd Z (Λ := Λ t) (fun M N => μ t _ ((B.kernel _).conv (g.L t) X ((Problem.map σ₀ U).map (g.term t)) M N b)) b n C η) ?_ _
  filter_upwards [cv ρ ⟨ρ0, by linarith only [lt.2, this.1, this.2]⟩, eventually_all.2 fun j : Fin 2 => ((B.tendsto_free Z (d + j) d _).comp (tendsto_image_parts _ φ)).eventually
    (zero j (B.free _ d (φ.map σ₀)) (by rw [B.map_free, eφ]) ρ ρ0)] with U cv zero
  filter_upwards [cv, eventually_all.2 zero] with t cv zero
  refine ⟨cv.1.mono (by linarith only [lt.1, this.2, ρ0]), fun j Q N f => ?_⟩
  obtain ⟨sh, iso⟩ := exists_iso_free (X := X) Z B (g.L t) ((Problem.map σ₀ U).map (g.term t)) f eq j
  have := fun k => (Layout.fine_top (L := 𝕃 (g.v t)) (X := Z) f k).fin
  have x := cv.2 (σ := J * rlen (Λ t) N) (δ := 0) ⟨sh, fun k l => ⟨(realLength_pi _).trans_le ((Fintype.sum_unique _).trans_le (top _ (by rw [abs_le] at l ⊢; omega) _ f)),
    (dfc_comp_add (N := fun k : ℤ => .pi .univ fun _ : Unit => (𝕃 (g.v t)).top Z Q N k) ..).trans_le (free _ (by rw [abs_le] at l; omega) (𝕃 (g.v t)) Unit f)⟩⟩
    (Layout.graded_sol f (fun _ => whole_bot) id _) iso
  have y := zero j Q N f.kill f.whole f.fin.1
  simp only [comp_apply, B.map_free, Pi.zero_apply, zero_mul, sub_zero] at y
  have tri {a b : ℝ} : |b| ≤ |a| + |a - b| := norm_le_norm_add_norm_sub a b
  refine (tri.trans (add_le_add y x)).trans ?_
  rw [← mul_assoc, mul_zero, zero_add, ← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [lt.1, mul_pos C0 ρ0]) realLength_nonneg

end Shallow
end GaussianVarieties.Contract
